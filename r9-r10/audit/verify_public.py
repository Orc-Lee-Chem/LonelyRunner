#!/usr/bin/env python3
"""Compile and replay the public Lean modules in this package.

The script intentionally uses only the Python standard library. Start it under
`lake env` (or otherwise set LEAN_PATH to the locked Mathlib cache) so that Lean
can resolve Mathlib. It adds this package's `objects/` directory to the front
of LEAN_PATH and never writes outside the package.

Examples:
  lake env python -I -B -X utf8 audit/verify_public.py --compile --replay --jobs 3
  lake env python -I -B -X utf8 audit/verify_public.py --fresh EntryTwenty
"""
import argparse, concurrent.futures, json, os, pathlib, re, shutil, subprocess, sys, time

ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_DIR = ROOT / "lean"
OBJ_DIR = ROOT / "objects"
LOG_DIR = ROOT / "audit" / "build-logs"
REPLAY_OK = ROOT / "audit" / "replay-ok"
COMPILE_OPTIONS = json.loads((ROOT / "compile-options.json").read_text(encoding="utf-8")) if (ROOT / "compile-options.json").is_file() else {}


def which(name):
    p = shutil.which(name)
    if not p:
        raise SystemExit(f"{name} not found on PATH; run under the locked Lean environment")
    return p


def load_modules():
    sm = json.loads((ROOT / "source-map.json").read_text(encoding="utf-8"))
    order = [x.strip() for x in (ROOT / "build-order.txt").read_text(encoding="utf-8").splitlines() if x.strip()]
    # Verify that the public paths and module names agree.
    for mod, rec in sm.items():
        if not (ROOT / rec["public"]).is_file():
            raise SystemExit(f"missing public source: {rec['public']}")
    return sm, order


def obj_path(mod):
    return OBJ_DIR.joinpath(*mod.split(".")).with_suffix(".olean")


def env():
    e = dict(os.environ)
    e["LEAN_NUM_THREADS"] = "1"
    old = e.get("LEAN_PATH", "")
    e["LEAN_PATH"] = str(OBJ_DIR) + (os.pathsep + old if old else "")
    return e


def run(cmd, log, cwd=None):
    t0 = time.time()
    with log.open("wb") as fp:
        p = subprocess.run(cmd, cwd=cwd or ROOT, env=env(), stdout=fp, stderr=subprocess.STDOUT)
    return p.returncode, time.time() - t0


def source_for(mod, sm):
    return ROOT / sm[mod]["public"]


def transient(log):
    try:
        t = log.read_text(encoding="utf-8", errors="replace")
    except OSError:
        return False
    return ("failed to read file" in t) or ("uncaught exception" in t)


def compile_one(mod, sm):
    out = obj_path(mod)
    out.parent.mkdir(parents=True, exist_ok=True)
    log = LOG_DIR / (mod.replace(".", "_") + "-compile.log")
    cmd = [which("lean"), "-j1", *COMPILE_OPTIONS.get(mod, []), "-o", str(out), str(source_for(mod, sm).relative_to(ROOT))]
    for attempt in range(3):
        code, sec = run(cmd, log)
        if code == 0:
            break
        if not transient(log) or attempt == 2:
            raise SystemExit(f"compile failed: {mod} (exit {code}); see {log}")
        time.sleep(1)
    if not out.is_file():
        raise SystemExit(f"compile produced no olean: {mod}")
    return mod, sec


def compile_all(modules, sm, jobs, skip_existing=False):
    stack = set(); done = set(); deps = {}
    for mod in modules:
        d = set()
        text = source_for(mod, sm).read_text(encoding="utf-8")
        for imp in re.findall(r"^import\s+([\w.]+)", text, re.M):
            if imp in modules:
                d.add(imp)
        deps[mod] = d
    done = set()
    if skip_existing:
        done = {m for m in modules if obj_path(m).is_file()}
    remaining = set(modules) - done
    ready = [m for m in remaining if deps[m] <= done]
    start = time.time(); count = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        fut = {}
        submitted = set()
        for m in ready:
            fut[pool.submit(compile_one, m, sm)] = m
            submitted.add(m)
        pending = set(modules) - done
        while fut:
            donef, _ = concurrent.futures.wait(fut, return_when=concurrent.futures.FIRST_COMPLETED)
            for f in donef:
                m = fut.pop(f)
                try:
                    _, sec = f.result()
                except Exception as e:
                    for x in fut: x.cancel()
                    raise
                pending.discard(m); done.add(m); count += 1
                if count % 10 == 0:
                    print(f"compiled {count}/{len(modules)} in {time.time()-start:.0f}s", flush=True)
                for n in list(pending - submitted):
                    if deps[n] <= done:
                        fut[pool.submit(compile_one, n, sm)] = n
                        submitted.add(n)
    if done != set(modules):
        raise SystemExit(f"dependency cycle or missing modules: {len(set(modules)-done)}")
    print(f"compile complete: {len(modules)} modules in {time.time()-start:.0f}s", flush=True)


def replay_one(mod):
    out = obj_path(mod)
    log = LOG_DIR / (mod.replace(".", "_") + "-replay.log")
    cmd = [which("leanchecker"), "-v", mod]
    for attempt in range(10):
        code, sec = run(cmd, log)
        if code == 0:
            break
        if not transient(log) or attempt == 9:
            raise SystemExit(f"replay failed: {mod} (exit {code}); see {log}")
        time.sleep(2)
    REPLAY_OK.mkdir(parents=True, exist_ok=True)
    (REPLAY_OK / (mod.replace(".", "_") + ".ok")).write_text("leanchecker -v passed\n", encoding="utf-8")
    return mod, sec


def replay_all(modules, jobs, skip_existing=False):
    todo = []
    for mod in modules:
        marker = REPLAY_OK / (mod.replace(".", "_") + ".ok")
        if skip_existing and marker.is_file():
            continue
        todo.append(mod)
    if not todo:
        print(f"replay skipped: all {len(modules)} modules already have markers", flush=True)
        return
    start = time.time(); n = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        for mod, sec in pool.map(replay_one, todo):
            n += 1
            if n % 10 == 0:
                print(f"replayed {n}/{len(todo)} (of {len(modules)}) in {time.time()-start:.0f}s", flush=True)
    print(f"replay complete: {len(todo)} new modules, {len(modules)} total, in {time.time()-start:.0f}s", flush=True)


def fresh(module):
    log = LOG_DIR / (module.replace(".", "_") + "-empty.log")
    cmd = [which("leanchecker"), "--fresh", "-v", module]
    code, sec = run(cmd, log)
    if code:
        raise SystemExit(f"empty-environment replay failed: {module}; see {log}")
    print(f"empty-environment replay passed: {module} ({sec:.0f}s)", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--compile", action="store_true")
    ap.add_argument("--replay", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--fresh", nargs="*", default=[])
    ap.add_argument("--skip-existing", action="store_true")
    a = ap.parse_args()
    if a.jobs < 1:
        raise SystemExit("--jobs must be positive")
    sm, order = load_modules()
    LOG_DIR.mkdir(parents=True, exist_ok=True)
    OBJ_DIR.mkdir(exist_ok=True)
    if a.compile:
        compile_all(order, sm, a.jobs, a.skip_existing)
    if a.replay:
        replay_all(order, a.jobs, a.skip_existing)
    for m in a.fresh:
        fresh(m)

if __name__ == "__main__":
    main()
