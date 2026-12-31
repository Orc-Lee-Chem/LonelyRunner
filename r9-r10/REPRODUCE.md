# 复现与独立复核

## 锁定环境

* Lean 4.36.0，commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。
* Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。
* `lean-toolchain` 与 `lake-manifest.json` 已随包提供。

## 本机独立重放（建议）

1. 在独立副本中安装 Lean 4.36.0 与锁定 Mathlib，运行 `lake exe cache get`。
2. 让 `lean`、`leanchecker` 位于同一工具链；用 `lake env` 获得 Mathlib 的 `LEAN_PATH`。
3. 按 `build-order.txt` 顺序，将每个模块编译到 `objects/`，然后重放。公开驱动 `audit/verify_public.py` 按同一规则执行：

   ```powershell
   lake env python -I -B -X utf8 audit/verify_public.py --compile --replay
   ```

   它从 `source-map.json` 和 `build-order.txt` 读取模块，调用 Lean 编译到 `objects/`，随后调用 `leanchecker -v` 重放。关键入口另用 `leanchecker --fresh -v`（空环境重放）检查。首次运行前请确认 `lake env` 能解析 Mathlib；驱动不会修改 Lean 安装或 Mathlib 缓存。

4. 公开 `audit/PublicAudit.lean` 对主声明做 `#check` 和 `#print axioms`。可单独重放：

   ```powershell
   lake env lean audit/PublicAudit.lean
   lake env leanchecker --fresh -v PublicAudit
   ```

模块编译不使用本机旧的 R9/R10 对象作为项目依赖；只复用 Mathlib 与 Lean 的锁定的第三方缓存。需要更多资源时可并行编译不同分支，但同一对象目录不要并发写入。机器路径、旧项目对象和内部日志不随包发布。

## 全闭包空环境重放

在全部模块编译到 `objects/` 后，可以编译导入全部模块的审计根并做一次全闭包重放：

```powershell
lake env lean -j1 -o objects/AllModules.olean audit/AllModules.lean
lake env leanchecker --fresh -v AllModules
lake env leanchecker --fresh -v EntryTwenty
lake env leanchecker --fresh -v PublicAudit
```

`AllModules.lean` 由 `build-order.txt` 生成，导入本包全部 Lean 模块。`EntryTwenty` 和 `PublicAudit` 是本包的主入口/类型审计根。全闭包重放通过后，按模块的普通 `leanchecker -v` 可作为更细的附加检查。

## 检查项

* `source-map.json` 中的每个公开 Lean 文件 SHA-256 与 `SHA256SUMS.txt` 对照。
* 全部 356 个模块按拓扑序编译，退出码为 0。中断后可在同目录加 `--skip-existing` 续跑（编译按 `objects/`、重放按 `audit/replay-ok/` 标记跳过）；这些标记和构建日志不作为发布内容提交。
* `leanchecker -v` 对全部模块重放，退出码为 0。
* `EntryTwenty` 和 `audit/PublicAudit` 的空环境重放。
* 主声明依赖只出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。
* 不把上游 `Shared`、秩条件或交叠条件误写为主定理的必要假设。

## 限制

本包的数学范围见 [THEOREMS.md](THEOREMS.md)。无秩大素数、二十一/二十三/二十五人、二十二人剩余情形、任意人数两个核心和完整二十人猜想都不是本包 Lean 验收的内容。公开 `T2` 只用于量词对照，不表示网站验收或正式题提交。
