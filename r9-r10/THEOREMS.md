# 精确 Lean 类型与本版本范围

所有声明均为 Lean 4.36.0、Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` 下的本机验收结果。完整 `#check` 输出见 `audit/`；本文件只列主入口和范围边界。

## 1. 二十人任意分离割

`GB18.Assembly.nontrivial_partition`：

```lean
theorem nontrivial_partition (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hcut : ∃ A B : Finset (Fin 19), A ∪ B = univ.filter (fun i => ¬p ∣ v i) ∧
      Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧
      ∀ i ∈ A, ∀ j ∈ B, ∀ a b : ℤ, |a| < 400 → |b| < 400 →
        (p:ℤ) ∣ a*v i+b*v j → a=0 ∧ b=0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤
      min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t))
```

结论是十九个正差速到最近整数的距离均至少 `1/20`。它不需要 `v` 单射，也不需要额外假设 `p` 的大小；`F₂(400)` 已自动推出 `p > 160000`。

## 2. 秩九界面

`GB18.Modular.any_numbering_rank_nine` 对任意编号的十一条单位行使用两支撑短关系空间：

```lean
theorem any_numbering_rank_nine (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hin : Set.InjOn e ↑(units (N:=20) p v))
    (hr : ∀ i ∈ units (N:=20) p v, r (e i) = (v i : ZMod p))
    (hd : finrank (ZMod p) (pairSpace r) ≤ 9) :
    lonely 20 v
```

排序后的版本：

```lean
theorem sorted_pairs_nine (hp : p.Prime) (h : Function.Injective v)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : finrank (ZMod p) (pairSpace (sorted h hm)) ≤ 9) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤
      min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t))
```

`sorted_rank_nine` 把 `pairSpace` 换成 `shortSpace`（三支撑、系数绝对值至多 `399`）；因 `pairSpace ≤ shortSpace`，三支撑秩至多 `9` 也足够：

```lean
theorem sorted_rank_nine (hp : p.Prime) (h : Function.Injective v)
    (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hd : finrank (ZMod p) (shortSpace (sorted h hm)) ≤ 9) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1/(20:ℝ) ≤
      min (Int.fract ((v i:ℝ)*t)) (1-Int.fract ((v i:ℝ)*t))
```

`pairSpace` 是支撑至多二、每个整数系数绝对值至多 `399` 的行所张成的 `ZMod p` 子空间；`shortSpace` 允许支撑至多三。它们不是有理余秩空间，也不是把所有模关系行都算进去的空间。

## 3. 排序割与失败条件

`GB18.Modular.sorted_partition` 从排序后十一列的任意非平凡割及跨割 `F₂(400)` 直接推出原速度结论。`GB18.Modular.failure_forces_pairs` 给出反设下的界限：

```lean
theorem failure_forces_pairs (hp : p.Prime) (hv : ∀ i, 0 < v i)
    (hm : (univ.filter (fun i => p ∣ v i)).card = 8)
    (hin : Set.InjOn e ↑(units (N:=20) p v))
    (hr : ∀ i ∈ units (N:=20) p v, r (e i) = (v i : ZMod p))
    (hl : ¬ lonely 20 v) :
    finrank (ZMod p) (pairSpace r) = 10 ∧
      pairSpace r = shortSpace r ∧ shortSpace r = allRows r
```

`GB18.Assembly.any_cut`、`double_cut`、`unrestricted_triple` 分别统一任意割、两侧至少两项的割与三弧估计；`twenty_two_sides` 和 `twenty_singleton` 是双星与“十加一”单列的末段。证明结构和对应文件见 [PROOF.md](PROOF.md)。

## 4. 本版本包含但不在主定理中的专题

这些专题是独立验收的声明，不能用主定理的假设替换它们的假设：

* 一般人数：`GB18.Multi.vertical_samples`、`GB18.Multi.vertical_balanced_uniform`、`GB18.Multi.vertical_relaxed_uniform`；聚合入口 `EntrySix`、`EntryScaled`、`EntryWide`、`EntryField`、`EntryForest`。
* 双锚、漂移和增长：`GB18.Phase.many_safe`、`GB18.Drift.plan_twenty`、`GB18.Group.grid_twenty`、`GB18.Group.slots1014`、`GB18.Ratio.eleven_band`、`GB18.Ratio.eleven_clock`、`GB18.Ratio.twenty_free`；聚合入口 `EntryCells`、`EntryDrift`、`EntryGrowth`、`EntryOrbit`。
* 第九轮多分支、双锚、增长比和模秩支撑：`R9MultiContinue`、`R9MultiFold`、`R9MultiSlopes`、`FieldAudit`、`FieldJoint`、`GainAudit`、`R9Multiple`、`R9ShortPair`、`ShiftRatio`。

每个 `Entry*.lean` 都列出该专题的全部 `#check` 与传递公理；本机 `verified.json` 和独立重放记录保存在公开包的 `audit/`。

## 5. 明确不包含的范围

* 不把 `08_LR_CorankOne/Nine/FINAL160.md` 的无秩大素数纸证、二十一/二十三/二十五人的纸证、二十二人尚缺的一项、或任何未完成 Lean 的探索写成已验收 Lean 定理。
* 不声称完整二十人孤独跑者猜想、任意人数第二核心或整个孤独跑者猜想已经解决。
* 不把公开 `T2` 的整项网站题或完整量词写成已经由本机 Lean 验收；只说明本定理蕴含其 `N = 20` 切片。
* 不把速度互异、`Shared`、`p > N²` 等公开接口条件当作本定理必需；本定理的假设以 `nontrivial_partition` 的类型为准。
