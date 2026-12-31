# GB18 LonelyRunner R9–R10

这是 [LonelyRunner](https://github.com/Orc-Lee-Chem/LonelyRunner) 仓库的 R9–R10 版本目录。它保存第九、十轮中与孤独跑者相关的已验收 Lean 4.36.0 源码、证明说明与验收摘要；不替代仓库原有的主线、论文或历史版本。

## 主要结论：指定参照者的二十人分支

取素数 `p`，取十九个正整数差速 `v : Fin 19 → ℕ`，并设其中恰有八个被 `p` 整除。令 `U = {i | p ∤ v i}`。若 `U` 能写成两个非空不交集合 `A`、`B` 的并，且任意跨割对 `i ∈ A, j ∈ B` 都没有绝对值都小于 `400` 的非零模 `p` 二项短关系，即

```text
∀ a b : ℤ, |a| < 400 → |b| < 400 → p ∣ a * v i + b * v j → a = 0 ∧ b = 0,
```

则存在实数 `t > 0`，使全部十九项都满足

```text
1 / 20 ≤ min (Int.fract (v i * t)) (1 - Int.fract (v i * t)).
```

Lean 声明为 `GB18.Assembly.nontrivial_partition`。这里：

* 不需要速度互异，也不需要对 `p` 另加下界。
* 对跨割一对，`{0,…,399}²` 中的 `160000` 个系数对模 `p` 互异，故 `p ≥ 160000`；`p` 为素数，故实际上 `p > 160000`。不需要把这个数另列为前提。
* 结论只涉及十九个正差速（等价于固定一个参照跑者后，归一化到零的十九个相对速度）。它不是完整的二十人孤独跑者猜想，不是任意人数的第二核心，也不声称网站已经验收。

同一条主证明还给出：排序后的单位速度、两支撑短关系空间秩至多 `9` 时也成立（`GB18.Modular.sorted_pairs_nine`）；三支撑、系数绝对值至多 `399` 的短关系空间秩至多 `9` 时也成立（`GB18.Modular.sorted_rank_nine`）。主证明不经过秩条件，因此这些秩界面是额外充分条件。

## 与公开 T2 的对应

本次核对的是 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 的提交 `4db6efecd57cd09ffc489882e537a3d6febb8e29`，文件 `lean/Conjectures/LonelyRunner/PrimeBlockVerticalDissectionAssembly.lean`（Git blob `1899ee7d401b4aca2a0da081d280717160b85280`）。该文件的 `T2` 在 `N = 20` 时要求：素数 `p`，`400 * N² < p`，十九个互异正整数速度，恰有八个被 `p` 整除；另有 `Shared`、短关系秩条件、跨割无短二项关系与交叠下界，并最终要求同一时刻。我们的 `nontrivial_partition` 在 `N = 20` 时只用其中“存在分离割且跨割无短二项关系”的部分，并且不需要互异、秩、`Shared` 或交叠下界；因此它蕴含公开 `T2` 的 `N = 20` 切片。我们只发布自己的定理；没有运行网站验收，没有提交正式题，不把这一蕴含写成完整 `T2` 或完整二十人结论。

公开量词与本项目定理的完整对照见 [THEOREMS.md](THEOREMS.md) 与 [VERIFICATION.md](VERIFICATION.md)。

## 本版本还包含的已验收专题

为避免把同一项目的不同结果重复投稿，这些专题均作为本版本的补充条目，而不是另一件作品：

* 一般人数、六重位移与投影：`EntrySix`、`EntryScaled`、`EntryWide`、`EntryField`、`EntryForest` 及 `05_LR_GeneralN` 源码。
* 双锚、漂移、有限增长链、无限增长比与轨道：`EntryCells`、`EntryDrift`、`EntryGrowth`、`EntryOrbit` 及 `08_LR_CorankOne` 源码；其中 `EntryDrift` 包含变锚/多锚的 `GB18.Group.grid_twenty`、`GB18.Group.slots1014`，`EntryGrowth` 包含 `GB18.Ratio.eleven_band` 等增长链结论。
* 第九轮多分支、双锚、增长比和模秩支撑：`R9MultiContinue`、`R9MultiFold`、`R9MultiSlopes`、`FieldAudit`、`FieldJoint`、`GainAudit`、`R9Multiple`、`R9ShortPair`、`ShiftRatio`，已随包放在 `lean/` 中。

这些条目分别有明确的量词和假设；本版本不把它们合并成一个更强的全称定理。特别是：一般二十人两个核心、任意人数第二核心和完整孤独跑者猜想均未解决；无秩的 `p ≥ 160000` 严格版本目前是纸证加精确计算，不是本 Lean 包中的验收定理，因此不在“已验收 Lean 声明”清单中。历史失败记录、未完成的 Lean、机器目录、构建日志和内部缓存不进入本版本。

## 目录

```text
LICENSE                 Apache License 2.0（沿用 LonelyRunner 仓库）
LICENSES/              原有论文的 CC-BY-4.0 许可文本（论文不在本包）
NOTICE                  署名和第三方说明
README.md               本文件
THEOREMS.md             精确 Lean 类型与范围
PROOF.md                证明结构说明
VERIFICATION.md         验收结果与公理检查摘要
REPRODUCE.md            从源码复核的步骤
lean/                   356 个 R9–R10 Lean 模块（去掉一个重复的 PrimeBlockTools 副本）
audit/                  公开验收入口、摘要与 public T2 对照记录
source-map.json         每个公开模块的来源、公开路径和 SHA-256
build-order.txt         去掉 Mathlib 等外部导入后的拓扑构建顺序
compile-options.json  需要与原始验收一致的逐模块 Lean 选项
SHA256SUMS.txt          本目录常规文件的 SHA-256
```

本版本的代码沿用仓库的 Apache-2.0；公开研究台源码的 Apache-2.0 出处和旧 `LonelyRunner` 的作者署名见 [NOTICE](NOTICE) 与 [THIRD_PARTY.md](THIRD_PARTY.md)。本目录中的数学说明由本项目整理，AI 辅助；不作为同行评审或平台正式验收。
