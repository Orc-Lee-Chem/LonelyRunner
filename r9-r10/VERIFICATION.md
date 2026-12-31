# 验收摘要与范围

## 来源与包边界

本版本从 `GB18-R9`、`GB18-R9-Continue` 和 `GB18-R10` 的已验收源码中选取全部孤独跑者相关条目。公开包包含 356 个 Lean 模块：第十轮 218 个（01–05、08、11、12）与第九轮续研 138 个（03、04，含第九轮入口所需的基础支撑；重复且逐字相同的 `PrimeBlockTools.lean` 只保留一份）。白名单中的另一个 `PrimeBlockTools` 与保留文件 SHA-256 完全一致。

主入口为第十轮 `12_Verification/Twenty/EntryTwenty`。第十轮记录如下：

| 入口/组 | 模块 | theorem | 具名声明 | 公理核查 |
|---|---:|---:|---:|---:|
| EntryTwenty | 51 | 180 | 219 | 227 |
| R10 全部 18 组去重 | 374 | 1,218 | 354 其他声明 | 1,649 名称 |

第十轮 374 个模块全部完成双构建、逐模块普通重放与依赖核验；18 组空环境入口通过。`EntryTwenty` 的 51 个本地模块包括三弧、双星、单列、任意割、秩九、排序割和模运算接口。第九轮主清单 SHA-256 为

```text
94236233275c0f25587b5b5362b7f39ae4c9684d26926cdce40e42baf54ee024
```

本包保留了第九轮的锁定版本（Lean 4.36.0、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。

## 主定理的验收

* `GB18.Assembly.nontrivial_partition`：对十九个正整数、恰八个素数倍数、十一项非整除列的非空分离割与跨割 `F₂(400)` 推出正时刻与距离 `≥1/20`。不要求速度互异；`p > 160000` 由跨割 `400×400` 系数对的互异性推出。
* `GB18.Assembly.any_cut`、`double_cut`、`unrestricted_triple`：分别处理任意割、两侧各至少两项以及三弧估计。
* `GB18.Anchor.*`、`GB18.DoubleStar.*`、`GB18.Multi.*`：相位、双星、十加一单列、覆盖与标签估计。
* `GB18.Modular.sorted_rank_nine`、`sorted_pairs_nine`、`sorted_partition`、`any_numbering_rank_nine`、`failure_forces_pairs`：排序/任意编号的两支撑和三支撑短关系秩九界面，以及失败的秩十刻画。
* 主入口的 `#print axioms` 只含 `propext`、`Classical.choice`、`Quot.sound` 的子集。没有把任意网站验收当作本机结论。

## 公开副本独立复核

公开副本的 356 个 Lean 模块全部从公开目录重新编译（Lean 4.36.0 / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`），所有模块编译退出码为 0。以 `audit/AllModules.lean` 为导入根做 `leanchecker --fresh -v AllModules`，通过了全闭包空环境重放；`EntryTwenty` 另行以 `--fresh` 重放通过；`audit/PublicAudit.lean` 已编译并通过 `--fresh`。公开的 `audit/PublicAudit.txt` 记录主声明及相关公理检查，`audit/verification-summary.json` 记录本次公开副本的计数。按模块的普通重放驱动仍随包提供，但本次公开副本的完整性判定以全闭包 `AllModules` fresh 重放为准。

## 公开 T2 对照

对照仓库：`CGandGameEngineLearner/goldbach-proofs`，提交 `4db6efecd57cd09ffc489882e537a3d6febb8e29`，文件 `PrimeBlockVerticalDissectionAssembly.lean`，git blob `1899ee7d401b4aca2a0da081d280717160b85280`。其 `T2` 的 `N = 20` 切片要求 `400·N² < p`、十九个互异正整数速度、八个素数倍数、`Shared`、短关系秩条件、跨割无短二项关系、交叠下界等。我们的 `nontrivial_partition` 只使用其中的分离割与跨割无短关系部分，得到同一 `N = 20` 结论；它不声称完整 `T2`、完整二十人猜想、任意人数第二核心或网站验收。公开文件的 `T2` 本身使用 `Function.Injective` 和 `20*N` 高度；本定理允许重复速度，并自动推出更强的 `p > 160000`。

## 其他专题

* 一般人数：`EntrySix`、`EntryScaled`、`EntryWide`、`EntryField`、`EntryForest`。
* 双锚/变锚/Cells/漂移/增长/轨道：`EntryCells`、`EntryDrift`、`EntryGrowth`、`EntryOrbit`；`EntryDrift` 含 `GB18.Group.grid_twenty`、`GB18.Group.slots1014`。
* 第九轮多分支、双锚、增长比和模秩支撑：`R9MultiContinue`、`R9MultiFold`、`R9MultiSlopes`、`FieldAudit`、`FieldJoint`、`GainAudit`、`R9Multiple`、`R9ShortPair`、`ShiftRatio`。

这些专题的精确类型由各自 `Entry*.lean` 和 `audit/` 给出；不能把其中一个专题的假设移到另一个专题。它们的源码均为本地已验收的 Lean，未做外部同行评审。

## 未纳入的内容

`08_LR_CorankOne/Nine/FINAL160.md` 的无秩大素数纸证（28 页依赖精确有限表）、21/23/25/22 人的纸证或未闭合项、任意人数两个核心、完整二十人猜想、网站正式题与历史失败记录均不进入 Lean 已验收定理清单。内部日志、缓存、检查点和机器路径不随包发布。公开 `T2` 的量词只用于对照，不表示网站已经验收或本包已经提交正式题。
