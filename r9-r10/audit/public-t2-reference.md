# 公开 T2 对照记录

* 仓库：<https://github.com/CGandGameEngineLearner/goldbach-proofs>
* 提交：`4db6efecd57cd09ffc489882e537a3d6febb8e29`（main，核对时间 2026-12-31 06:18 UTC）
* 文件：`lean/Conjectures/LonelyRunner/PrimeBlockVerticalDissectionAssembly.lean`
* git blob：`1899ee7d401b4aca2a0da081d280717160b85280`
* 固定文件链接：<https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/4db6efecd57cd09ffc489882e537a3d6febb8e29/lean/Conjectures/LonelyRunner/PrimeBlockVerticalDissectionAssembly.lean>

## T2 的量词（按该提交）

T2 对 `N ≥ 20`、素数 `p`、`N² < p`、`v : Fin (N−1) → ℕ` 要求：

* `Function.Injective v` 且所有速度为正；
* `card {i | p ∣ v i} = 2*N/5`（`Nat` 除法，即 `⌊2N/5⌋`）；
* `Shared N p hp v hv hcard`；
* `m = N−1−2N/5`，`m − (N/8+2) < finrank W` 且 `finrank W ≤ m−2`，其中 `W` 是支撑至多三、每个整数系数绝对值至多 `20N−1` 的模 `p` 关系行空间；
* `400*N² < p`；
* 若 `finrank W ≤ m−3`，则 `8000*N³ < p`；
* 存在非空真子集 `S : Finset (Fin m)`，使所有跨割对满足 `|a|,|b| ≤ 20N−1` 下的 `F₂(20N)`，且对任意 `θ₁,θ₂` 有交叠下界；
* 结论：`∃ t>0` 使所有 `v_i` 的距离至少 `1/N`。

## `N = 20` 时的对照

* `2N/5 = 8`，`m = 11`；`m−(N/8+2) = 7`；所以公开秩区间为 `7 < finrank W ≤ 9`。
* `400*N² = 160000`。
* 公开 T2 已直接提供非平凡割与跨割短关系界。
* 本包的 `GB18.Assembly.nontrivial_partition` 只用“存在非平凡割、跨割满足 `F₂(400)`”这一部分；它不要求 `v` 单射、`Shared`、秩、交叠或额外的 `p` 下界。`F₂(400)` 自身推出 `p > 160000`。因此它蕴含这个 `N=20` 切片。
* 该对照不声称本包证明了完整公开 T2 的全部输入、没有运行网站验收，也没有把公开量词中的 `Shared` 或秩条件省略后冒充完整目标。

公开文件没有复制进本包；本记录只保存量词对照。
