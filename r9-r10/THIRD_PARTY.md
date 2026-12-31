# 署名与第三方说明

* **LonelyRunner**：原代码和公开文档作者 Cheng Li，Apache-2.0。旧仓库的英文论文为 CC-BY-4.0（本 R9–R10 目录不复制论文和旧 `Tablet/` 子树）。本版本只新增 R9–R10 的 Lean 模块、证明说明和验收材料。
* **Goldbach Proofs / public T2**：[CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs)，Apache-2.0；本次对照提交 `4db6efecd57cd09ffc489882e537a3d6febb8e29`，文件 `lean/Conjectures/LonelyRunner/PrimeBlockVerticalDissectionAssembly.lean`，git blob `1899ee7d401b4aca2a0da081d280717160b85280`。未把该仓库源码复制进本目录。
* **历史有限网格工具**：`PrimeBlockTools.lean` 首部注明其有限网格计数沿用了 `Orc-Lee-Chem/LonelyRunner` 提交 `2d0f3ded` 中的 `SingleSpeedMeasure` 和 `CoprimeGridCount`（Apache-2.0）。
* **构建环境**：Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。Mathlib 及其依赖按其各自许可从锁定版本获取，不在本包中复制。
* **AI 辅助**：本版本的材料由 AI 辅助整理、形式化与核验；这不构成同行评审、平台验收或对优先权的确认。
