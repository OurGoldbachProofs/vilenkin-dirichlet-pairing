# 任意底数的 Vilenkin–Dirichlet 跨基相干与逐位配对 / Vilenkin–Dirichlet Cross-Basis Coherence and Digit Pairing

本仓库为模 $`b^k`$ 的本原 Dirichlet 特征与 Vilenkin–Chrestenson 数字基提供 **Lean 4.36.0 部分形式化和社区证明框架**。源码给出跨基支撑不确定性的证明，以及带显式社区输入的装配定理。逐位配对给出的指数收缩及稀疏数字集合、固定数字和层的幂节省，属于该框架的目标结论。当前版本把所需的十项社区证明表示为 `Prop` 接口，并附带简短的自包含纸笔证明手稿。 [手稿 PDF](paper/main.pdf) · [装配定理](lean/VilenkinDirichletPairing/Assembly.lean) · [社区输入](lean/VilenkinDirichletPairing/Interfaces.lean)

This repository provides a **partial Lean 4.36.0 formalization and community proof scaffold** for primitive Dirichlet characters modulo $`b^k`$ and the Vilenkin–Chrestenson digit basis. It contains a proof of cross-basis support uncertainty and assembly theorems with explicit community inputs. Exponential digit-pairing contraction and power savings for sparse alphabets and fixed digit sums are target conclusions of the scaffold. The ten required community proofs are represented by `Prop` interfaces in this version, accompanied by a concise self-contained proof note. [Proof Note PDF](paper/main.pdf) · [Assembly theorems](lean/VilenkinDirichletPairing/Assembly.lean) · [Community inputs](lean/VilenkinDirichletPairing/Interfaces.lean)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![Mathlib fc4f59e5](https://img.shields.io/badge/Mathlib-fc4f59e5-informational)](lakefile.toml)
[![16 Goldbach tasks](https://img.shields.io/badge/Goldbach%20Tasks-16%20statements%20(10%20V1%20%2B%206%20V2)-blue)](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp2-l2-bilinear-master)
[![Proof Note PDF](https://img.shields.io/badge/Proof%20Note-paper%2Fmain.pdf-orange)](paper/main.pdf)
[![License Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

---

## 1. 引理一句话说明 / What This Lemma Does

社区任务针对模 $`H = b^k`$（$`b \ge 2`$，含十进制 $`b = 10`$ 等合数底）的本原 Dirichlet 特征 $`\chi`$ 与基-$`b`$ 数字（Vilenkin–Chrestenson）基。目标是构建一套无需单行 $`\ell^1`$ 谱预算的工具，得到以下结论。

1. **精确跨基分块与满导子非消失（任意 $`b \ge 3`$）**：在固定最低位点基下，Vilenkin–Dirichlet 交叉矩阵按末层导子严格分块；满足 $`a \cdot r_{h-1} \not\equiv c \pmod b`$ 的块恒严格为零，而在满导子允许块内（对所有 $`b \ge 3`$）由 Galois 轨道共轭性恒严格非零。
2. **任意底数两步转移算子与顶行 $`L(1,\chi)`$ 恒等式**：单步核上限满足 $`D_b(1/2) \le \frac{2}{\pi}(2 + \log b)`$，两步转移算子给出跨基相干指数 $`\gamma_b = \frac{1}{2} - \frac{1}{4}\log_b C_b \to \frac{1}{2}`$；同时奇特征顶位行的加权线性组合精确恢复有限余切和 $`/ L(1,\chi)`$。
3. **逐位镜像配对主定理（Eq. 8）**：
   - 仅用单行相干界 $`\times`$ 数字谱 $`\ell^1`$ 范数时，缺一数字被卡在 $`b \ge 9`$，固定数字和被卡在 $`b \ge 28`$，且任何尺寸 $`< \sqrt{H}`$ 的数字集合都被 $`\sqrt{H}`$ 密度墙锁死。
   - 通过**中点 $`b`$-进线性化** + **$`b`$-进逆元一步 Hensel 展开**，相位 $`e(-c(a+h_0)^{-1}y/b^n)`$ 精确分解为低位数字 $`a_{i+1}`$ 与镜像高位数字 $`y_{n-2-i}`$ 的双线性相位连乘（允许任意依赖更低位 $`a_{\le i}`$ 的纠缠相位 $`\varphi_i`$）。
   - 用**无需 SVD 的 5 行 Frobenius–$`2\times 2`$ 子式恒等式**给出每步严格收缩 $`\lVert Mx\rVert_2^2 \le (1-\Delta)\lVert x\rVert_2^2`$，递减剥离归纳得到主不等式：

```math
\left\lvert \mathbb{E}\left[f_{\mathrm{in}}(a)\, f_{\mathrm{out}}(y)\prod_{i=0}^{m-1} \varphi_i(a_{<i}, y_i)\, e\left(\frac{v a_i y_i}{b}\right)\right]\right\rvert \le \prod_{i=0}^{m-1} \rho_i.
```

4. **两大直接推论（均可带任意固定平移 $`h_0`$）**：
   - **突破 $`\sqrt{H}`$ 密度墙与 $`b \ge 9`$ 门槛**：对**任意 $`b \ge 3`$** 与任意含一对互素差数字的字母表 $`A`$（例如三进制缺一数字 $`\{0,1\}`$，或**十进制只用 $`\{0,1\}`$ 使得 $`\lvert E\rvert = 2^{k-1} \approx H^{0.301} \ll \sqrt{H}`$**），移位本原特征和均有统一相对幂节省 $`O(H^{-\eta})`$。
   - **突破 $`b \ge 28`$ 门槛**：对**任意 $`b \ge 2`$**（含二进制 $`b = 2`$、十进制 $`b = 10`$）与任意内部固定数字和层 $`\varepsilon k \le \sum_{j<k} x_j \le (b - 1 - \varepsilon)k`$，移位本原特征和均有统一相对幂节省 $`O(H^{-\eta})`$。

十项任务的 `Prop` 接口集中在 `Interfaces.lean`。装配定理在签名中列出所需输入，例如 `digit_pairing_uniform_contraction` 需要 `PairingStepContractionInput` 与 `DigitPairingMasterInput`。获取并引入具体证明后，用 `#print axioms` 核验最终结论的依赖。 [接口声明](lean/VilenkinDirichletPairing/Interfaces.lean) · [装配源码](lean/VilenkinDirichletPairing/Assembly.lean)

---

## 2. 依赖图与 10 个已上线社区任务 / Dependency DAG & Live Community Tasks

初版记录显示，十个子任务的命题通过了 `www.goldbach.tech` 的远端 Lean 4.36.0 类型检查（Mathlib `fc4f59e5`，任务批次 `job_ada2c13161ee20ed19b3f91e`）。前八题可以并行认领，最后两个推论依赖核心配对链。

```mermaid
flowchart TD
    T1["Task 1: Midpoint b-adic Linearization<br/>L-goldbach-vdp-midpoint-linearization"]
    T2["Task 2: Block-Selection Vanishing<br/>L-goldbach-vdp-block-selection"]
    T3["Task 3: Full-Conductor Non-Vanishing (b≥3)<br/>L-goldbach-vdp-full-conductor-nonvanishing"]
    T4["Task 4: Two-Step Transfer Op & D_b(1/2)<br/>L-goldbach-vdp-transfer-op-asymptotic"]
    T5["Task 5: Top-Row Cotangent / L(1,χ) Identity<br/>L-goldbach-vdp-top-row-l1-identity"]
    T6["Task 6: b-adic Inverse Mirror Factorization<br/>L-goldbach-vdp-b-adic-inverse-digit-step"]
    T7["Task 7: Single-Step Frobenius Contraction<br/>L-goldbach-vdp-pairing-step-contraction"]
    T8["Task 8: Master Digit-by-Digit Pairing (Eq. 8)<br/>L-goldbach-vdp-digit-pairing-master"]
    T9["Task 9: Sparse Alphabet / Missing-Digit Cor.<br/>L-goldbach-vdp-missing-digit-and-sparse-cor"]
    T10["Task 10: All-Base Fixed Digit-Sum Cor.<br/>L-goldbach-vdp-fixed-digit-sum-cor"]

    T1 --> T9
    T6 --> T9
    T7 --> T9
    T8 --> T9

    T1 --> T10
    T6 --> T10
    T7 --> T10
    T8 --> T10

    T2 -.->|"Assembly.lean"| DICH["vilenkin_dirichlet_block_dichotomy"]
    T3 -.->|"Assembly.lean"| DICH
    T7 -.->|"Assembly.lean"| UNIF["digit_pairing_uniform_contraction"]
    T8 -.->|"Assembly.lean"| UNIF
```

| # | 任务 ID (点击直达 `goldbach.tech`) | 角色 | 依赖 | 一句话内容 |
|---:|---|---|---|---|
| 1 | [`L-goldbach-vdp-midpoint-linearization`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-midpoint-linearization) | 并行叶引理 | 无 | 任意底数 $`b^k`$ 中点 $`b`$-进线性化 $`\chi(a+b^t y)=\chi(a)e(cuy/b^n)`$ |
| 2 | [`L-goldbach-vdp-block-selection`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-block-selection) | 并行叶引理 | 无 | 交叉基精确分块选择律：$`a\cdot r_{h-1}\not\equiv c\pmod b \implies`$ 内积严格为 $`0`$ |
| 3 | [`L-goldbach-vdp-full-conductor-nonvanishing`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-full-conductor-nonvanishing) | 并行叶引理 | 无 | 任意 $`b\ge 3`$ 满导子允许块处处非零（Galois 轨道 + $`2\parallel b`$ 无进位对） |
| 4 | [`L-goldbach-vdp-transfer-op-asymptotic`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-transfer-op-asymptotic) | 并行叶引理 | 无 | 两步转移算子上界与 $`D_b(1/2)\le \frac{2}{\pi}(2+\log b)`$（推出 $`\gamma_b\to 1/2`$） |
| 5 | [`L-goldbach-vdp-top-row-l1-identity`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-top-row-l1-identity) | 并行叶引理 | 无 | 奇本原特征顶位行加权和精确恢复余切和 $`/L(1,\chi)`$ |
| 6 | [`L-goldbach-vdp-b-adic-inverse-digit-step`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-b-adic-inverse-digit-step) | 并行叶引理 | 无 | $`b`$-进逆元镜像逐位展开（将 $`e(-c A^{-1}Y/b^n)`$ 拆为 $`\varphi_i(a_{\le i},y_{n-2-i})e(v a_{i+1}y_{n-2-i}/b)`$） |
| 7 | [`L-goldbach-vdp-pairing-step-contraction`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-pairing-step-contraction) | 并行叶引理 | 无 | 单步 $`b\times b`$ 矩阵显式收缩 $`\lVert Mx\rVert_2^2 \le (1-\Delta)\lVert x\rVert_2^2`$（5 行 Frobenius 子式，无需 SVD） |
| 8 | [`L-goldbach-vdp-digit-pairing-master`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-digit-pairing-master) | 并行核心定理 | 无 | **逐位配对主定理 (Eq. 8)**：含任意下位纠缠相位 $`\varphi_i(a_{<i},y_i)`$ 的多层期望界 $`\le \prod \rho_i`$ |
| 9 | [`L-goldbach-vdp-missing-digit-and-sparse-cor`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-missing-digit-and-sparse-cor) | 组合推论 | 1, 6, 7, 8 | **推论 1**：任意 $`b\ge 3`$ 缺一数字 / 超稀疏字母表（如十进制 $`\{0,1\}`$，$`\lvert E\rvert\ll\sqrt{H}`$）幂节省 |
| 10 | [`L-goldbach-vdp-fixed-digit-sum-cor`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-fixed-digit-sum-cor) | 组合推论 | 1, 6, 7, 8 | **推论 2**：任意 $`b\ge 2`$ 内部固定数字和层 $`\sum x_j = m`$ 上的移位本原特征幂节省 |

所有任务 JSON 完整保存在 [`tasks/vdp-tasks.json`](tasks/vdp-tasks.json)（V1，10 题）与 [`tasks/vdp2-tasks.json`](tasks/vdp2-tasks.json)（V2 升级，6 题，远端 Lean 4.36.0 类型检查批次 `job_b9d106bf2ca1c05d6946597f` 全部通过）。

### V2 升级任务列表（6 题：`L-goldbach-vdp2-*`）

| # | 任务 ID (点击直达 `goldbach.tech`) | 依赖 | 一句话内容 |
|---:|---|---|---|
| V2-1 | [`L-goldbach-vdp2-l2-bilinear-master`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp2-l2-bilinear-master) | 无（并行） | $`L^2(P)\times L^2(Q)`$ 双线性逐位配对主定理（解除 $`f_{\mathrm{in}},f_{\mathrm{out}}`$ 的 $`L^\infty`$ 限制） |
| V2-2 | [`L-goldbach-vdp2-shifted-c2-factorization`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp2-shifted-c2-factorization) | 无（并行） | 通用 $`\nu`$-偏移 $`b`$-进 $`C^2`$ 相位镜像分解（统一多点特征、多项式、Kloosterman、Weyl 与 $`g^x`$） |
| V2-3 | [`L-goldbach-vdp2-archimedean-hybrid-cor`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp2-archimedean-hybrid-cor) | 1, 6, 7, V2-1 | 全实轴 $`\sup_{\alpha\in\mathbb{R}}`$ Fourier 扭曲与任意混合模 $`\psi_q(x)\overline{\chi_{b^k}(x+h_0)}`$ 幂节省 |
| V2-4 | [`L-goldbach-vdp2-kloosterman-and-weyl-cor`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp2-kloosterman-and-weyl-cor) | 7, V2-1, V2-2 | 突破 $`\sqrt{H}`$ 的数字 Kloosterman 和、根邻域切除任意次多项式 Weyl 和与子群指数和 $`e_{p^k}(\beta g^x)`$ |
| V2-5 | [`L-goldbach-vdp2-composite-conductor-waring`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp2-composite-conductor-waring) | 1, 6, 7, V2-1 | 任意合数导子 $`d\mid b^k`$ 统一幂节省与 $`(\mathbb{Z}/b^k\mathbb{Z})^\times`$ 乘法数字 Waring 等分布定理 |
| V2-6 | [`L-goldbach-vdp2-histogram-and-markov-cor`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp2-histogram-and-markov-cor) | 1, 6, 7, V2-1 | 非独立数字测度：精确数字直方图（置换轨道）与 Zeckendorf（无相邻 `11`）Markov 移位 |

---

## 3. 仓库目录结构 / Repository Layout

```text
vilenkin-dirichlet-pairing/
├── lean-toolchain                             # leanprover/lean4:v4.36.0
├── lakefile.toml                              # Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
├── lean/
│   ├── VilenkinDirichletPairing.lean          # 顶层导入入口
│   └── VilenkinDirichletPairing/
│       ├── Defs.lean                          # 核心定义 (eAdd, baseDigit, vilenkinChar, pairingMatrix, ...)
│       ├── Interfaces.lean                    # V1 10 个社区拆题的精确类型化 Prop 接口 (0 custom axioms)
│       ├── Assembly.lean                      # V1 装配定理 (跨基不确定性、分块二分法、一致逐位指数收缩)
│       ├── Upgrades.lean                      # V2 6 个升级接口 + L²→L∞ 归约与 L² 指数收缩装配定理
│       └── Examples.lean                      # 8 个可直接复用的 Lean 4 使用例 (V1 + V2) + Harvest 收割模板
├── paper/
│   ├── main.tex                               # 简短自包含纸笔证明手稿（对应全部 16 项 V1+V2 社区任务）
│   └── main.pdf                               # 编译生成的 PDF
├── tasks/
│   ├── vdp-tasks.json                         # V1 10 个已上线 www.goldbach.tech 的拆题 JSON
│   └── vdp2-tasks.json                        # V2 6 个已上线 www.goldbach.tech 的升级拆题 JSON
├── scripts/
│   ├── verify_vdp_statements.py               # V1 零依赖 Python 数值复验脚本 (10/10 PASS)
│   ├── verify_vdp_statements.log              # V1 数值复验输出日志
│   ├── verify_vdp2_upgrades.py                # V2 零依赖 Python 数值复验脚本 (6/6 PASS, 0.09s)
│   └── verify_vdp2_upgrades.log               # V2 数值复验输出日志
└── README.md
```

---

## 4. 使用例 / Lean 4 Usage Examples

完整带注释代码见 [`lean/VilenkinDirichletPairing/Examples.lean`](lean/VilenkinDirichletPairing/Examples.lean) 与 [`lean/VilenkinDirichletPairing/Assembly.lean`](lean/VilenkinDirichletPairing/Assembly.lean)。

### 使用例 1：十进制仅用 `{0, 1}` 的超稀疏集合（$`\lvert E\rvert = 2^{k-1} \ll \sqrt{10^k}`$）

```lean
import VilenkinDirichletPairing

open VilenkinDirichletPairing

/-- 十进制仅允许高位数字取 {0, 1}，集合大小仅 ~ H^{0.301} ≪ √H，
    但对任意固定平移 h0 与任意本原特征 χ mod 10^k 仍有统一相对幂节省 C · (10^k)^{-η}。 -/
example (hAll : VdpAllInputs) :=
  Examples.example_base10_binary_digits_sub_sqrtH hAll
```

### 使用例 2：三进制缺一数字（绕过单行 $`\ell^1`$ 的 $`b \ge 9`$ 门槛）

```lean
example (hAll : VdpAllInputs) :=
  Examples.example_base3_missing_digit_two hAll
```

### 使用例 3：二进制 & 十进制固定数字和层（绕过单行 $`\ell^1`$ 的 $`b \ge 28`$ 门槛）

```lean
-- 二进制固定汉明权重 k/4 ≤ popcount(x) ≤ 3k/4（含任意固定平移 h0）
example (hAll : VdpAllInputs) :=
  Examples.example_base2_central_fixed_digit_sum hAll

-- 十进制固定数字和 k ≤ s_10(x) ≤ 8k
example (hAll : VdpAllInputs) :=
  Examples.example_base10_fixed_digit_sum hAll
```

### 使用例 4：自定义数字概率分布直接调用逐位配对主定理（Eq. 8）

如果你有自己的任意非均匀数字分布 $`(P_i, Q_i)`$（例如倾斜测度或随机掩码），只要每层都能找到一对非退化 $`2\times 2`$ 数字对使 `pairingStepDelta ≥ Δ0`，直接调用 `digit_pairing_uniform_contraction` 即可得到指数收缩 `(Real.sqrt (1 - Δ0)) ^ m`：

```lean
#check @VilenkinDirichletPairing.digit_pairing_uniform_contraction
-- 仅依赖 Task 7 (PairingStepContractionInput) + Task 8 (DigitPairingMasterInput)，
-- 自动处理任意依赖更低位 a_{<i} 的 1-有界纠缠相位 φ_i(a_{<i}, y_i)！
```

### 使用例 5：满导子非消失精确二分法（$`b \ge 3`$）与跨基支撑不确定性

```lean
-- 依赖 Task 2 + Task 3：对任意 b ≥ 3、本原 χ mod b^h、单位最低位 a、单位顶位频率 r_{h-1}，
-- 交叉基内积非零 ⇔ b ∣ (a * r_{h-1} - c)
#check @VilenkinDirichletPairing.vilenkin_dirichlet_block_dichotomy

-- 无条件纯 Mathlib（不依赖任何外部输入）：1 ≤ μ^2 * s_V * s_D
#check @VilenkinDirichletPairing.cross_basis_support_uncertainty
```

---

## 5. 社区证明收割与本地验证 / Harvesting Community Proofs & Verification

### 5.1 零依赖数值复验（< 1 秒）

脚本抽查十个任务陈述的有限实例，使用数值计算和误差容限。运行命令如下。

```bash
python3 scripts/verify_vdp_statements.py
```

### 5.2 Lean 4.36.0 编译与收割社区证明

```bash
lake exe cache get
lake build
```

当 `L-goldbach-vdp-*` 的十项证明可供导入时，可用 `Examples.lean` 底部的 `Harvest.lean` 模板构造 `vdpAllInputs_proved : VdpAllInputs`。在合入前，先用 `#check` 核对最终定理的陈述，再用 `#print axioms` 记录实际公理依赖。 [装配模板](lean/VilenkinDirichletPairing/Examples.lean)

## 署名与引用 / Attribution and citation

Visio Vanitas 提交了初版 Lean 框架、使用例与十项 Goldbach.tech 社区任务。初版 Git 提交记录的作者时间为 **2026-12-13 00:24:15（UTC+08:00）**。引用源码时可注明仓库和所用的提交。 [初版提交](https://github.com/OurGoldbachProofs/vilenkin-dirichlet-pairing/commit/e51fdaf) · [Apache-2.0](LICENSE) · [组织仓库规范](https://github.com/OurGoldbachProofs/math-repository-standard)
