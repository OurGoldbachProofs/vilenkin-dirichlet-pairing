# `vilenkin-dirichlet-pairing`

**Arbitrary-Base $b^k$ Vilenkin–Dirichlet Cross-Basis & Digit-by-Digit Pairing Lemma (Lean 4.36.0 Formalization & Community Task Split)**

**任意底数 $b^k$ Vilenkin–Dirichlet 跨基相干与逐位配对引理（Lean 4.36.0 完整形式化框架、使用例与社区拆题）**

[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)](lean-toolchain)
[![Mathlib fc4f59e5](https://img.shields.io/badge/Mathlib-fc4f59e5-informational)](lakefile.toml)
[![Tasks 10/10 Accepted](https://img.shields.io/badge/Goldbach%20Tasks-10%2F10%20Live-brightgreen)](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-digit-pairing-master)
[![License Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-lightgrey)](LICENSE)

---

## 1. 引理一句话说明 / What This Lemma Does

在模 $H = b^k$（任意底数 $b \ge 2$，含十进制 $b = 10$ 等合数底）的本原 Dirichlet 特征 $\chi$ 与基-$b$ 数字（Vilenkin–Chrestenson）基之间，本仓库形式化了一套**无需单行 $\ell^1$ 谱预算**的精确代数–分析工具链：

1. **精确跨基分块与满导子非消失（任意 $b \ge 3$）**：在固定最低位点基下，Vilenkin–Dirichlet 交叉矩阵按末层导子严格分块；满足 $a \cdot r_{h-1} \not\equiv c \pmod b$ 的块恒严格为零，而在满导子允许块内（对所有 $b \ge 3$）由 Galois 轨道共轭性恒严格非零。
2. **任意底数两步转移算子与顶行 $L(1,\chi)$ 恒等式**：单步核上限满足 $D_b(1/2) \le \frac{2}{\pi}(2 + \log b)$，两步转移算子给出跨基相干指数 $\gamma_b = \frac{1}{2} - \frac{1}{4}\log_b C_b \to \frac{1}{2}$；同时奇特征顶位行的加权线性组合精确恢复有限余切和 $/ L(1,\chi)$。
3. **逐位镜像配对主定理（Eq. 8 — 核心突破）**：
   - 仅用单行相干界 $\times$ 数字谱 $\ell^1$ 范数时，缺一数字被卡在 $b \ge 9$，固定数字和被卡在 $b \ge 28$，且任何尺寸 $< \sqrt{H}$ 的数字集合都被 $\sqrt{H}$ 密度墙锁死。
   - 通过**中点 $b$-进线性化** + **$b$-进逆元一步 Hensel 展开**，相位 $e(-c(a+h_0)^{-1}y/b^n)$ 精确分解为低位数字 $a_{i+1}$ 与镜像高位数字 $y_{n-2-i}$ 的双线性相位连乘（允许任意依赖更低位 $a_{\le i}$ 的纠缠相位 $\varphi_i$）。
   - 用**无需 SVD 的 5 行 Frobenius–$2\times 2$ 子式恒等式**给出每步严格收缩 $\|Mx\|_2^2 \le (1-\Delta)\|x\|_2^2$，递减剥离归纳得到主不等式：
     $$\left|\mathbb{E}\!\left[f_{\mathrm{in}}(a)\, f_{\mathrm{out}}(y)\prod_{i=0}^{m-1} \varphi_i(a_{<i}, y_i)\, e\!\left(\frac{v a_i y_i}{b}\right)\right]\right| \le \prod_{i=0}^{m-1} \rho_i.$$
4. **两大直接推论（均可带任意固定平移 $h_0$）**：
   - **突破 $\sqrt{H}$ 密度墙与 $b \ge 9$ 门槛**：对**任意 $b \ge 3$** 与任意含一对互素差数字的字母表 $A$（例如三进制缺一数字 $\{0,1\}$，或**十进制只用 $\{0,1\}$ 使得 $|E| = 2^{k-1} \approx H^{0.301} \ll \sqrt{H}$**），移位本原特征和均有统一相对幂节省 $O(H^{-\eta})$。
   - **突破 $b \ge 28$ 门槛**：对**任意 $b \ge 2$**（含二进制 $b = 2$、十进制 $b = 10$）与任意内部固定数字和层 $\varepsilon k \le \sum_{j<k} x_j \le (b - 1 - \varepsilon)k$，移位本原特征和均有统一相对幂节省 $O(H^{-\eta})$。

> **TCB 原则**：仓库中所有 Lean 4.36.0 文件均 **0 `sorry`、0 `admit`、0 `native_decide`、0 `Float`、0 自定义 `axiom`**。10 个社区拆题以类型化 `Prop` 接口（`Interfaces.lean`）暴露；社区证明收割完毕后，仅需在 `Harvest.lean` 中填入 10 行适配器即可获得完全无条件纯 Mathlib 定理（公理严格 $\subseteq$ `[propext, Classical.choice, Quot.sound]`）。

---

## 2. 依赖图与 10 个已上线社区任务 / Dependency DAG & Live Community Tasks

所有 10 个子任务均已通过 `www.goldbach.tech` 远端 Lean 4.36.0 (`Mathlib fc4f59e5`) 类型检查（`job_ada2c13161ee20ed19b3f91e`, `10/10 accepted`），**前 8 题全部可完全并行认领**，最后 2 个推论依赖于核心配对链：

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
| 1 | [`L-goldbach-vdp-midpoint-linearization`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-midpoint-linearization) | 并行叶引理 | 无 | 任意底数 $b^k$ 中点 $b$-进线性化 $\chi(a+b^t y)=\chi(a)e(cuy/b^n)$ |
| 2 | [`L-goldbach-vdp-block-selection`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-block-selection) | 并行叶引理 | 无 | 交叉基精确分块选择律：$a\cdot r_{h-1}\not\equiv c\pmod b \implies$ 内积严格为 $0$ |
| 3 | [`L-goldbach-vdp-full-conductor-nonvanishing`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-full-conductor-nonvanishing) | 并行叶引理 | 无 | 任意 $b\ge 3$ 满导子允许块处处非零（Galois 轨道 + $2\parallel b$ 无进位对） |
| 4 | [`L-goldbach-vdp-transfer-op-asymptotic`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-transfer-op-asymptotic) | 并行叶引理 | 无 | 两步转移算子上界与 $D_b(1/2)\le \frac{2}{\pi}(2+\log b)$（推出 $\gamma_b\to 1/2$） |
| 5 | [`L-goldbach-vdp-top-row-l1-identity`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-top-row-l1-identity) | 并行叶引理 | 无 | 奇本原特征顶位行加权和精确恢复余切和 $/L(1,\chi)$ |
| 6 | [`L-goldbach-vdp-b-adic-inverse-digit-step`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-b-adic-inverse-digit-step) | 并行叶引理 | 无 | $b$-进逆元镜像逐位展开（将 $e(-c A^{-1}Y/b^n)$ 拆为 $\varphi_i(a_{\le i},y_{n-2-i})e(v a_{i+1}y_{n-2-i}/b)$） |
| 7 | [`L-goldbach-vdp-pairing-step-contraction`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-pairing-step-contraction) | 并行叶引理 | 无 | 单步 $b\times b$ 矩阵显式收缩 $\|Mx\|_2^2 \le (1-\Delta)\|x\|_2^2$（5 行 Frobenius 子式，无需 SVD） |
| 8 | [`L-goldbach-vdp-digit-pairing-master`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-digit-pairing-master) | 并行核心定理 | 无 | **逐位配对主定理 (Eq. 8)**：含任意下位纠缠相位 $\varphi_i(a_{<i},y_i)$ 的多层期望界 $\le \prod \rho_i$ |
| 9 | [`L-goldbach-vdp-missing-digit-and-sparse-cor`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-missing-digit-and-sparse-cor) | 组合推论 | 1, 6, 7, 8 | **推论 1**：任意 $b\ge 3$ 缺一数字 / 超稀疏字母表（如十进制 $\{0,1\}$，$|E|\ll\sqrt{H}$）幂节省 |
| 10 | [`L-goldbach-vdp-fixed-digit-sum-cor`](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-vdp-fixed-digit-sum-cor) | 组合推论 | 1, 6, 7, 8 | **推论 2**：任意 $b\ge 2$ 内部固定数字和层 $\sum x_j = m$ 上的移位本原特征幂节省 |

所有任务 JSON 完整保存在 [`tasks/vdp-tasks.json`](tasks/vdp-tasks.json)。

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
│       ├── Interfaces.lean                    # 10 个社区拆题的精确类型化 Prop 接口 (0 custom axioms)
│       ├── Assembly.lean                      # 装配定理 (跨基不确定性、分块二分法、一致逐位指数收缩)
│       └── Examples.lean                      # 5 个可直接复用的 Lean 4 使用例 + Harvest 收割模板
├── tasks/
│   └── vdp-tasks.json                         # 10 个已上线 www.goldbach.tech 的拆题 JSON
├── scripts/
│   ├── verify_vdp_statements.py               # 零依赖 Python 数值复验脚本（<1s 验证全部 10 条命题）
│   └── verify_vdp_statements.log              # 数值复验输出日志 (10/10 PASS)
└── README.md
```

---

## 4. 使用例 / Lean 4 Usage Examples

完整带注释代码见 [`lean/VilenkinDirichletPairing/Examples.lean`](lean/VilenkinDirichletPairing/Examples.lean) 与 [`lean/VilenkinDirichletPairing/Assembly.lean`](lean/VilenkinDirichletPairing/Assembly.lean)。

### 使用例 1：十进制仅用 `{0, 1}` 的超稀疏集合（$|E| = 2^{k-1} \ll \sqrt{10^k}$）

```lean
import VilenkinDirichletPairing

open VilenkinDirichletPairing

/-- 十进制仅允许高位数字取 {0, 1}，集合大小仅 ~ H^{0.301} ≪ √H，
    但对任意固定平移 h0 与任意本原特征 χ mod 10^k 仍有统一相对幂节省 C · (10^k)^{-η}。 -/
example (hAll : VdpAllInputs) :=
  Examples.example_base10_binary_digits_sub_sqrtH hAll
```

### 使用例 2：三进制缺一数字（绕过单行 $\ell^1$ 的 $b \ge 9$ 门槛）

```lean
example (hAll : VdpAllInputs) :=
  Examples.example_base3_missing_digit_two hAll
```

### 使用例 3：二进制 & 十进制固定数字和层（绕过单行 $\ell^1$ 的 $b \ge 28$ 门槛）

```lean
-- 二进制固定汉明权重 k/4 ≤ popcount(x) ≤ 3k/4（含任意固定平移 h0）
example (hAll : VdpAllInputs) :=
  Examples.example_base2_central_fixed_digit_sum hAll

-- 十进制固定数字和 k ≤ s_10(x) ≤ 8k
example (hAll : VdpAllInputs) :=
  Examples.example_base10_fixed_digit_sum hAll
```

### 使用例 4：自定义数字概率分布直接调用逐位配对主定理（Eq. 8）

如果你有自己的任意非均匀数字分布 $(P_i, Q_i)$（例如倾斜测度或随机掩码），只要每层都能找到一对非退化 $2\times 2$ 数字对使 `pairingStepDelta ≥ Δ0`，直接调用 `digit_pairing_uniform_contraction` 即可得到指数收缩 `(Real.sqrt (1 - Δ0)) ^ m`：

```lean
#check @VilenkinDirichletPairing.digit_pairing_uniform_contraction
-- 仅依赖 Task 7 (PairingStepContractionInput) + Task 8 (DigitPairingMasterInput)，
-- 自动处理任意依赖更低位 a_{<i} 的 1-有界纠缠相位 φ_i(a_{<i}, y_i)！
```

### 使用例 5：满导子非消失精确二分法（$b \ge 3$）与跨基支撑不确定性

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

无需安装 Lean 即可立即对全部 10 条形式化命题进行精确数值交叉验证：

```bash
python3 scripts/verify_vdp_statements.py
```

### 5.2 Lean 4.36.0 编译与收割社区证明

```bash
lake exe cache get
lake build
```

当 `L-goldbach-vdp-*` 的 10 个社区证明在 `goldbach-proofs` 中全部闭合后，新建 `lean/VilenkinDirichletPairing/Harvest.lean` 按 `Examples.lean` 底部模板填入 10 行构造即可得到完全无条件的 `vdpAllInputs_proved : VdpAllInputs`，并用 `#print axioms` 核验公理严格属于 `[propext, Classical.choice, Quot.sound]`。
