# Erdős's Minimum Overlap Problem (Erdős #36): $\mu \ge 761/2000 = 0.3805$

[![Lean 4 Verification](https://github.com/lluiseriksson/erdos-36-minimum-overlap/actions/workflows/lean_verify.yml/badge.svg)](https://github.com/lluiseriksson/erdos-36-minimum-overlap/actions/workflows/lean_verify.yml)

End-to-end **Lean 4 (v4.31.0) + Mathlib** formalization and zero-float, zero-$\pi$, pure-integer verification of a new **end-to-end Lean 4 formalization record** for **Erdős's Minimum Overlap Problem (Erdős #36, 1955 / Optimization Problems `C1b`)**:

$$\mu \ge \frac{761}{2000} = \mathbf{0.3805},$$

and, via our Lean 4 formalization of **Lemma 1 of Haugland (1996)** (*J. Number Theory* 58, 71–78) in `DiscreteToContinuous.lean`, for **every finite $n \ge 1$** and **every balanced subset $A \subseteq \{0, 1, \dots, 2n-1\}$ with $|A| = n$**:

$$2000 \cdot \max_{d \in \mathbb{Z}} \bigl|\{(a,b) \in A \times A^c : b - a = d\}\bigr| \ge 761 \cdot n.$$

## Mathematical Scope & Comparison

| Year | Author(s) | Lower Bound on $\mu$ | Method | End-to-End Lean 4 + Mathlib? |
| :--- | :--- | :--- | :--- | :--- |
| 1955 | Erdős | $0.25$ | Elementary counting | — |
| 1959 | Moser | $\sqrt{4-\sqrt{15}} \approx 0.356394$ | Bathtub variance | — |
| 2023 | E. P. White (*Acta Arith.* 208) | $0.379005$ | 20,000 $m\pi/2$ modes + CPLEX | No |
| 2026 | W. Kirschenman (`Kir2026b`, Nov 2026) | $19/50 = 0.3800^*$ | 28 boxes ($N=96, K=14$) | Yes (Lean 4.33.1) |
| **2026** | **L. Eriksson (this work)** | **$761/2000 = 0.3805$** | **5 boxes, $\le 8$ resonant modes** | **Yes (Lean 4.31.0, Lean record)** |
| 2026 | L. Price (GPT Pro, Jun 2026, [Erdős #36 forum](https://www.erdosproblems.com/forum/thread/36#post-7260)) | $0.38055470^*$ | 172 mean bins, Arb / `python-flint` | No (Python/Arb) |
| 2026 | Kirschenman / Sonny / Samar (Nov 2026) | $0.38059^*$ – $0.380635^*$ | Arb / 17-leaf $n=500$ Bessel SDP | No (Python/Arb/algebraic-only) |

We do **not** claim $0.3805$ as the highest numerical lower bound overall (stronger unformalized Python/Arb/SDP certificates reach $0.38055470^*$–$0.380635^*$). Rather, this work surpasses the peer-reviewed literature record (White 2023, $0.379005$) by $+0.001495$ and establishes a **new record for complete end-to-end Lean 4 + Mathlib formalization** of Erdős #36, improving Kirschenman's $0.3800$ Lean 4 proof by $+0.0005$ while using **$5.6\times$ fewer boxes** (5 intervals vs. 28 boxes) and **zero floats, zero $\pi$, zero `native_decide`**.

## Key Structural Breakthroughs

1. **Continuous Non-Integer Resonant Frequencies:** Rather than restricting to an integer harmonic lattice $m\pi/2$ (which straddles the true dual spectral peaks), our dual formulation places sparse exact dyadic frequencies directly on the dominant resonant modes $\xi \approx 5.94, 8.46, 12.40, 15.55, 19.55, 27.00, 34.20, 41.50$ together with low sine modes $\eta \in \{1.5, 2.5, 4.0, 5.5, 7.0\}$. Just **8 cosines + 4 sines** outperform 20,000 harmonic terms.
2. **Primal-Space Box Constraint & Exact Secant Second-Moment Bound:** Retains the sharp primal constraint $0 \le f(t) \le 1$ directly in the dual Lagrangian together with the exact secant bound $\int x^2 M_f(x)\,dx \le \frac{2}{3} + \frac{h_1+h_2}{2} E(M_f) - \frac{h_1 h_2}{2}$ across just **5 intervals** covering $E(M_f) \in [0, 9/20]$.
3. **Moser's 5-Line Bathtub Variance Tail:** For $|E(M_f)| \ge 9/20$, Moser's exact bathtub rearrangement inequality proves $(8 - 6 E(M_f)^2)\Omega^2 \ge 1$, giving $\Omega^2 \ge 200/1357 > (761/2000)^2$ with zero numerical certificates needed.
4. **Zero-Float, Zero-$\pi$, Zero-`Rat` Binary Fixed-Point Kernel Engine (`S = 2^50`):** Every dual certificate is verified inside the pure Lean 4 kernel (`by decide`, zero `native_decide`) using exact integer interval arithmetic, alternating degree-11/12 Taylor bounds on $|\theta| \le 1/4$, exact double-angle recursion, and second-derivative concavity sign certification (`Pos`/`Neg`/`Mix`) with exact antiderivatives.

## Formal Verification & Axiom Audit

All headline theorems live in `Erdos36/Main.lean`:
- `Erdos36.erdos_36_continuous_lower_bound`: proves `(761 : ℝ) / 2000 ≤ Ω` for every measurable profile `ValidProfile f` on `[-1, 1]`.
- `Erdos36.erdos_36_discrete_lower_bound`: proves `761 * n ≤ 2000 * M` for every finite `n ≥ 1` and balanced `A ⊆ Fin (2 * n)` (via our Lean 4 formalization of Haugland 1996, Lemma 1 in `DiscreteToContinuous.lean`).

### Reproducing Locally

```bash
# 1. Fetch prebuilt Mathlib oleans (Lean v4.31.0)
lake exe cache get

# 2. Build the full Lean 4 proof (all modules + 5 dual certificates + Moser tail + discrete bridge)
lake build

# 3. Audit axioms (strictly [propext, Classical.choice, Quot.sound], zero sorry/native_decide)
lake env lean CheckAxioms.lean

# 4. Run the standalone zero-dependency exact-integer Python verifier
python3 scripts/verify_certificates.py
```

## Module Map

- `Erdos36/TrigCore.lean` & `Erdos36/TrigEnclosure.lean`: Zero-Mathlib fixed-point (`S = 2^50`) integer interval arithmetic core, CBV strictness combinators (`forceInt`/`forceIv`), alternating degree-11/12 Taylor bounds, and verified double-angle `ivSinCos`.
- `Erdos36/CertCore.lean` & `Erdos36/CertChecker.lean`: Zero-Mathlib computable pure-`Int` verifier (`verifyCert`, `checkSegM`, `checkSegF`, `checkCertSummary`) and real-analytic soundness theorems.
- `Erdos36/ConcaveSecant.lean`: Second-derivative secant concavity bounds and exact `Pos`/`Neg`/`Mix` positive-part integration.
- `Erdos36/MoserVariance.lean`: Moser's bathtub variance bound and exact $|E(M)| \ge 9/20$ tail proof.
- `Erdos36/FourierOverlap.lean`: Fubini/shift master identity, all 5 exact moment/Fourier identities, and reflection symmetry $f(-t)$.
- `Erdos36/DiscreteToContinuous.lean`: Exact finite-$n$ step-function embedding `stepProfile n A` and piecewise-linear interpolation upper bound.
- `Erdos36/ContinuousDual.lean`: Continuous primal-box dual Lagrangian, exact derivatives, curvature bounds, and master duality inequality.
- `Erdos36/Cert0*.lean` .. `Erdos36/Cert4.lean`: The 5 certified intervals covering $E(M_f) \in [0, 9/20]$.
- `Erdos36/Main.lean`: Assembly of `erdos_36_continuous_lower_bound` and `erdos_36_discrete_lower_bound`.

## Author & License

**Lluis Eriksson** — Independent Researcher, Östersund, Sweden (`editor@airr.science`).  
Released under the MIT License (see `LICENSE`).
