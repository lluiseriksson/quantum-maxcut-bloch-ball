# Quantum Max-Cut: Exact Equal-Norm 2-Qubit Singlet Extremal States & Zero-Float Certified 0.61480 / 0.61184 Approximation Ratios

[![Verify Certificate & Lean 4.36.0](https://github.com/lluiseriksson/quantum-maxcut-bloch-ball/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/quantum-maxcut-bloch-ball/actions/workflows/ci.yml)

**Companion artifact for AIRR.SCIENCE record [`ARR-2026-6QPQZ4FN4V94N9WH`](https://airr.science/papers/ARR-2026-6QPQZ4FN4V94N9WH/)**  
**Author:** Lluis Eriksson (`editor@airr.science`)  
**Target constant:** `teorth/optimizationproblems` Constant `50a` — polynomial-time approximation ratio for Quantum Max-Cut ($C_{50}$).

## Main Certified Results

Using the exact equal-norm 2-qubit marginal-preserving singlet extremal state $E^*_{\mathrm{eq}}(c, t)$ at the Pythagorean Bloch length $c = \frac{999}{1049}$ ($\sqrt{1 - c^2} = \frac{320}{1049}$, $q_{\mathrm{crit}} = \frac{27}{37}$, $t_{\mathrm{crit}} = \frac{89}{1369}$) and uniform-marginal pointwise-realized Edmonds matching derandomization (which eliminates the $\widetilde{S}_0/\widetilde{S}_1/\widetilde{S}_2$ case split and fixes the random-matching correlation dependency in `[ALMPS25]` with zero surrogate error):

| Matching Polytope Bound | Prior Best (`[ALMPS25]` + `[GSS25]`/`[BBKL26]`) | Exact Ratio (this work) | **Zero-Float & Lean 4.36.0 Certified** | Parameters |
| :--- | :---: | :---: | :---: | :--- |
| `[APS25]` + `[BBKL26]` ($d = 1$) | `0.614277` | **`0.61480910`** | **`>= 61480 / 100000 = 0.61480`** | $c = \frac{999}{1049},\; \mu = \frac{9}{10}$ |
| `[GSS25]` ($d = 14/15$) | `0.611324` | **`0.61185072`** | **`>= 61184 / 100000 = 0.61184`** | $c = \frac{999}{1049},\; \mu = \frac{879}{1000}$ |

## Repository Structure

- `c/cert_qmc_1d.c`: 100% zero-float (`0 float`, `0 double`, `0 <math.h>`) C99 `__int128` outward-rounded certifier. Computes $\pi$ via Machin's formula, hypergeometric coefficients $C_1, \dots, C_{31}$, and 1D monotone Riemann lower bounds on the Branch-1 excess integral $B_c(s) = \int_{89/1369}^1 p_s(t)\,\delta_c(t)\,dt$ across 18 contiguous segments covering $[-1, -1/3]$ in **0.082 s**, emitting `cert_final.json`.
- `cert_final.json`: Exact 18-segment integer certificate (`scale = 10^15`).
- `python/verify_zero_float.py`: AST-audited pure `int`/`Fraction` verifier (zero floats, zero float libraries) checking the C source audit, exact rational Theorem 1 primal/dual SDP witnesses (including all 6 single-qubit Pauli marginals), Machin $\pi$ and $C_1 \dots C_{31}$, and every segment's Möbius endpoint bounds + $[-1/3, 0]$ linear bound.
- `python/verify_mpmath_iv.py`: Independent 100-bit `mpmath.iv` + 25-digit `mpmath.quad` soundness verifier confirming $B_{\mathrm{lo}} < B_c(s_a)$ on all 18 segments.
- `python/test_adversarial.py`: 13-test adversarial negative-control `pytest` suite.
- `python/gen_lean_cert.py`: Zero-float generator producing `lean/QmcBlochBall/CertifiedBounds.lean` from `cert_final.json`.
- `lean/QmcBlochBall/`: Standalone `Init`-only Lean 4.36.0 formalization (`0 Mathlib`, `0 sorry`, `0 native_decide`, `warningAsError = true`):
  - `TwoQubitExtremal.lean`: Exact SOS PSD proofs for the 4×4 Bell-basis primal state and dual arrow matrix (Branch 1 & Branch 2), plus the exact dominance identity $(D - s)(2D(D^2 - cq) - (D+s)(D^2 - q^2)) = (cq - D(D-s))^2 \ge 0$.
  - `MatchingReduction.lean`: Möbius linear-fractional endpoint lemma, positive & middle regime theorems, and exact algebraic nonnegativity of the realized matching gain $\Delta_{\mathrm{eq}}(c, q) \ge 0$ on both branches.
  - `CertifiedBounds.lean`: Pure kernel-checked (`decide`) contiguity and Möbius endpoint verification of all 18 segments + $[-1/3, 0]$ + $[0, 1/3)$.
  - `AuditAxioms.lean`: Axiom audit printing `#print axioms` for all 19 main theorems (zero `sorryAx`, zero `Lean.ofReduceBool`).

## Quick Reproduction

```bash
# 1. Compile and reproduce cert_final.json from scratch in <0.1s (zero floats)
gcc -O3 -Wall -Wextra -Werror c/cert_qmc_1d.c -o c/cert_qmc_1d
./c/cert_qmc_1d cert_reproduced.json
diff -u cert_final.json cert_reproduced.json

# 2. Run AST-audited zero-float Python verifier & adversarial pytest suite
python3 python/verify_zero_float.py cert_final.json
pytest -v python/test_adversarial.py

# 3. Build standalone Init-only Lean 4.36.0 proofs & audit axioms
cd lean
lake build
lake env lean QmcBlochBall/AuditAxioms.lean
```

## License

MIT License (see `LICENSE`).
