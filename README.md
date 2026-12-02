# Weyl Transfer Laws over Finite Fields: AB - BA = I Counts and Involution-Twisted Reductions

Lean 4.35 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/weyl-transfer-finite-fields
- **Repository:** https://github.com/mathdiscoveries/weyl-transfer-finite-fields
- **License:** Apache-2.0

## Scope and Coverage

This repository packages the `WeylTransferFiniteFields` Lean 4.35 + Mathlib library (20 library modules plus verification and sanity modules; 25 declarations verified in `Verify.lean`; zero `sorry` in the proof library, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only). Unified coverage (G11): **20 of 20 compared claims proved unconditionally in pure-kernel Lean 4** (Palomar Comparator PASS, `errors=[]`; 100% of self-contained claims in the companion paper), with **2 cited external Euler products (`E1`, `E2`) outside Lean** (`WeylTransferFiniteFields/BARRIERS.md`):

- **Vanishing, transfer, small-dimension, and closed odd-`p` counts (Theorems 1–6, Corollaries 7–12, Corollary 15, and `|O_{2l+1}(q)|`):** All six main theorems (transpose, Hermitian, and ordinary vanishing and transfer laws, with `O_r(q) = {g : g g^T = I_r}` in every characteristic including `p = 2`), all six small-dimension specializations (Corollaries 7–12), AND Corollary 15 (the closed odd-`p` polynomial for `T_p(q)` and `T_3(q) = q^2(q^2 - 1)` via a self-contained pure-kernel proof of `|O_{2l+1}(q)|` in `OddOrthogonal.lean`) are proved unconditionally in pure-kernel Lean 4.
- **Canonical reduction, Hermitian decomposition, and generating-series reductions (Propositions 21, 23, 26, Lemma 25, Corollaries 13–14):** `weyl_canonical_reduction` proves the canonical `p`-cycle reduction, group isomorphism (`Equiv` with multiplicativity) `Aut(V) -> Aut(W)`, and symmetric/Hermitian form-class transfer across all characteristics (Proposition 21, `Reduction.lean`); `herm_decomp_and_skew_bijection` and `hermNormalCount_eq_skewCommutingCount` prove the explicit unique Hermitian decomposition, general-`θ` skew-Hermitian bijection, and `ν^U_m(q) = C^U_m(q)` unconditionally in every characteristic (Lemma 25 and Proposition 26, `HermDecomp.lean`); `weylSeries_isProdExpansion_iff` and `hermSeries_isProdExpansion_iff` prove the exact `x = u^p` biconditional reductions of the ordinary and Hermitian generating series to the two cited external Euler products outside Mathlib (`E1` Feit–Fine 1960 and `E2` Fulman–Guralnick 2018 Theorem 3.7, documented in `WeylTransferFiniteFields/BARRIERS.md`). The three coefficient transfer laws of Proposition 23 (`weyl_series_coeff`, `transpose_series_coeff`, `herm_series_coeff`) are also proved inside the library and verified in `Verify.lean`.

## Build and Check

```bash
lake build
```

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
