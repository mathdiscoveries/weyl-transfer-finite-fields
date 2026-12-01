# Weyl Transfer Laws over Finite Fields: AB - BA = I Counts and Involution-Twisted Reductions

Lean 4.35 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/weyl-transfer-finite-fields
- **Repository:** https://github.com/mathdiscoveries/weyl-transfer-finite-fields
- **License:** Apache-2.0

## Scope and Coverage

This repository packages the audited `WeylTransferFiniteFields` Lean 4.35 + Mathlib library (19 library modules plus verification and sanity modules; zero `sorry` in the proof library, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only), matching all 18 compared theorems in `comparator.json`:

- **Unconditional main results (13 of 15 headline claims):** All six main theorems (Theorems 1–6: transpose, Hermitian, and ordinary vanishing and transfer laws, with `O_r(q) = {g : g g^T = I_r}` in every characteristic including `p = 2`), all six small-dimension specializations (Corollaries 7–12), AND Corollary 15 (the closed odd-`p` polynomial for `T_p(q)` and `T_3(q) = q^2(q^2 - 1)` via a self-contained pure-kernel proof of `|O_{2l+1}(q)|` in `OddOrthogonal.lean`) are proved unconditionally in pure-kernel Lean 4.
- **Exact generating-series reductions (Corollaries 13–14) and Hermitian decomposition (Proposition 26):** `hermNormalCount_eq_skewCommutingCount` proves `νU_m(q) = C^U_m(q)` unconditionally in every characteristic, while `weylSeries_isProdExpansion_iff` and `hermSeries_isProdExpansion_iff` prove the exact `x = u^p` biconditional reductions of the ordinary and Hermitian generating series to the cited external Feit–Fine (1960) and Fulman–Guralnick (2018, Theorem 3.7) Euler products (not in Mathlib; documented in `WeylTransferFiniteFields/BARRIERS.md`). The three coefficient transfer laws of Proposition 23 (`weyl_series_coeff`, `transpose_series_coeff`, `herm_series_coeff`) are also proved inside the audited library and verified in `Verify.lean`.

## Build and Check

```bash
lake build
```

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
