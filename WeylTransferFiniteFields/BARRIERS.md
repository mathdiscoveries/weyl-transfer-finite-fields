# Claims outside the Lean kernel, with their barriers

Every compared theorem in `Challenge.lean` (all 26 theorems in `comparator.json`) is proved
in pure-kernel Lean 4 (`WeylTransferFiniteFields`, zero `sorry`, zero `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only), covering 100% of the
self-contained claims in the companion paper: 13 of its 15 main results and 15 of its 17
abstract claims, with `439` declarations checked in `Verify.lean`. No compared theorem takes an unproved
hypothesis. Two generating-series identities from the companion finding rest on external
published Euler products that are not in Mathlib; each is reduced in Lean to an exact
biconditional with its cited product and documented below; these two external Euler
products (E1, E2 in the claims list of the companion archive,
https://mathdiscoveries.org/results/weyl-transfer-finite-fields) are what the remaining 2 main results (the
unconditional product identities of Corollaries 13 and 14) depend on.

## 1. Corollary 13 (`C'`): Feit–Fine generating-series product

- **Lean theorem:** `weylSeries_isProdExpansion_iff` (compared in `Challenge.lean`,
  unconditional biconditional):
  `IsProdExpansion (weylFactor F) (weylSeries F) ↔ IsProdExpansion (feitFineFactor F) (commutingSeries F)`.
  The library also provides the single-field atomic wrapper `FeitFineHyp F` and
  `weylSeries_isProdExpansion : FeitFineHyp F → IsProdExpansion (weylFactor F) (weylSeries F)`,
  plus the exact rational/real coefficient transfer `weyl_series_coeff`.
- **Outside-Lean input:** The classical Feit–Fine (1960) commuting-pair generating function,
  `∑_{m ≥ 0} C_m(q) x^m / |GL_m(q)| = ∏_{i ≥ 1} ∏_{j ≥ 0} (1 - q^{1 - j} x^i)^{-1}`,
  W. Feit and N. J. Fine, *Pairs of commuting matrices over a finite field*, Duke Math. J.
  27 (1960), no. 1, 91–94 (`doi:10.1215/S0012-7094-60-02709-5`), restated as Theorem 1.1 of
  J. Fulman and R. Guralnick, *Enumeration of commuting pairs in Lie algebras over finite
  fields*, Ann. Comb. 22 (2018), no. 2, 295–316 (`doi:10.1007/s00026-018-0390-4`).
- **Barrier class:** `external_literature_not_in_mathlib`.
- **Barrier:** Formalizing Feit–Fine's infinite-product identity from scratch requires the
  finite-field rational canonical form conjugacy-class parametrization of `M_m(F_q)`,
  centralizer orders over primary `F_q[T]`-modules, the finite-field polynomial Euler
  product, and `q`-Pochhammer partition identities, none of which is available in Mathlib.
- **What IS proved in the Lean kernel:** The vanishing theorem `weylCount_eq_zero_of_not_dvd`,
  the finite-dimensional transfer law `weylCount_transfer`, degree-zero counts, positivity
  of `|GL_n(q)|`, the coefficient identity `weyl_series_coeff`, power-series expansion
  `expand p` commuting with inverses (`expand_inv`, `expand_factor`), and coefficientwise
  product-expansion preservation (`tendsto_expand_iff`), giving the exact biconditional
  `weylSeries_isProdExpansion_iff`.

## 2. Corollary 14 (`B'`): Fulman–Guralnick unitary Lie algebra generating-series product

- **Lean theorem:** `hermSeries_isProdExpansion_iff` (compared in `Challenge.lean`,
  unconditional biconditional):
  `IsProdExpansion (hermFactor K q) (hermSeries K q) ↔ IsProdExpansion (fulmanGuralnickFactor q) (skewCommutingSeries K q)`.
  The library also provides the single-field atomic wrapper `FulmanGuralnickHyp K q` and
  `hermSeries_isProdExpansion : FulmanGuralnickHyp K q → IsProdExpansion (hermFactor K q) (hermSeries K q)`,
  plus the exact coefficient transfer `herm_series_coeff` and the Hermitian decomposition
  bijection `hermNormalCount_eq_skewCommutingCount`.
- **Outside-Lean input:** Theorem 3.7 of J. Fulman and R. Guralnick, *Enumeration of
  commuting pairs in Lie algebras over finite fields*, Ann. Comb. 22 (2018), no. 2,
  295–316 (`doi:10.1007/s00026-018-0390-4`, `arXiv:1611.05499`):
  `∑_{m ≥ 0} C^U_m(q) x^m / |U_m(q)| = ∏_{i ≥ 1} ∏_{l ≥ 0} (1 - (-1)^l q^{1 - l} x^i)^{-1}`,
  counting commuting pairs in the finite unitary Lie algebra `u_m(q)`.
- **Barrier class:** `external_literature_not_in_mathlib`.
- **Barrier:** Formalizing Fulman–Guralnick Theorem 3.7 requires the Wall/Springer
  classification of conjugacy classes and centralizer orders in the finite unitary Lie
  algebra `u_m(q)` across self-conjugate and conjugate-pair irreducible polynomials and
  Hermitian form invariants, which is absent from Mathlib.
- **What IS proved in the Lean kernel:** The vanishing theorem
  `hermWeylCount_eq_zero_of_not_dvd`, the finite-dimensional transfer law
  `hermWeylCount_transfer`, uniqueness of nondegenerate Hermitian forms over `F_{q^2}` in
  every characteristic including `p = 2`, the Hermitian decomposition bijection
  `hermNormalCount_eq_skewCommutingCount` (`νU_m(q) = C^U_m(q)` in every characteristic,
  Proposition 26), the coefficient transfer `herm_series_coeff`, and the exact
  biconditional `hermSeries_isProdExpansion_iff`.

## Formerly outside Lean, now proved unconditionally in pure-kernel Lean 4

- **Corollary 15 (`D2-3`) and classical odd orthogonal group order `|O_{2l+1}(q)|`:**
  Previously left as a written proof resting on Grove (2002) for `|O_{2l+1}(q)|`. Now
  proved completely from scratch in `WeylTransferFiniteFields/OddOrthogonal.lean` via
  sums-of-squares recurrences and the first-row Householder-reflection fibration, giving
  unconditional compared theorems `orthogonalCount_odd`, `transposeWeylCount_char_closed`,
  and `transposeWeylCount_three` (`T_3(q) = q^2(q^2 - 1)`).
- **Proposition 23 (`weyl_series_coeff`, `transpose_series_coeff`, `herm_series_coeff`)
  and Proposition 26 (`hermNormalCount_eq_skewCommutingCount`):**
  Previously held in external certificate-tier supplement files outside the audited library.
  Now integrated directly into `WeylTransferFiniteFields` (`SeriesTransfer.lean`,
  `HermDecomp.lean`, `Basic.lean`) and verified in `Verify.lean` with standard axioms only.
  All are compared in `Challenge.lean`: Proposition 23 coefficientwise for the ordinary,
  transpose and Hermitian series and as `S = PowerSeries.expand p T`
  (`weylSeries_eq_expand`, `transposeSeries_eq_expand`, `hermSeries_eq_expand`).
- **Proposition 21 (`weyl_canonical_reduction`) and Lemma 25 (`herm_decomp_and_skew_bijection`):**
  Previously left as written proofs wrapping internal matrix-level helpers. Now exposed and
  proved unconditionally in `Challenge.lean`, `Basic.lean`, `Reduction.lean`, and
  `HermDecomp.lean` (`26` compared theorems in `comparator.json`, `439` declarations in
  `Verify.lean`), achieving 100% pure-kernel Lean 4 coverage of all self-contained claims
  (ordinary/symmetric/Hermitian canonical `p`-cycle reduction, automorphism group isomorphism,
  odd-`p` `δ`-twist and char-2 alternating form-class transfer, explicit unique Hermitian
  decomposition, and general-`θ` skew-Hermitian bijection).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
