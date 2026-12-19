# Claims outside the Lean kernel, with their barriers

Every compared theorem in `Challenge.lean` (all 28 theorems in `comparator.json`) is proved
in pure-kernel Lean 4 (`WeylTransferFiniteFields`, zero `sorry`, zero `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only), covering 14 of the companion
paper's 15 main results and 16 of its 17 abstract claims, with `539` declarations checked in
`Verify.lean`. No compared theorem takes an unproved hypothesis. One generating-series identity
from the companion finding (Corollary 14) rests on an external published Euler product that is
not in Mathlib; it is reduced in Lean to an exact biconditional with its cited product and
documented below; this single external Euler product (E2 in the claims list of the companion
archive, https://mathdiscoveries.org/results/weyl-transfer-finite-fields) is what the remaining
1 main result (the unconditional product identity of Corollary 14) depends on.

## 1. Corollary 14 (`B'`): Fulman–Guralnick unitary Lie algebra generating-series product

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

- **Corollary 13 (`C'`) and classical Feit–Fine (1960) commuting-pair Euler product (`E1`):**
  Previously left as an external literature barrier (`FeitFineHyp`, Feit–Fine 1960
  `doi:10.1215/S0012-7094-60-02709-5`, restated as Theorem 1.1 of Fulman–Guralnick 2018).
  Now proved completely from scratch in pure-kernel Lean 4 across five self-contained library
  modules (`QSeries.lean`, `NilpotentPairs.lean`, `HenselTransfer.lean`, `PrimaryDecomp.lean`,
  `FeitFine.lean`) via Euler's `q`-exponential product, an image-filtration recurrence for
  nilpotent commuting pairs, Hensel lifting `K[T]/(T^e) ≃ₐ[F] F[X]/(P^e)`, Cayley–Hamilton +
  Chinese Remainder primary decomposition, and the finite-field polynomial zeta identity.
  Exposed unconditionally as compared theorems `feitFineHyp_all_finite_fields` (discharging
  `FeitFineHyp F` via `feitFineHyp_of_finite`) and `weylSeries_isProdExpansion_unconditional`
  (unconditional Corollary 13), while preserving all 26 legacy `Challenge.lean` signatures
  byte-identically (`28` compared theorems in `comparator.json`, `539` declarations in
  `Verify.lean`).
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
  Previously left as written proofs wrapping internal matrix-level helpers. Their compared
  statements are now presented in `Challenge.lean` (with Palomar Comparator `sorry`
  placeholders), and their unconditional library proofs in `Basic.lean`, `Reduction.lean`,
  and `HermDecomp.lean` are re-exported by `Solution.lean`. For Proposition 21, the compared
  statement proves existence of a `GL`-equivariant operator `L` satisfying `L^p = L` and the
  stated kernel-reduction, automorphism-group isomorphism, and symmetric/Hermitian form-class
  transfer properties (while `Reduction.lean` instantiates `L` via the explicit operator
  `LP p M` from `Algebra.lean` without exposing `LP` in the compared signature); Lemma 25
  proves the explicit unique Hermitian decomposition and general-`θ` skew-Hermitian bijection.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
