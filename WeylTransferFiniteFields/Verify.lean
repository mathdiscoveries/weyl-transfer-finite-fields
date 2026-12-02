/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Basic

/-!
# WeylTransferFiniteFields Verification Entrypoint

Every compared theorem of `Challenge.lean` has its axiom footprint printed
below, restricted to `{propext, Classical.choice, Quot.sound}`
(`allow_native_decide: false`), followed by supporting library results (the
normalized series coefficient transfers and the two conditional series
wrappers).
Generated and checked by AI systems.
-/

#print axioms WeylTransferFiniteFields.weylCount_eq_zero_of_not_dvd
#print axioms WeylTransferFiniteFields.weylCount_transfer
#print axioms WeylTransferFiniteFields.weylCount_char
#print axioms WeylTransferFiniteFields.weylCount_two_of_ringChar_eq_two
#print axioms WeylTransferFiniteFields.transposeWeylCount_eq_zero_of_not_dvd
#print axioms WeylTransferFiniteFields.transposeWeylCount_transfer
#print axioms WeylTransferFiniteFields.transposeWeylCount_char_of_ringChar_ne_two
#print axioms WeylTransferFiniteFields.transposeWeylCount_two_of_ringChar_eq_two
#print axioms WeylTransferFiniteFields.hermWeylCount_eq_zero_of_not_dvd
#print axioms WeylTransferFiniteFields.hermWeylCount_transfer
#print axioms WeylTransferFiniteFields.hermWeylCount_char
#print axioms WeylTransferFiniteFields.hermWeylCount_two_of_ringChar_eq_two
#print axioms WeylTransferFiniteFields.orthogonalCount_odd
#print axioms WeylTransferFiniteFields.transposeWeylCount_char_closed
#print axioms WeylTransferFiniteFields.transposeWeylCount_three
#print axioms WeylTransferFiniteFields.hermNormalCount_eq_skewCommutingCount
#print axioms WeylTransferFiniteFields.weylSeries_isProdExpansion_iff
#print axioms WeylTransferFiniteFields.hermSeries_isProdExpansion_iff
#print axioms WeylTransferFiniteFields.weyl_canonical_reduction
#print axioms WeylTransferFiniteFields.herm_decomp_and_skew_bijection

#print axioms WeylTransferFiniteFields.weyl_series_coeff
#print axioms WeylTransferFiniteFields.transpose_series_coeff
#print axioms WeylTransferFiniteFields.herm_series_coeff
#print axioms WeylTransferFiniteFields.weylSeries_isProdExpansion
#print axioms WeylTransferFiniteFields.hermSeries_isProdExpansion
