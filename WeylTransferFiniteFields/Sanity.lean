/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-!
# Sanity theorems for the frozen specification

Named theorems only, with no `sorry`:
* one hypothesis-satisfiability theorem per `Challenge.lean` theorem, whose type is
  `∃ b₁, …, ∃ bₙ, True` over every binder, hypotheses included;
* for each custom definition, an affirmative theorem (ground truth) and a
  negative theorem (a planted mutant it rejects).

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields

open Matrix

/-! ## Witness matrices over `ZMod 2` -/

/-- `E₁₂`, the elementary matrix with a single `1` in position `(0, 1)`. -/
abbrev e12 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]

/-- `E₂₁`, the elementary matrix with a single `1` in position `(1, 0)`. -/
abbrev e21 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 0; 1, 0]

/-- The upper unitriangular Jordan block `[[1, 1], [0, 1]]`. -/
abbrev jordan2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]

/-- `[[1, 1], [0, 0]]`, a matrix that is not normal for the transpose. -/
abbrev rowOnes : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 0]

/-! ## Hypothesis-satisfiability of every `Challenge.lean` theorem

Witnesses: `ZMod 2` (characteristic 2; `n = 1`, so `2 ∤ n`), `ZMod 3`
(characteristic 3) and `GaloisField 2 2` (4 elements, `q = 2`). -/

theorem weylCount_eq_zero_of_not_dvd_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ n : ℕ, ∃ _ : ¬ ringChar F ∣ n, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, 1,
    by rw [ZMod.ringChar_zmod_n]; decide, trivial⟩

theorem weylCount_transfer_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ m : ℕ, ∃ _ : 0 < m, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, 1, Nat.one_pos,
    trivial⟩

theorem weylCount_char_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, trivial⟩

theorem weylCount_two_of_ringChar_eq_two_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ _ : ringChar F = 2, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance,
    ZMod.ringChar_zmod_n 2, trivial⟩

theorem transposeWeylCount_eq_zero_of_not_dvd_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ n : ℕ, ∃ _ : ¬ ringChar F ∣ n, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, 1,
    by rw [ZMod.ringChar_zmod_n]; decide, trivial⟩

theorem transposeWeylCount_transfer_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ m : ℕ, ∃ _ : 0 < m, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, 1, Nat.one_pos,
    trivial⟩

theorem transposeWeylCount_char_of_ringChar_ne_two_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ _ : ringChar F ≠ 2, True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance,
    by rw [ZMod.ringChar_zmod_n]; decide, trivial⟩

theorem transposeWeylCount_two_of_ringChar_eq_two_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ _ : ringChar F = 2, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance,
    ZMod.ringChar_zmod_n 2, trivial⟩

theorem hermWeylCount_eq_zero_of_not_dvd_nonvacuous :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : Fintype K, ∃ _ : DecidableEq K,
      ∃ q : ℕ, ∃ _ : Fintype.card K = q ^ 2, ∃ n : ℕ,
        ∃ _ : ¬ ringChar K ∣ n, True :=
  ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, Classical.decEq _, 2,
    by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num),
    1, by rw [ringChar.eq (GaloisField 2 2) 2]; decide, trivial⟩

theorem hermWeylCount_transfer_nonvacuous :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : Fintype K, ∃ _ : DecidableEq K,
      ∃ q : ℕ, ∃ _ : Fintype.card K = q ^ 2, ∃ m : ℕ, ∃ _ : 0 < m, True :=
  ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, Classical.decEq _, 2,
    by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num),
    1, Nat.one_pos, trivial⟩

theorem hermWeylCount_char_nonvacuous :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : Fintype K, ∃ _ : DecidableEq K,
      ∃ q : ℕ, ∃ _ : Fintype.card K = q ^ 2, True :=
  ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, Classical.decEq _, 2,
    by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num),
    trivial⟩

theorem hermWeylCount_two_of_ringChar_eq_two_nonvacuous :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : Fintype K, ∃ _ : DecidableEq K,
      ∃ q : ℕ, ∃ _ : Fintype.card K = q ^ 2, ∃ _ : ringChar K = 2, True :=
  ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, Classical.decEq _, 2,
    by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num),
    ringChar.eq (GaloisField 2 2) 2, trivial⟩

theorem orthogonalCount_odd_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ _ : ringChar F ≠ 2, ∃ _ : ℕ, True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance,
    by rw [ZMod.ringChar_zmod_n]; decide, 1, trivial⟩

theorem transposeWeylCount_char_closed_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ l : ℕ, ∃ _ : ringChar F = 2 * l + 1, True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance, 1,
    ZMod.ringChar_zmod_n 3, trivial⟩

theorem transposeWeylCount_three_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ _ : ringChar F = 3, True :=
  ⟨ZMod 3, inferInstance, inferInstance, inferInstance,
    ZMod.ringChar_zmod_n 3, trivial⟩

theorem hermNormalCount_eq_skewCommutingCount_nonvacuous :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : Fintype K, ∃ _ : DecidableEq K,
      ∃ q : ℕ, ∃ _ : Fintype.card K = q ^ 2, ∃ _ : ℕ, True :=
  ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, Classical.decEq _, 2,
    by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num),
    1, trivial⟩

theorem weylSeries_isProdExpansion_iff_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, trivial⟩

theorem hermSeries_isProdExpansion_iff_nonvacuous :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : Fintype K, ∃ _ : DecidableEq K,
      ∃ q : ℕ, ∃ _ : Fintype.card K = q ^ 2, True :=
  ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, Classical.decEq _, 2,
    by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num),
    trivial⟩

theorem weyl_canonical_reduction_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, trivial⟩

theorem herm_decomp_and_skew_bijection_nonvacuous :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : Fintype K, ∃ _ : DecidableEq K,
      ∃ q : ℕ, ∃ _ : Fintype.card K = q ^ 2, ∃ _ : ℕ, True :=
  ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, Classical.decEq _, 2,
    by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num),
    1, trivial⟩

theorem weyl_series_coeff_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ _ : ℕ, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, 2, trivial⟩

theorem transpose_series_coeff_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F,
      ∃ _ : ℕ, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, 2, trivial⟩

theorem herm_series_coeff_nonvacuous :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : Fintype K, ∃ _ : DecidableEq K,
      ∃ q : ℕ, ∃ _ : Fintype.card K = q ^ 2, ∃ _ : ℕ, True :=
  ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, Classical.decEq _, 2,
    by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num),
    2, trivial⟩

theorem weylSeries_eq_expand_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, trivial⟩

theorem transposeSeries_eq_expand_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, trivial⟩

theorem hermSeries_eq_expand_nonvacuous :
    ∃ K : Type, ∃ _ : Field K, ∃ _ : Fintype K, ∃ _ : DecidableEq K,
      ∃ q : ℕ, ∃ _ : Fintype.card K = q ^ 2, True :=
  ⟨GaloisField 2 2, inferInstance, Fintype.ofFinite _, Classical.decEq _, 2,
    by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num),
    trivial⟩

theorem feitFineHyp_all_finite_fields_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, trivial⟩

theorem weylSeries_isProdExpansion_unconditional_nonvacuous :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, ∃ _ : DecidableEq F, True :=
  ⟨ZMod 2, inferInstance, inferInstance, inferInstance, trivial⟩

/-! ## `weylCount` -/

/-- Ground truth: `(E₁₂, E₂₁)` solves `AB - BA = 1` over `F_2`, so
`W_2(2) > 0`. -/
theorem weylCount_zmod2_two_pos : 0 < weylCount (ZMod 2) 2 :=
  Fintype.card_pos_iff.mpr ⟨⟨(e12, e21), by decide⟩⟩

/-- Rejects a mutant that counts commuting pairs: `1 × 1` matrices commute,
so `W_1(F)` is not positive. -/
theorem weylCount_one_not_pos (F : Type) [Field F] [Fintype F]
    [DecidableEq F] : ¬ 0 < weylCount F 1 := by
  rw [weylCount, Fintype.card_pos_iff]
  rintro ⟨⟨⟨A, B⟩, h⟩⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, mul_comm] at h00

/-! ## `commutingCount` -/

/-- Ground truth: `(0, 0)` commutes, so `C_m(F) > 0`. -/
theorem commutingCount_pos (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) : 0 < commutingCount F m :=
  Fintype.card_pos_iff.mpr ⟨⟨(0, 0), by simp⟩⟩

/-- Rejects a mutant that counts all pairs: `(E₁₂, E₂₁)` does not
commute. -/
theorem commutingCount_zmod2_two_ne_all :
    commutingCount (ZMod 2) 2 ≠
      Fintype.card
        (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  ne_of_lt (Fintype.card_subtype_lt (x := (e12, e21)) (by decide))

/-! ## `transposeWeylCount` -/

/-- Ground truth: `J = [[1, 1], [0, 1]]` solves `AAᵀ - AᵀA = 1` over `F_2`,
so `T_2(2) > 0`. -/
theorem transposeWeylCount_zmod2_two_pos : 0 < transposeWeylCount (ZMod 2) 2 :=
  Fintype.card_pos_iff.mpr ⟨⟨jordan2, by decide⟩⟩

/-- Rejects a mutant that counts normal matrices: every `1 × 1` matrix is
normal, so `T_1(F)` is not positive. -/
theorem transposeWeylCount_one_not_pos (F : Type) [Field F] [Fintype F]
    [DecidableEq F] : ¬ 0 < transposeWeylCount F 1 := by
  rw [transposeWeylCount, Fintype.card_pos_iff]
  rintro ⟨⟨A, h⟩⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply] at h00

/-! ## `transposeNormalCount` -/

/-- Ground truth: `0` is normal, so `ν_m(F) > 0`. -/
theorem transposeNormalCount_pos (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) : 0 < transposeNormalCount F m :=
  Fintype.card_pos_iff.mpr ⟨⟨0, by simp⟩⟩

/-- Rejects a mutant that counts all matrices: `[[1, 1], [0, 0]]` is not
normal over `F_2`. -/
theorem transposeNormalCount_zmod2_two_ne_all :
    transposeNormalCount (ZMod 2) 2 ≠
      Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  ne_of_lt (Fintype.card_subtype_lt (x := rowOnes) (by decide))

/-! ## `orthogonalCount` -/

/-- Ground truth: `1` is orthogonal, so `|O_m(F)| > 0`. -/
theorem orthogonalCount_pos (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) : 0 < orthogonalCount F m :=
  Fintype.card_pos_iff.mpr ⟨⟨1, by simp⟩⟩

/-- Rejects a mutant that counts all matrices: for `m ≥ 1`, `0` is not
orthogonal. -/
theorem orthogonalCount_ne_all (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) (hm : 0 < m) :
    orthogonalCount F m ≠ Fintype.card (Matrix (Fin m) (Fin m) F) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ne_of_lt (Fintype.card_subtype_lt (x := 0) ?_)
  simp

/-! ## `frobStar` -/

/-- Ground truth: for `q = 1`, `A^*` is the transpose. -/
theorem frobStar_one {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : frobStar 1 A = Aᵀ := by
  ext i j
  simp [frobStar]

/-- Rejects a mutant without the transpose: `E₁₂^* = E₂₁ ≠ E₁₂`. -/
theorem frobStar_e12_ne : frobStar 2 e12 ≠ e12 := by
  decide

/-! ## `hermWeylCount` -/

/-- Ground truth: over `F_2` with `q = 2`, `J^* = Jᵀ`, so `J` is a solution
and the count is positive. -/
theorem hermWeylCount_zmod2_pos : 0 < hermWeylCount (ZMod 2) 2 2 :=
  Fintype.card_pos_iff.mpr ⟨⟨jordan2, by decide⟩⟩

/-- Rejects a mutant that counts normal matrices: every `1 × 1` matrix
commutes with its `^*`, so `H_1` is not positive. -/
theorem hermWeylCount_one_not_pos (K : Type) [Field K] [Fintype K]
    [DecidableEq K] (q : ℕ) : ¬ 0 < hermWeylCount K q 1 := by
  rw [hermWeylCount, Fintype.card_pos_iff]
  rintro ⟨⟨A, h⟩⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [frobStar, Matrix.mul_apply, mul_comm] at h00

/-! ## `hermNormalCount` -/

/-- Ground truth: `0` commutes with `0^*`, so `νU_m > 0`. -/
theorem hermNormalCount_pos (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (q m : ℕ) : 0 < hermNormalCount K q m :=
  Fintype.card_pos_iff.mpr ⟨⟨0, by simp⟩⟩

/-- Rejects a mutant that counts all matrices: `[[1, 1], [0, 0]]` does not
commute with its `^*` over `F_2` with `q = 2`. -/
theorem hermNormalCount_zmod2_ne_all :
    hermNormalCount (ZMod 2) 2 2 ≠
      Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  ne_of_lt (Fintype.card_subtype_lt (x := rowOnes) (by decide))

/-! ## `unitaryCount` -/

/-- Ground truth: `1` is unitary over `F_2` with `q = 2`. -/
theorem unitaryCount_zmod2_pos : 0 < unitaryCount (ZMod 2) 2 2 :=
  Fintype.card_pos_iff.mpr ⟨⟨1, by decide⟩⟩

/-- Rejects a mutant that counts all matrices: `0` is not unitary. -/
theorem unitaryCount_zmod2_ne_all :
    unitaryCount (ZMod 2) 2 2 ≠
      Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  ne_of_lt (Fintype.card_subtype_lt (x := 0) (by decide))

/-! ## `skewCommutingCount` -/

/-- The pair `(0, 0)` satisfies the commuting and skew conditions over `F_2`
with exponent `2`, where `frobStar` is transpose. -/
theorem skewCommutingCount_zmod2_pos : 0 < skewCommutingCount (ZMod 2) 2 2 :=
  Fintype.card_pos_iff.mpr ⟨⟨(0, 0), by decide⟩⟩

/-- Rejects a mutant that counts all pairs: `E₁₂^* = E₂₁ ≠ -E₁₂`, so
`(E₁₂, 0)` is not a pair of skew-Hermitian matrices. -/
theorem skewCommutingCount_zmod2_ne_all :
    skewCommutingCount (ZMod 2) 2 2 ≠
      Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 2) ×
        Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  ne_of_lt (Fintype.card_subtype_lt (x := (e12, 0)) (by decide))

/-! ## `IsProdExpansion` -/

/-- Ground truth: the constant family `1` has product `1`. -/
theorem isProdExpansion_one :
    IsProdExpansion (fun _ : ℕ => (1 : PowerSeries ℝ)) 1 := fun n => by
  simp only [Finset.prod_const_one]
  exact tendsto_const_nhds

/-- Rejects a mutant limit: the constant family `1` does not have product
`0` (the constant coefficients stay at `1`). -/
theorem isProdExpansion_one_not_zero :
    ¬ IsProdExpansion (fun _ : ℕ => (1 : PowerSeries ℝ)) 0 := by
  intro h
  have h0 := h 0
  have hc : ∀ s : Finset ℕ,
      PowerSeries.coeff 0 (∏ _i ∈ s, (1 : PowerSeries ℝ)) = 1 := fun s => by
    simp
  simp only [hc, map_zero] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-! ## `weylSeries` and `commutingSeries` -/

/-- Ground truth: no `1 × 1` pair has `AB - BA = 1`, so the `u¹` coefficient
of `∑ W_n uⁿ / |GL_n|` is `0`. -/
theorem weylSeries_coeff_one (F : Type) [Field F] [Fintype F]
    [DecidableEq F] : PowerSeries.coeff 1 (weylSeries F) = 0 := by
  have hnd : ¬ ringChar F ∣ 1 := fun h =>
    (CharP.char_is_prime F (ringChar F)).one_lt.ne' (Nat.dvd_one.1 h)
  simp only [weylSeries, PowerSeries.coeff_mk]
  rw [weylCount_eq_zero_of_not_dvd F 1 hnd]
  simp

/-- Ground truth: `C_1 / |GL_1| > 0`. -/
theorem commutingSeries_coeff_one_pos (F : Type) [Field F] [Fintype F]
    [DecidableEq F] : 0 < PowerSeries.coeff 1 (commutingSeries F) := by
  simp only [commutingSeries, PowerSeries.coeff_mk]
  exact div_pos (by exact_mod_cast commutingCount_pos F 1)
    (by exact_mod_cast card_GL_pos F 1)

/-- Rejects the mutant that forgets the Weyl relation: the two series
differ at `u¹`. -/
theorem weylSeries_ne_commutingSeries (F : Type) [Field F] [Fintype F]
    [DecidableEq F] : weylSeries F ≠ commutingSeries F := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [weylSeries_coeff_one] at h1
  linarith [commutingSeries_coeff_one_pos F]

/-- Rejects the zero mutant. -/
theorem commutingSeries_ne_zero (F : Type) [Field F] [Fintype F]
    [DecidableEq F] : commutingSeries F ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [map_zero] at h1
  linarith [commutingSeries_coeff_one_pos F]

/-! ## `transposeSeries` and `transposeNormalSeries` -/

/-- Ground truth: every `1 × 1` matrix is normal, so the `u¹` coefficient
of `∑ T_n uⁿ / |O_n|` is `0`. -/
theorem transposeSeries_coeff_one (F : Type) [Field F] [Fintype F]
    [DecidableEq F] : PowerSeries.coeff 1 (transposeSeries F) = 0 := by
  have h0 : transposeWeylCount F 1 = 0 :=
    Nat.eq_zero_of_not_pos (transposeWeylCount_one_not_pos F)
  simp only [transposeSeries, PowerSeries.coeff_mk]
  rw [h0]
  simp

/-- Ground truth: `ν_1 / |O_1| > 0`. -/
theorem transposeNormalSeries_coeff_one_pos (F : Type) [Field F] [Fintype F]
    [DecidableEq F] : 0 < PowerSeries.coeff 1 (transposeNormalSeries F) := by
  simp only [transposeNormalSeries, PowerSeries.coeff_mk]
  exact div_pos (Nat.cast_pos.mpr (transposeNormalCount_pos F 1))
    (Nat.cast_pos.mpr (orthogonalCount_pos F 1))

/-- Rejects the mutant that forgets the relation `AAᵀ - AᵀA = 1`: the two
series differ at `u¹`. -/
theorem transposeSeries_ne_transposeNormalSeries (F : Type) [Field F]
    [Fintype F] [DecidableEq F] : transposeSeries F ≠ transposeNormalSeries F := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [transposeSeries_coeff_one] at h1
  linarith [transposeNormalSeries_coeff_one_pos F]

/-- Rejects the zero mutant. -/
theorem transposeNormalSeries_ne_zero (F : Type) [Field F] [Fintype F]
    [DecidableEq F] : transposeNormalSeries F ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [map_zero] at h1
  linarith [transposeNormalSeries_coeff_one_pos F]

/-! ## `hermSeries` and `skewCommutingSeries` -/

/-- Ground truth: no `1 × 1` matrix has `AA^* - A^*A = 1`, so the `u¹`
coefficient of `∑ H_n uⁿ / |U_n|` is `0`. -/
theorem hermSeries_coeff_one (K : Type) [Field K] [Fintype K]
    [DecidableEq K] (q : ℕ) : PowerSeries.coeff 1 (hermSeries K q) = 0 := by
  have h0 : hermWeylCount K q 1 = 0 :=
    Nat.eq_zero_of_not_pos (hermWeylCount_one_not_pos K q)
  simp only [hermSeries, PowerSeries.coeff_mk]
  rw [h0]
  simp

/-- Rejects the zero mutant: over `F_2` with `q = 2`, `H_2 > 0`. -/
theorem hermSeries_zmod2_ne_zero : hermSeries (ZMod 2) 2 ≠ 0 := by
  intro h
  have h2 := congrArg (PowerSeries.coeff 2) h
  simp only [hermSeries, PowerSeries.coeff_mk, map_zero] at h2
  have hpos : (0 : ℝ) < (hermWeylCount (ZMod 2) 2 2 : ℝ) /
      (unitaryCount (ZMod 2) 2 2 : ℝ) :=
    div_pos (by exact_mod_cast hermWeylCount_zmod2_pos)
      (by exact_mod_cast unitaryCount_zmod2_pos)
  linarith

/-- Ground truth: over `F_2` with `q = 2`, `C^U_1 / |U_1| > 0`. -/
theorem skewCommutingSeries_zmod2_coeff_one_pos :
    0 < PowerSeries.coeff 1 (skewCommutingSeries (ZMod 2) 2) := by
  simp only [skewCommutingSeries, PowerSeries.coeff_mk]
  have h1 : 0 < skewCommutingCount (ZMod 2) 2 1 :=
    Fintype.card_pos_iff.mpr ⟨⟨(0, 0), by decide⟩⟩
  exact div_pos (by exact_mod_cast h1)
    (by exact_mod_cast unitaryCount_pos (ZMod 2) 2 two_pos 1)

/-- Rejects the zero mutant. -/
theorem skewCommutingSeries_zmod2_ne_zero :
    skewCommutingSeries (ZMod 2) 2 ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [map_zero] at h1
  linarith [skewCommutingSeries_zmod2_coeff_one_pos]

/-! ## The four product factors -/

/-- Ground truth: the Feit–Fine factor is `1 + O(x)`. -/
theorem feitFineFactor_constantCoeff (F : Type) [Field F] [Fintype F]
    (ij : ℕ × ℕ) : PowerSeries.constantCoeff (feitFineFactor F ij) = 1 := by
  rw [feitFineFactor, PowerSeries.constantCoeff_inv,
    Proofs.Series.constantCoeff_factor, inv_one]

/-- Rejects the mutant without the leading `1` (whose inverse is `0`). -/
theorem feitFineFactor_ne_zero (F : Type) [Field F] [Fintype F] (ij : ℕ × ℕ) :
    feitFineFactor F ij ≠ 0 := by
  intro h
  have h1 := congrArg PowerSeries.constantCoeff h
  rw [feitFineFactor_constantCoeff, map_zero] at h1
  exact one_ne_zero h1

/-- Ground truth: the factor of Corollary 13 is `1 + O(u)`. -/
theorem weylFactor_constantCoeff (F : Type) [Field F] [Fintype F]
    (ij : ℕ × ℕ) : PowerSeries.constantCoeff (weylFactor F ij) = 1 := by
  rw [weylFactor_eq_expand, PowerSeries.constantCoeff_expand,
    feitFineFactor_constantCoeff]

/-- Rejects the mutant without the leading `1` (whose inverse is `0`). -/
theorem weylFactor_ne_zero (F : Type) [Field F] [Fintype F] (ij : ℕ × ℕ) :
    weylFactor F ij ≠ 0 := by
  intro h
  have h1 := congrArg PowerSeries.constantCoeff h
  rw [weylFactor_constantCoeff, map_zero] at h1
  exact one_ne_zero h1

/-- Ground truth: the Fulman–Guralnick factor is `1 + O(x)`. -/
theorem fulmanGuralnickFactor_constantCoeff (q : ℕ) (ij : ℕ × ℕ) :
    PowerSeries.constantCoeff (fulmanGuralnickFactor q ij) = 1 := by
  rw [fulmanGuralnickFactor, PowerSeries.constantCoeff_inv,
    Proofs.Series.constantCoeff_factor, inv_one]

/-- Rejects the mutant without the leading `1` (whose inverse is `0`). -/
theorem fulmanGuralnickFactor_ne_zero (q : ℕ) (ij : ℕ × ℕ) :
    fulmanGuralnickFactor q ij ≠ 0 := by
  intro h
  have h1 := congrArg PowerSeries.constantCoeff h
  rw [fulmanGuralnickFactor_constantCoeff, map_zero] at h1
  exact one_ne_zero h1

/-- Ground truth: the factor of Corollary 14 is `1 + O(u)`. -/
theorem hermFactor_constantCoeff (K : Type) [Field K] [Fintype K] (q : ℕ)
    (ij : ℕ × ℕ) : PowerSeries.constantCoeff (hermFactor K q ij) = 1 := by
  rw [hermFactor_eq_expand, PowerSeries.constantCoeff_expand,
    fulmanGuralnickFactor_constantCoeff]

/-- Rejects the mutant without the leading `1` (whose inverse is `0`). -/
theorem hermFactor_ne_zero (K : Type) [Field K] [Fintype K] (q : ℕ)
    (ij : ℕ × ℕ) : hermFactor K q ij ≠ 0 := by
  intro h
  have h1 := congrArg PowerSeries.constantCoeff h
  rw [hermFactor_constantCoeff, map_zero] at h1
  exact one_ne_zero h1

/-! ## `IsKerFrame`, `IsAdjointForm`, and `weylTwistDelta` -/

/-- Ground truth: the identity matrix is a frame of `ker 0`. -/
theorem isKerFrame_zero_one :
    IsKerFrame (0 : Matrix (Fin 1) (Fin 1) (ZMod 2))
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) :=
  ⟨fun _ _ h => by simpa using h,
    fun v => ⟨fun _ => ⟨v, by simp⟩, fun _ => by simp⟩⟩

/-- Rejects a mutant ignoring the kernel condition: `1` is not a frame of
`ker 1`. -/
theorem not_isKerFrame_one_one :
    ¬ IsKerFrame (1 : Matrix (Fin 1) (Fin 1) (ZMod 2))
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) := by
  rintro ⟨_, h⟩
  have h0 := (h (fun _ => 1)).2 ⟨fun _ => 1, by simp⟩
  have h00 := congrFun h0 0
  simp at h00

/-- Ground truth: the identity matrix is a nondegenerate symmetric form with
`1` self-adjoint. -/
theorem isAdjointForm_id_one :
    IsAdjointForm (RingHom.id (ZMod 2))
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1 1 := by
  have h1 : ((1 : Matrix (Fin 1) (Fin 1) (ZMod 2)).map (RingHom.id (ZMod 2)))ᵀ = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  exact ⟨h1, by simp, by rw [h1]⟩

/-- Rejects a degenerate mutant: the zero matrix has determinant `0`. -/
theorem not_isAdjointForm_zero :
    ¬ IsAdjointForm (RingHom.id (ZMod 2))
      (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) 1 0 := by
  rintro ⟨_, hdet, _⟩
  simp at hdet

/-- Ground truth: at `p = 3`, `δ = 1 * (-1) * 2 = 1` in `F_3`. -/
theorem weylTwistDelta_zmod3 : weylTwistDelta (ZMod 3) = 1 := by
  rw [weylTwistDelta, ZMod.ringChar_zmod_n]
  rw [show Finset.range 3 = Finset.range (0 + 1 + 1 + 1) from rfl]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial_succ, Nat.factorial_zero, pow_one, pow_zero]
  trans (-2 : ZMod 3)
  · push_cast
    ring
  · decide

/-- Rejects the constant-`1` mutant: at `p = 5`, `δ = 3 ≠ 1` in `F_5`. -/
theorem weylTwistDelta_zmod5_ne_one [Fact (Nat.Prime 5)] :
    weylTwistDelta (ZMod 5) ≠ 1 := by
  rw [weylTwistDelta, ZMod.ringChar_zmod_n]
  rw [show Finset.range 5 = Finset.range (0 + 1 + 1 + 1 + 1 + 1) from rfl]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero,
    Nat.factorial_succ, Nat.factorial_zero, pow_one, pow_zero]
  intro heq
  have h288 : ((288 : ℕ) : ZMod 5) = 1 := by
    rw [← heq]
    push_cast
    ring
  have h287 : ((287 : ℕ) : ZMod 5) = 0 := by
    have : ((287 : ℕ) : ZMod 5) = ((288 : ℕ) : ZMod 5) - 1 := by
      push_cast
      ring
    rw [this, h288, sub_self]
  have hdvd : ringChar (ZMod 5) ∣ 287 := (ringChar.spec (ZMod 5) 287).1 h287
  rw [ZMod.ringChar_zmod_n] at hdvd
  omega

/-! ## Proposition 23 witness -/

/-- Named hypothesis-satisfiability witness for Proposition 23: at `n = p` (the divisible
branch) each coefficient identity equates two positive reals, over `F_2` for
the ordinary and transpose series and over `F_4` with `q = 2` for the
Hermitian series, so none of the three holds only as `0 = 0`. -/
theorem prop23_series_coeff_witness :
    0 < (weylCount (ZMod 2) (ringChar (ZMod 2)) : ℝ) /
        Fintype.card (GL (Fin (ringChar (ZMod 2))) (ZMod 2)) ∧
      0 < (transposeWeylCount (ZMod 2) (ringChar (ZMod 2)) : ℝ) /
        orthogonalCount (ZMod 2) (ringChar (ZMod 2)) ∧
      ∃ K : Type, ∃ _ : Field K, ∃ _ : Fintype K, ∃ _ : DecidableEq K,
        ∃ q : ℕ, Fintype.card K = q ^ 2 ∧
          0 < (hermWeylCount K q (ringChar K) : ℝ) /
            unitaryCount K q (ringChar K) := by
  have herm : ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (q : ℕ), Fintype.card K = q ^ 2 →
        Fintype.card K = q ^ 2 ∧
          0 < (hermWeylCount K q (ringChar K) : ℝ) /
            unitaryCount K q (ringChar K) := by
    intro K _ _ _ q hq
    refine ⟨hq, ?_⟩
    rw [herm_series_coeff K q hq]
    rw [if_pos (dvd_refl _)]
    exact div_pos (Nat.cast_pos.mpr (hermNormalCount_pos K q _))
      (Nat.cast_pos.mpr (unitaryCount_pos K q (q_pos_of_card K q hq) _))
  refine ⟨?_, ?_, GaloisField 2 2, inferInstance, Fintype.ofFinite _,
    Classical.decEq _, 2, ?_⟩
  · rw [weyl_series_coeff]
    rw [if_pos (dvd_refl _)]
    exact div_pos (Nat.cast_pos.mpr (commutingCount_pos _ _))
      (Nat.cast_pos.mpr (card_GL_pos _ _))
  · rw [transpose_series_coeff]
    rw [if_pos (dvd_refl _)]
    exact div_pos (Nat.cast_pos.mpr (transposeNormalCount_pos _ _))
      (Nat.cast_pos.mpr (orthogonalCount_pos _ _))
  · exact herm _ _ _ _ 2
      (by rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num))

end WeylTransferFiniteFields
