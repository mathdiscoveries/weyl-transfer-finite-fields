/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The `2 × 2` counts in characteristic `2`

Direct proofs of Corollaries 8 and 10:
* `A * Aᵀ - Aᵀ * A = 1` holds iff `A = !![a, b; b + 1, a]`, so `T_2(q) = q ^ 2`;
* `A * B - B * A = 1` holds iff `A = !![a, b; c, a]`, `B = !![e, f; g, e]`
  with `b * g - c * f = 1`, so `W_2(q) = q ^ 2 * |SL_2(q)| = q ^ 3 (q ^ 2 - 1)`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix

/-- In a field of characteristic `2`, `2 = 0`. -/
theorem two_eq_zero_of_ringChar {F : Type} [Field F] (hp : ringChar F = 2) :
    (2 : F) = 0 := by
  have h := (ringChar.spec F 2).2 (by simp [hp])
  exact_mod_cast h

/-! ## `A * Aᵀ - Aᵀ * A = 1` -/

/-- In characteristic `2`, a `2 × 2` matrix satisfies `A * Aᵀ - Aᵀ * A = 1`
iff its diagonal is constant and `A 1 0 = A 0 1 + 1`. -/
theorem transpose_weyl_two_iff {F : Type} [Field F] (hp : ringChar F = 2)
    (A : Matrix (Fin 2) (Fin 2) F) :
    A * Aᵀ - Aᵀ * A = 1 ↔ A 1 1 = A 0 0 ∧ A 1 0 = A 0 1 + 1 := by
  have h2 := two_eq_zero_of_ringChar hp
  constructor
  · intro h
    have E00 := congrFun (congrFun h 0) 0
    have E01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at E00 E01
    have hsq : (A 0 1 - A 1 0 - 1) ^ 2 = 0 := by
      linear_combination E00 +
        (A 1 0 ^ 2 - A 0 1 * A 1 0 - A 0 1 + A 1 0 + 1) * h2
    have hbc : A 0 1 - A 1 0 - 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 hsq
    refine ⟨?_, ?_⟩
    · linear_combination E01 + (A 0 0 - A 1 1) * hbc
    · linear_combination (-1 : F) * hbc - h2
  · rintro ⟨hd, hc⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
      linear_combination (-A 0 1 - 1) * h2
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hd, hc]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hd, hc]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hd, hc]
      linear_combination A 0 1 * h2

/-- The solutions of `A * Aᵀ - Aᵀ * A = 1` in characteristic `2` are
parametrised by `(A 0 0, A 0 1)`. -/
def transposeWeylTwoEquiv {F : Type} [Field F] (hp : ringChar F = 2) :
    {A : Matrix (Fin 2) (Fin 2) F // A * Aᵀ - Aᵀ * A = 1} ≃ F × F where
  toFun A := (A.1 0 0, A.1 0 1)
  invFun x := ⟨!![x.1, x.2; x.2 + 1, x.1],
    (transpose_weyl_two_iff hp _).2 ⟨by simp, by simp⟩⟩
  left_inv A := by
    obtain ⟨hd, hc⟩ := (transpose_weyl_two_iff hp A.1).1 A.2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd, hc]
  right_inv x := by simp

/-- Corollary 10 for `p = 2`: `T_2(q) = q ^ 2`. -/
theorem card_transpose_weyl_two (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (hp : ringChar F = 2) :
    Fintype.card {A : Matrix (Fin 2) (Fin 2) F // A * Aᵀ - Aᵀ * A = 1} =
      Fintype.card F ^ 2 := by
  rw [Fintype.card_congr (transposeWeylTwoEquiv hp), Fintype.card_prod, sq]

/-! ## `A * B - B * A = 1` -/

/-- In characteristic `2`, `A * B - B * A = 1` for `2 × 2` matrices iff both
diagonals are constant and `A 0 1 * B 1 0 - A 1 0 * B 0 1 = 1`. -/
theorem weyl_two_iff {F : Type} [Field F] (hp : ringChar F = 2)
    (A B : Matrix (Fin 2) (Fin 2) F) :
    A * B - B * A = 1 ↔
      A 1 1 = A 0 0 ∧ B 1 1 = B 0 0 ∧ A 0 1 * B 1 0 - A 1 0 * B 0 1 = 1 := by
  have h2 := two_eq_zero_of_ringChar hp
  constructor
  · intro h
    have E00 := congrFun (congrFun h 0) 0
    have E01 := congrFun (congrFun h 0) 1
    have E10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at E00 E01 E10
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (A 0 0 - A 1 1) * E00 + A 0 1 * E10 + A 1 0 * E01
    · linear_combination (B 0 0 - B 1 1) * E00 + B 1 0 * E01 + B 0 1 * E10
    · linear_combination E00
  · rintro ⟨hA, hB, hdet⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination hdet
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
      linear_combination (-1 : F) * hdet - h2

/-- The solutions of `A * B - B * A = 1` in characteristic `2` are
parametrised by `(A 0 0, B 0 0)` and a matrix of determinant `1`. -/
def weylTwoEquiv {F : Type} [Field F] (hp : ringChar F = 2) :
    {AB : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F //
        AB.1 * AB.2 - AB.2 * AB.1 = 1} ≃
      F × F × SpecialLinearGroup (Fin 2) F where
  toFun x := (x.1.1 0 0, x.1.2 0 0,
    ⟨!![x.1.1 0 1, x.1.1 1 0; x.1.2 0 1, x.1.2 1 0], by
      rw [Matrix.det_fin_two_of]
      exact ((weyl_two_iff hp _ _).1 x.2).2.2⟩)
  invFun y := ⟨(!![y.1, y.2.2.1 0 0; y.2.2.1 0 1, y.1],
      !![y.2.1, y.2.2.1 1 0; y.2.2.1 1 1, y.2.1]), by
    refine (weyl_two_iff hp _ _).2 ⟨by simp, by simp, ?_⟩
    have h := y.2.2.2
    rw [Matrix.det_fin_two] at h
    simpa using h⟩
  left_inv x := by
    obtain ⟨hA, hB, -⟩ := (weyl_two_iff hp _ _).1 x.2
    apply Subtype.ext
    apply Prod.ext
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hA]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hB]
  right_inv y := by
    refine Prod.ext (by simp) (Prod.ext (by simp) (Subtype.ext ?_))
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- `|SL_2(q)| = q (q ^ 2 - 1)`. -/
theorem card_SL_two (F : Type) [Field F] [Fintype F] :
    (Nat.card (SpecialLinearGroup (Fin 2) F) : ℤ) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) ^ 2 - 1) := by
  have hSL := Matrix.card_SL_mul_card_units (n := Fin 2) (R := F)
  rw [Matrix.card_GL_field, Nat.card_units, Nat.card_eq_fintype_card (α := F)] at hSL
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one] at hSL
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have h1 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h2 : Fintype.card F ≤ Fintype.card F ^ 2 :=
    Nat.le_self_pow two_ne_zero _
  zify [hq.le, h1, h2] at hSL
  have hq1 : (Fintype.card F : ℤ) - 1 ≠ 0 := by
    have : (1 : ℤ) < Fintype.card F := by exact_mod_cast hq
    omega
  apply mul_right_cancel₀ hq1
  linear_combination hSL

/-- Corollary 8 for `p = 2`: `W_2(q) = q ^ 3 (q ^ 2 - 1)`. -/
theorem card_weyl_two (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hp : ringChar F = 2) :
    (Fintype.card
        {AB : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F //
          AB.1 * AB.2 - AB.2 * AB.1 = 1} : ℤ) =
      (Fintype.card F : ℤ) ^ 3 * ((Fintype.card F : ℤ) ^ 2 - 1) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (weylTwoEquiv hp),
    Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := F)]
  push_cast
  rw [card_SL_two]
  ring

end WeylTransferFiniteFields.Proofs
