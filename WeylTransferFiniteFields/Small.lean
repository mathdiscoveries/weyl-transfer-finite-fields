/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Hermitian
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-!
# The `1 × 1` counts

Direct proofs of the six `n = 1` base counts. A `1 × 1` matrix is a scalar,
so `1 × 1` matrices commute and the commuting, normal and Hermitian-normal
sets are everything. The orthogonal condition is `x ^ 2 = 1`, with the two
solutions `± 1` when `ringChar F ≠ 2`; the unitary condition is
`x * x ^ q = 1`, a norm fibre of size `q + 1` (`normFibre_eq`).

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix Finset

/-- A `1 × 1` matrix is its single entry. -/
def oneEquiv (F : Type) [Field F] :
    Matrix (Fin 1) (Fin 1) F ≃ F where
  toFun A := A 0 0
  invFun a := Matrix.of fun _ _ => a
  left_inv A := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  right_inv _ := rfl

theorem card_mat_one (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Matrix (Fin 1) (Fin 1) F) = Fintype.card F :=
  Fintype.card_congr (oneEquiv F)

/-- `1 × 1` matrices commute. -/
theorem mul_comm_one {F : Type} [Field F] (A B : Matrix (Fin 1) (Fin 1) F) :
    A * B = B * A := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem card_comm_one (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {CD : Matrix (Fin 1) (Fin 1) F × Matrix (Fin 1) (Fin 1) F //
      CD.1 * CD.2 = CD.2 * CD.1} = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun CD => mul_comm_one _ _),
    Fintype.card_prod, card_mat_one, sq]

theorem card_GL_one (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (GL (Fin 1) F) = Fintype.card F - 1 := by
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field]
  simp

theorem card_normal_one (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card {X : Matrix (Fin 1) (Fin 1) F // X * Xᵀ = Xᵀ * X} =
      Fintype.card F := by
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun X => mul_comm_one _ _),
    card_mat_one]

/-- The `1 × 1` equation `g * h = 1` read on entries. -/
theorem mul_eq_one_iff_one {F : Type} [Field F]
    (g h : Matrix (Fin 1) (Fin 1) F) : g * h = 1 ↔ g 0 0 * h 0 0 = 1 := by
  constructor
  · intro H
    have := congrFun (congrFun H 0) 0
    simpa [Matrix.mul_apply] using this
  · intro H
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.mul_apply] using H

/-- Transfer a `1 × 1` subtype count to a filter on entries. -/
theorem card_subtype_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (P : Matrix (Fin 1) (Fin 1) F → Prop) [DecidablePred P] (Q : F → Prop)
    [DecidablePred Q] (hPQ : ∀ g, P g ↔ Q (g 0 0)) :
    Fintype.card {g // P g} = (univ.filter Q).card := by
  rw [Fintype.card_congr ((oneEquiv F).subtypeEquiv fun g => hPQ g),
    Fintype.card_subtype]

theorem card_orth_one (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hp : ringChar F ≠ 2) :
    Fintype.card {g : Matrix (Fin 1) (Fin 1) F // g * gᵀ = 1} = 2 := by
  rw [card_subtype_one _ (fun x : F => x * x = 1)
    (fun g => by rw [mul_eq_one_iff_one]; rfl)]
  have hfil : univ.filter (fun x : F => x * x = 1) = {1, -1} := by
    ext x
    simp [mul_self_eq_one_iff]
  rw [hfil, card_pair (Ring.neg_one_ne_one_of_char_ne_two hp).symm]

theorem card_herm_normal_one (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (q : ℕ) (hq : Fintype.card K = q ^ 2) :
    Fintype.card {X : Matrix (Fin 1) (Fin 1) K //
      X * (X.map (fun x => x ^ q))ᵀ = (X.map (fun x => x ^ q))ᵀ * X} =
      q ^ 2 := by
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun X => mul_comm_one _ _),
    card_mat_one, hq]

theorem card_unitary_one (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (q : ℕ) (hq : Fintype.card K = q ^ 2) :
    Fintype.card {g : Matrix (Fin 1) (Fin 1) K //
      g * (g.map (fun x => x ^ q))ᵀ = 1} = q + 1 := by
  rw [card_subtype_one _ (fun x : K => x * x ^ q = 1)
    (fun g => by rw [mul_eq_one_iff_one]; rfl)]
  have h1 : (1 : K) ∈ fixedUnits q := by
    simp [fixedUnits]
  exact normFibre_eq hq h1

end WeylTransferFiniteFields.Proofs
