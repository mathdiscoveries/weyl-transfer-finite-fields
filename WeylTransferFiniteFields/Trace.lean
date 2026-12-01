/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.CharP.Basic

@[expose] public section

/-!
# The trace obstruction

If `A * B - B * A = 1` for `n × n` matrices over a field `F`, then taking
traces gives `(n : F) = 0`, so the characteristic of `F` divides `n`. This
gives Theorems 1, 3 and 5.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix

/-- A commutator equal to the identity forces `ringChar F ∣ n`. -/
theorem ringChar_dvd_of_commutator_eq_one {F : Type} [Field F] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) (h : A * B - B * A = 1) :
    ringChar F ∣ n := by
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm A B, sub_self,
    Matrix.trace_one, Fintype.card_fin] at ht
  exact (ringChar.spec F n).1 ht.symm

/-- The solution set of `A * B - B * A = 1` in a family indexed by `X` is
empty when `ringChar F ∤ n`. -/
theorem card_eq_zero_of_commutator {F X : Type} [Field F] {n : ℕ}
    (P : X → Prop) [Fintype {x // P x}]
    (A B : X → Matrix (Fin n) (Fin n) F)
    (hP : ∀ x, P x → A x * B x - B x * A x = 1)
    (hn : ¬ ringChar F ∣ n) :
    Fintype.card {x // P x} = 0 :=
  Fintype.card_eq_zero_iff.2
    ⟨fun x => hn (ringChar_dvd_of_commutator_eq_one _ _ (hP x.1 x.2))⟩

end WeylTransferFiniteFields.Proofs
