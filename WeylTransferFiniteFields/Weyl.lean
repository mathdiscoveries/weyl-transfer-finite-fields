/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Algebra

@[expose] public section

/-!
# Identities of a Weyl pair

Let `X Y - Y X = 1` in an algebra `R` over a field `F` of characteristic `p`,
let `E = X Y`, and let `t` commute with `X` and `Y` and satisfy
`t ^ p - t = X ^ p * Y ^ p`. Then
* `X * f(E) = f(E + 1) * X` for every polynomial `f`;
* `X ^ k * Y ^ k = ∏_{j < k} (E + j)`, so `E ^ p - E = X ^ p * Y ^ p`;
* `L = E - t` satisfies `L ^ p = L`, `L * X = X * (L - 1)` and
  `L * Y = Y * (L + 1)`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Polynomial Finset

section Aeval

variable {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]

/-- `aeval x f` commutes with everything that commutes with `x`. -/
theorem comm_aeval {x a : R} (h : Commute x a) (f : F[X]) :
    Commute (aeval x f) a := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact hf.add_left hg
  | monomial n c =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left c a).mul_left (h.pow_left n)

/-- If `X * E = (E + 1) * X` then `X * f(E) = f(E + 1) * X`. -/
theorem shift_aeval {X E : R} (h : X * E = (E + 1) * X) (f : F[X]) :
    X * aeval E f = aeval (E + 1) f * X := by
  have hpow : ∀ n : ℕ, X * E ^ n = (E + 1) ^ n * X := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, mul_add, add_mul, hf, hg]
  | monomial n c =>
    rw [aeval_monomial, aeval_monomial, ← mul_assoc, ← (Algebra.commutes c X),
      mul_assoc, hpow, mul_assoc]

end Aeval

section Pair

variable {R : Type*} [Ring R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

/-- `∏_{j < k} (X + j)`. -/
noncomputable def risingPoly (F : Type*) [Field F] (k : ℕ) : F[X] :=
  ∏ j ∈ range k, (X + C (j : F))

variable {x y : R} (hxy : x * y - y * x = 1)
include hxy

theorem yx_eq : y * x = x * y - 1 := by rw [← hxy]; abel

theorem x_mul_E : x * (x * y) = (x * y + 1) * x := by
  rw [add_mul, one_mul, mul_assoc, yx_eq hxy]
  noncomm_ring

theorem pow_mul_pow_eq_aeval (F : Type*) [Field F] [Algebra F R] (k : ℕ) :
    x ^ k * y ^ k = aeval (x * y) (risingPoly F k) := by
  induction k with
  | zero => simp [risingPoly]
  | succ k ih =>
    have e1 : x ^ (k + 1) * y ^ (k + 1) = x * (x ^ k * y ^ k) * y := by
      rw [pow_succ', pow_succ]; noncomm_ring
    have e2 : risingPoly F (k + 1) = (risingPoly F k).comp (X + 1) * X := by
      unfold risingPoly
      rw [prod_range_succ', Polynomial.prod_comp]
      simp only [Nat.cast_zero, map_zero, add_zero, add_comp, X_comp, C_comp,
        Nat.cast_succ, map_add, map_one]
      congr 1
      apply prod_congr rfl
      intro j _
      ring
    rw [e1, ih, shift_aeval (x_mul_E hxy), e2, map_mul, aeval_comp, mul_assoc]
    simp

omit [CharP R p] in
theorem E_pow_sub_E (F : Type*) [Field F] [Algebra F R] [CharP F p] :
    (x * y) ^ p - x * y = x ^ p * y ^ p := by
  rw [pow_mul_pow_eq_aeval hxy F, risingPoly, prod_X_add_natCast p]
  simp

variable {t : R} (htx : Commute t x) (hty : Commute t y)

include htx in
theorem L_mul_x : (x * y - t) * x = x * ((x * y - t) - 1) := by
  rw [sub_mul, htx.eq, mul_assoc, yx_eq hxy]
  noncomm_ring

include hty in
theorem L_mul_y : (x * y - t) * y = y * ((x * y - t) + 1) := by
  rw [sub_mul, hty.eq]
  have := yx_eq hxy
  calc x * y * y - y * t = (y * x + 1) * y - y * t := by rw [this]; noncomm_ring
    _ = y * (x * y - t + 1) := by noncomm_ring

include htx hty in
theorem L_pow (F : Type*) [Field F] [Algebra F R] [CharP F p]
    (ht : t ^ p - t = x ^ p * y ^ p) : (x * y - t) ^ p = x * y - t := by
  have hEt : Commute (x * y) t := (htx.mul_right hty).symm
  rw [sub_pow_char_of_commute p hEt]
  have h1 := E_pow_sub_E hxy F
  have h2 : (x * y) ^ p = x ^ p * y ^ p + x * y := by rw [← h1]; abel
  have h3 : t ^ p = x ^ p * y ^ p + t := by rw [← ht]; abel
  rw [h2, h3]
  abel

end Pair

end WeylTransferFiniteFields.Proofs
