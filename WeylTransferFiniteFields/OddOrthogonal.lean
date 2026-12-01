/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Forms
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The order of the odd orthogonal group `O_{2l+1}(q)`

Over a finite field `F` of odd characteristic with `q` elements, the matrices
`g` with `g * gᵀ = 1` of size `2 l + 1` number
`2 q ^ (l ^ 2) ∏_{i=1}^{l} (q ^ (2 i) - 1)` (`card_orth_odd`).

The proof is self-contained:

* **Sums of squares.** `N_n(c)` counts `v : F ^ n` with `v ⬝ᵥ v = c`.
  Splitting off two coordinates gives `N_{n+2}(c) = ∑_a M(a) N_n(c - a)`,
  where `M(a)` counts `x ^ 2 + y ^ 2 = a`. Multiplying by a fixed
  `s + t i` with `s ^ 2 + t ^ 2 = a` shows that `M(a) = M(1)` for `a ≠ 0`.
  `M(0)` is computed fibrewise from the number `r ∈ {0, 2}` of square
  roots of `-1`. With `ε = r - 1` this gives
  `N_{n+2}(c) = (q - ε) q ^ n + q ε N_n(c)`, hence
  `N_{2l+1}(1) = q ^ (2 l) + ε ^ l q ^ l` and
  `N_{2l+2}(1) = q ^ (2 l + 1) - ε ^ (l + 1) q ^ l`.
* **The first-row fibration.** The first row of an orthogonal matrix is a
  unit vector. A reflection `1 - c • w wᵀ` (with `c (w ⬝ᵥ w) = 2`) moves
  the first standard basis vector to any unit vector (up to sign), so all
  fibres have the same size. The fibre over the first basis vector is the
  orthogonal group one size down. Hence `|O_{n+1}| = N_{n+1}(1) |O_n|`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs.OddOrth

open Matrix Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## A fibrewise sum -/

/-- Summing `g ∘ f` is summing `g` weighted by the fibre sizes of `f`. -/
theorem sum_comp_eq_sum_card {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] (f : α → β) (g : β → ℤ) :
    ∑ x, g (f x) = ∑ b, (Fintype.card {x // f x = b} : ℤ) * g b := by
  calc ∑ x, g (f x)
      = ∑ s : (Σ b : β, {x // f x = b}), g (f (Equiv.sigmaFiberEquiv f s)) :=
        (Fintype.sum_equiv (Equiv.sigmaFiberEquiv f)
          (fun s => g (f (Equiv.sigmaFiberEquiv f s))) (fun x => g (f x))
          (fun _ => rfl)).symm
    _ = ∑ b, ∑ x : {x // f x = b}, g (f x.1) := Fintype.sum_sigma _
    _ = ∑ b, (Fintype.card {x // f x = b} : ℤ) * g b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_congr rfl fun (x : {x // f x = b}) _ => congrArg g x.2,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem card_subtype_eq_sum {α : Type} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (Fintype.card {x // P x} : ℤ) = ∑ x, if P x then (1 : ℤ) else 0 := by
  rw [Fintype.card_subtype, Finset.natCast_card_filter]

/-! ## Counting sums of squares -/

/-- `N_n(c)`: the number of `v : F ^ n` with `v ⬝ᵥ v = c`. -/
def sqCount (n : ℕ) (c : F) : ℕ :=
  Fintype.card {v : Fin n → F // v ⬝ᵥ v = c}

theorem dotProduct_self_succ {n : ℕ} (v : Fin (n + 1) → F) :
    v ⬝ᵥ v = v 0 * v 0 + Fin.tail v ⬝ᵥ Fin.tail v := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.tail]

theorem dotProduct_self_cons {n : ℕ} (x : F) (u : Fin n → F) :
    (Fin.cons x u : Fin (n + 1) → F) ⬝ᵥ (Fin.cons x u : Fin (n + 1) → F) =
      x * x + u ⬝ᵥ u := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Split off the first coordinate. -/
def consSigma (n : ℕ) (c : F) :
    {v : Fin (n + 1) → F // v ⬝ᵥ v = c} ≃
      Σ x : F, {u : Fin n → F // u ⬝ᵥ u = c - x * x} where
  toFun v := ⟨v.1 0, Fin.tail v.1, by
    rw [eq_sub_iff_add_eq', ← dotProduct_self_succ]
    exact v.2⟩
  invFun s := ⟨Fin.cons s.1 s.2.1, by
    rw [dotProduct_self_cons, s.2.2]
    ring⟩
  left_inv v := Subtype.ext (Fin.cons_self_tail v.1)
  right_inv := by
    rintro ⟨x, u, hu⟩
    refine Sigma.subtype_ext ?_ ?_
    · exact Fin.cons_zero (α := fun _ : Fin (n + 1) => F) x u
    · exact Fin.tail_cons (α := fun _ : Fin (n + 1) => F) x u

theorem sqCount_succ (n : ℕ) (c : F) :
    sqCount (n + 1) c = ∑ x : F, sqCount n (c - x * x) := by
  unfold sqCount
  rw [Fintype.card_congr (consSigma n c), Fintype.card_sigma]

theorem sqCount_zero (c : F) : sqCount 0 c = if c = 0 then 1 else 0 := by
  have h0 : ∀ v : Fin 0 → F, v ⬝ᵥ v = 0 := fun v => by
    simp only [dotProduct, Fin.sum_univ_zero]
  unfold sqCount
  split_ifs with hc
  · rw [Fintype.card_eq_one_iff]
    exact ⟨⟨0, by rw [h0, hc]⟩, fun v => Subtype.ext (Subsingleton.elim _ _)⟩
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun v => hc (v.2.symm.trans (h0 v.1))⟩

theorem sqCount_zero_one : sqCount 0 (1 : F) = 0 := by
  rw [sqCount_zero, if_neg one_ne_zero]

theorem sqCount_one_one (hp : ringChar F ≠ 2) : sqCount 1 (1 : F) = 2 := by
  rw [sqCount_succ]
  simp only [sqCount_zero]
  rw [← Finset.card_filter]
  have hfil : Finset.univ.filter (fun x : F => 1 - x * x = 0) = {1, -1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [sub_eq_zero, eq_comm, mul_self_eq_one_iff]
  rw [hfil, Finset.card_pair (Ring.neg_one_ne_one_of_char_ne_two hp).symm]

/-- The total: `∑_c N_n(c) = q ^ n`. -/
theorem sum_sqCount (n : ℕ) : ∑ c : F, sqCount n c = Fintype.card F ^ n := by
  calc ∑ c : F, sqCount n c
      = Fintype.card (Σ c : F, {v : Fin n → F // v ⬝ᵥ v = c}) :=
        Fintype.card_sigma.symm
    _ = Fintype.card (Fin n → F) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv fun v : Fin n → F => v ⬝ᵥ v)
    _ = Fintype.card F ^ n := by simp

/-- `M(a)`: the number of `(x, y)` with `x * x + y * y = a`. -/
def twoSqCount (a : F) : ℕ :=
  Fintype.card {p : F × F // p.1 * p.1 + p.2 * p.2 = a}

theorem sqCount_add_two (n : ℕ) (c : F) :
    (sqCount (n + 1 + 1) c : ℤ) =
      ∑ a : F, (twoSqCount a : ℤ) * sqCount n (c - a) := by
  have h : (sqCount (n + 1 + 1) c : ℤ) =
      ∑ x : F, ∑ y : F, (sqCount n (c - (x * x + y * y)) : ℤ) := by
    rw [sqCount_succ]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sqCount_succ]
    push_cast
    exact Finset.sum_congr rfl fun y _ => by rw [sub_sub]
  rw [h]
  calc ∑ x : F, ∑ y : F, (sqCount n (c - (x * x + y * y)) : ℤ)
      = ∑ p : F × F, (sqCount n (c - (p.1 * p.1 + p.2 * p.2)) : ℤ) :=
        (Fintype.sum_prod_type'
          (fun x y => (sqCount n (c - (x * x + y * y)) : ℤ))).symm
    _ = ∑ a : F, (twoSqCount a : ℤ) * sqCount n (c - a) :=
        sum_comp_eq_sum_card (fun p : F × F => p.1 * p.1 + p.2 * p.2)
          (fun a => (sqCount n (c - a) : ℤ))

theorem sum_twoSqCount :
    ∑ a : F, (twoSqCount a : ℤ) = (Fintype.card F : ℤ) ^ 2 := by
  have h := sum_comp_eq_sum_card (fun p : F × F => p.1 * p.1 + p.2 * p.2)
    (fun _ => (1 : ℤ))
  calc ∑ a : F, (twoSqCount a : ℤ)
      = ∑ b : F, (Fintype.card {x : F × F // x.1 * x.1 + x.2 * x.2 = b} : ℤ) *
          1 := by
        simp only [mul_one]
        rfl
    _ = ∑ x : F × F, (1 : ℤ) := h.symm
    _ = (Fintype.card F : ℤ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
          mul_one]
        push_cast
        ring

/-- `M(a) = M(1)` for `a ≠ 0`: multiply by `s + t i` with `s ^ 2 + t ^ 2 = a`. -/
theorem twoSqCount_eq_one (hp : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) :
    twoSqCount a = twoSqCount (1 : F) := by
  obtain ⟨s, t, hst⟩ :=
    Forms.exists_mul_sq_add_mul_sq_eq_one hp (inv_ne_zero ha) (inv_ne_zero ha)
  have hI : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have h : s * s + t * t = a := by
    linear_combination a * hst - (s ^ 2 + t ^ 2) * hI
  unfold twoSqCount
  exact Fintype.card_congr
    { toFun := fun p => ⟨((s * p.1.1 + t * p.1.2) * a⁻¹,
          (s * p.1.2 - t * p.1.1) * a⁻¹), by
        have hp' : p.1.1 * p.1.1 + p.1.2 * p.1.2 = a := p.2
        show (s * p.1.1 + t * p.1.2) * a⁻¹ * ((s * p.1.1 + t * p.1.2) * a⁻¹) +
            (s * p.1.2 - t * p.1.1) * a⁻¹ * ((s * p.1.2 - t * p.1.1) * a⁻¹) = 1
        linear_combination a⁻¹ ^ 2 * (p.1.1 * p.1.1 + p.1.2 * p.1.2) * h +
          a⁻¹ ^ 2 * a * hp' + (a * a⁻¹ + 1) * hI⟩
      invFun := fun p => ⟨(s * p.1.1 - t * p.1.2, s * p.1.2 + t * p.1.1), by
        have hp' : p.1.1 * p.1.1 + p.1.2 * p.1.2 = 1 := p.2
        show (s * p.1.1 - t * p.1.2) * (s * p.1.1 - t * p.1.2) +
            (s * p.1.2 + t * p.1.1) * (s * p.1.2 + t * p.1.1) = a
        linear_combination (p.1.1 * p.1.1 + p.1.2 * p.1.2) * h + a * hp'⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · show s * ((s * p.1.1 + t * p.1.2) * a⁻¹) -
              t * ((s * p.1.2 - t * p.1.1) * a⁻¹) = p.1.1
          linear_combination p.1.1 * a⁻¹ * h + p.1.1 * hI
        · show s * ((s * p.1.2 - t * p.1.1) * a⁻¹) +
              t * ((s * p.1.1 + t * p.1.2) * a⁻¹) = p.1.2
          linear_combination p.1.2 * a⁻¹ * h + p.1.2 * hI
      right_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · show (s * (s * p.1.1 - t * p.1.2) + t * (s * p.1.2 + t * p.1.1)) *
              a⁻¹ = p.1.1
          linear_combination p.1.1 * a⁻¹ * h + p.1.1 * hI
        · show (s * (s * p.1.2 + t * p.1.1) - t * (s * p.1.1 - t * p.1.2)) *
              a⁻¹ = p.1.2
          linear_combination p.1.2 * a⁻¹ * h + p.1.2 * hI }

/-- `r`: the number of square roots of `-1`. -/
def sqrtNegOneCount (F : Type) [Field F] [Fintype F] [DecidableEq F] : ℕ :=
  Fintype.card {t : F // t * t = -1}

theorem sqrtNegOneCount_eq (hp : ringChar F ≠ 2) :
    sqrtNegOneCount F = 0 ∨ sqrtNegOneCount F = 2 := by
  unfold sqrtNegOneCount
  by_cases h : ∃ i : F, i * i = -1
  · obtain ⟨i, hi⟩ := h
    right
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
    rw [Fintype.card_subtype]
    have hfil : Finset.univ.filter (fun t : F => t * t = -1) = {i, -i} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hi, mul_self_eq_mul_self_iff]
    rw [hfil]
    refine Finset.card_pair fun h' => hi0 ?_
    have h2 : (2 : F) * i = 0 := by linear_combination h'
    exact (mul_eq_zero.1 h2).resolve_left (Ring.two_ne_zero hp)
  · left
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun t => h ⟨t.1, t.2⟩⟩

/-- `M(0) = 1 + (q - 1) r`, fibred over the first coordinate. -/
theorem twoSqCount_zero :
    (twoSqCount (0 : F) : ℤ) =
      1 + ((Fintype.card F : ℤ) - 1) * sqrtNegOneCount F := by
  unfold twoSqCount sqrtNegOneCount
  rw [card_subtype_eq_sum, card_subtype_eq_sum]
  simp only [Fintype.sum_prod_type]
  set R : ℤ := ∑ t : F, if t * t = -1 then (1 : ℤ) else 0 with hR
  have hin : ∀ x : F, ∑ y : F, (if x * x + y * y = 0 then (1 : ℤ) else 0) =
      R + if x = 0 then 1 - R else 0 := by
    intro x
    split_ifs with hx0
    · subst hx0
      have h0 : ∑ y : F, (if (0 : F) * 0 + y * y = 0 then (1 : ℤ) else 0) = 1 := by
        simp [mul_self_eq_zero]
      rw [h0]
      ring
    · rw [add_zero, hR]
      calc ∑ y : F, (if x * x + y * y = 0 then (1 : ℤ) else 0)
          = ∑ t : F, (if x * x + (t * x) * (t * x) = 0 then (1 : ℤ) else 0) :=
            (Fintype.sum_equiv (Equiv.mulRight₀ x hx0)
              (fun t => if x * x + (t * x) * (t * x) = 0 then (1 : ℤ) else 0)
              (fun y => if x * x + y * y = 0 then (1 : ℤ) else 0)
              (fun _ => rfl)).symm
        _ = ∑ t : F, if t * t = -1 then (1 : ℤ) else 0 := by
            refine Finset.sum_congr rfl fun t _ => if_congr ?_ rfl rfl
            constructor
            · intro h
              have h2 : (x * x) * (t * t + 1) = 0 := by linear_combination h
              have h3 := (mul_eq_zero.1 h2).resolve_left (mul_ne_zero hx0 hx0)
              linear_combination h3
            · intro h
              linear_combination x * x * h
  rw [Finset.sum_congr rfl fun x _ => hin x, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq' Finset.univ (0 : F), if_pos (Finset.mem_univ _)]
  ring

/-- `ε = r - 1 ∈ {-1, 1}`. -/
def epsilon (F : Type) [Field F] [Fintype F] [DecidableEq F] : ℤ :=
  (sqrtNegOneCount F : ℤ) - 1

theorem epsilon_mul_self (hp : ringChar F ≠ 2) : epsilon F * epsilon F = 1 := by
  unfold epsilon
  rcases sqrtNegOneCount_eq (F := F) hp with h | h <;> rw [h] <;> norm_num

theorem twoSqCount_one (hp : ringChar F ≠ 2) :
    (twoSqCount (1 : F) : ℤ) = (Fintype.card F : ℤ) - epsilon F := by
  have hsplit : ∀ a : F, (twoSqCount a : ℤ) = (twoSqCount (1 : F) : ℤ) +
      if a = 0 then (twoSqCount (0 : F) : ℤ) - twoSqCount (1 : F) else 0 := by
    intro a
    split_ifs with ha
    · subst ha
      ring
    · rw [twoSqCount_eq_one hp ha]
      ring
  have hsum := sum_twoSqCount (F := F)
  rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq' Finset.univ (0 : F), if_pos (Finset.mem_univ _),
    twoSqCount_zero] at hsum
  have h1 : (1 : ℤ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq1 : (Fintype.card F : ℤ) - 1 ≠ 0 := sub_ne_zero.2 h1.ne'
  unfold epsilon
  apply mul_left_cancel₀ hq1
  linear_combination hsum

/-- `M(a) = (q - ε) + [a = 0] q ε`. -/
theorem twoSqCount_formula (hp : ringChar F ≠ 2) (a : F) :
    (twoSqCount a : ℤ) = ((Fintype.card F : ℤ) - epsilon F) +
      if a = 0 then (Fintype.card F : ℤ) * epsilon F else 0 := by
  split_ifs with ha
  · subst ha
    rw [twoSqCount_zero]
    unfold epsilon
    ring
  · rw [twoSqCount_eq_one hp ha, twoSqCount_one hp]
    ring

/-- `N_{n+2}(c) = (q - ε) q ^ n + q ε N_n(c)`. -/
theorem sqCount_add_two_formula (hp : ringChar F ≠ 2) (n : ℕ) (c : F) :
    (sqCount (n + 1 + 1) c : ℤ) =
      ((Fintype.card F : ℤ) - epsilon F) * (Fintype.card F : ℤ) ^ n +
        (Fintype.card F : ℤ) * epsilon F * sqCount n c := by
  have hS : ∑ a : F, (sqCount n (c - a) : ℤ) = (Fintype.card F : ℤ) ^ n := by
    rw [Fintype.sum_equiv (Equiv.subLeft c) (fun a => (sqCount n (c - a) : ℤ))
      (fun b => (sqCount n b : ℤ)) (fun _ => rfl)]
    exact_mod_cast sum_sqCount (F := F) n
  rw [sqCount_add_two]
  calc ∑ a : F, (twoSqCount a : ℤ) * sqCount n (c - a)
      = ∑ a : F, (((Fintype.card F : ℤ) - epsilon F) * sqCount n (c - a) +
          if a = 0 then (Fintype.card F : ℤ) * epsilon F * sqCount n (c - a)
            else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [twoSqCount_formula hp]
        split_ifs <;> ring
    _ = ((Fintype.card F : ℤ) - epsilon F) * (Fintype.card F : ℤ) ^ n +
          (Fintype.card F : ℤ) * epsilon F * sqCount n c := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hS,
          Finset.sum_ite_eq' Finset.univ (0 : F), if_pos (Finset.mem_univ _),
          sub_zero]

theorem sqCount_even (hp : ringChar F ≠ 2) (l : ℕ) :
    (sqCount (2 * l + 1 + 1) (1 : F) : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * l + 1) -
        epsilon F ^ (l + 1) * (Fintype.card F : ℤ) ^ l := by
  induction l with
  | zero =>
    rw [show 2 * 0 + 1 + 1 = 0 + 1 + 1 from rfl, sqCount_add_two_formula hp,
      sqCount_zero_one]
    push_cast
    ring
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 1 + 1 by ring,
      sqCount_add_two_formula hp, ih]
    ring

theorem sqCount_odd (hp : ringChar F ≠ 2) (l : ℕ) :
    (sqCount (2 * l + 1) (1 : F) : ℤ) =
      (Fintype.card F : ℤ) ^ (2 * l) + epsilon F ^ l * (Fintype.card F : ℤ) ^ l := by
  induction l with
  | zero =>
    rw [show 2 * 0 + 1 = 1 from rfl, sqCount_one_one hp]
    push_cast
    ring
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
      sqCount_add_two_formula hp, ih]
    ring

/-! ## Orthogonal matrices: the first-row fibration -/

section Fibration

variable {n : ℕ}

theorem row_dotProduct_self {g : Matrix (Fin n) (Fin n) F} (hg : g * gᵀ = 1)
    (i : Fin n) : g i ⬝ᵥ g i = 1 := by
  have h := congrFun (congrFun hg i) i
  simpa [Matrix.mul_apply, dotProduct] using h

theorem orth_mul {m : ℕ} {g h : Matrix (Fin m) (Fin m) F} (hg : g * gᵀ = 1)
    (hh : h * hᵀ = 1) : (g * h) * (g * h)ᵀ = 1 := by
  rw [transpose_mul, mul_assoc, ← mul_assoc h, hh, one_mul, hg]

theorem one_row : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) 0 = Pi.single 0 1 := by
  funext j
  rw [one_apply, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- Orthogonal matrices with first row `v`. -/
abbrev Fib (v : Fin (n + 1) → F) : Type :=
  {g : Matrix (Fin (n + 1)) (Fin (n + 1)) F // g * gᵀ = 1 ∧ g 0 = v}

/-- An orthogonal matrix is its first row (a unit vector) and a point of the
fibre over it. -/
def rowEquiv (n : ℕ) :
    {g : Matrix (Fin (n + 1)) (Fin (n + 1)) F // g * gᵀ = 1} ≃
      Σ v : {v : Fin (n + 1) → F // v ⬝ᵥ v = 1}, Fib v.1 where
  toFun g := ⟨⟨g.1 0, row_dotProduct_self g.2 0⟩, ⟨g.1, g.2, rfl⟩⟩
  invFun s := ⟨s.2.1, s.2.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨v, hv⟩, g, hg, hgv⟩
    have hvg : v = g 0 := hgv.symm
    subst hvg
    rfl

/-- The reflection-type matrix `1 - c • w wᵀ`. -/
def refl {m : ℕ} (c : F) (w : Fin m → F) : Matrix (Fin m) (Fin m) F :=
  1 - c • vecMulVec w w

theorem refl_transpose {m : ℕ} (c : F) (w : Fin m → F) :
    (refl c w)ᵀ = refl c w := by
  simp only [refl, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem refl_mul_self {m : ℕ} {c : F} {w : Fin m → F} (h : c * (w ⬝ᵥ w) = 2) :
    refl c w * refl c w = 1 := by
  have hV : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  simp only [refl, sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, hV,
    smul_smul]
  rw [show c * c * (w ⬝ᵥ w) = c + c by linear_combination c * h, add_smul]
  abel

theorem refl_orth {m : ℕ} {c : F} {w : Fin m → F} (h : c * (w ⬝ᵥ w) = 2) :
    refl c w * (refl c w)ᵀ = 1 := by
  rw [refl_transpose, refl_mul_self h]

theorem refl_row (c : F) (w : Fin (n + 1) → F) :
    refl c w 0 = Pi.single 0 1 - (c * w 0) • w := by
  have h1 : refl c w 0 =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) 0 - c • (vecMulVec w w) 0 := rfl
  rw [h1, one_row]
  funext j
  simp only [Pi.sub_apply, Pi.smul_apply, vecMulVec_apply, smul_eq_mul]
  ring

/-- Every unit vector is the first row of an orthogonal matrix (odd
characteristic). -/
theorem exists_orth_row (hp : ringChar F ≠ 2) {v : Fin (n + 1) → F}
    (hv : v ⬝ᵥ v = 1) :
    ∃ h : Matrix (Fin (n + 1)) (Fin (n + 1)) F, h * hᵀ = 1 ∧ h 0 = v := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hp
  have ee : (Pi.single 0 1 : Fin (n + 1) → F) ⬝ᵥ Pi.single 0 1 = 1 := by
    rw [single_dotProduct, Pi.single_eq_same, one_mul]
  have ev : (Pi.single 0 1 : Fin (n + 1) → F) ⬝ᵥ v = v 0 := by
    rw [single_dotProduct, one_mul]
  have ve : v ⬝ᵥ (Pi.single 0 1 : Fin (n + 1) → F) = v 0 := by
    rw [dotProduct_single, mul_one]
  have e0 : (Pi.single 0 1 : Fin (n + 1) → F) 0 = 1 := Pi.single_eq_same _ _
  by_cases hv0 : v 0 = 1
  · have hw : (Pi.single 0 1 + v) ⬝ᵥ (Pi.single 0 1 + v) = 2 * 2 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, ee, ev, ve, hv, hv0]
      norm_num
    have hc : (2 : F)⁻¹ * ((Pi.single 0 1 + v) ⬝ᵥ (Pi.single 0 1 + v)) = 2 := by
      rw [hw, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    refine ⟨-refl (2 : F)⁻¹ (Pi.single 0 1 + v), ?_, ?_⟩
    · rw [transpose_neg, neg_mul_neg, refl_orth hc]
    · have hrow : (-refl (2 : F)⁻¹ (Pi.single 0 1 + v)) 0 =
          -(refl (2 : F)⁻¹ (Pi.single 0 1 + v) 0) := rfl
      have hc0 : (2 : F)⁻¹ * ((Pi.single 0 1 : Fin (n + 1) → F) + v) 0 = 1 := by
        rw [Pi.add_apply, e0, hv0, one_add_one_eq_two, inv_mul_cancel₀ h2]
      rw [hrow, refl_row, hc0, one_smul]
      abel
  · have hne : 1 - v 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hv0)
    have hc : (1 - v 0)⁻¹ * ((Pi.single 0 1 - v) ⬝ᵥ (Pi.single 0 1 - v)) = 2 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, ee, ev, ve, hv,
        show (1 : F) - v 0 - (v 0 - 1) = (1 - v 0) * 2 by ring, ← mul_assoc,
        inv_mul_cancel₀ hne, one_mul]
    refine ⟨refl (1 - v 0)⁻¹ (Pi.single 0 1 - v), refl_orth hc, ?_⟩
    have hc0 : (1 - v 0)⁻¹ * ((Pi.single 0 1 : Fin (n + 1) → F) - v) 0 = 1 := by
      rw [Pi.sub_apply, e0, inv_mul_cancel₀ hne]
    rw [refl_row, hc0, one_smul, sub_sub_cancel]

theorem mul_transpose_row {g h : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hh : h * hᵀ = 1) (hg : g 0 = h 0) : (g * hᵀ) 0 = Pi.single 0 1 := by
  rw [← one_row, ← hh]
  funext j
  simp only [mul_apply, hg]

theorem mul_row {g h : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hg : g 0 = Pi.single 0 1) : (g * h) 0 = h 0 := by
  rw [← one_row] at hg
  have h1 : (g * h) 0 = ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) * h) 0 := by
    funext j
    simp only [mul_apply, hg]
  rw [h1, one_mul]

/-- Right multiplication by `hᵀ` moves the fibre over `h 0` to the fibre over
the first basis vector. -/
def fibEquiv {v : Fin (n + 1) → F} {h : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hh : h * hᵀ = 1) (hv : h 0 = v) :
    Fib v ≃ Fib (Pi.single 0 1 : Fin (n + 1) → F) where
  toFun g := ⟨g.1 * hᵀ,
    orth_mul g.2.1 (by rw [transpose_transpose]; exact mul_eq_one_comm.1 hh),
    mul_transpose_row hh (g.2.2.trans hv.symm)⟩
  invFun g := ⟨g.1 * h, orth_mul g.2.1 hh, (mul_row g.2.2).trans hv⟩
  left_inv g := Subtype.ext (by
    show g.1 * hᵀ * h = g.1
    rw [mul_assoc, mul_eq_one_comm.1 hh, mul_one])
  right_inv g := Subtype.ext (by
    show g.1 * h * hᵀ = g.1
    rw [mul_assoc, hh, mul_one])

/-- The block matrix `diag(1, g)`. -/
def ext1 (g : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (Pi.single 0 1)
    (fun i => (Fin.cons 0 (g i) : Fin (n + 1) → F)) : Fin (n + 1) → Fin (n + 1) → F)

theorem ext1_zero (g : Matrix (Fin n) (Fin n) F) :
    ext1 g 0 = (Pi.single 0 1 : Fin (n + 1) → F) := by
  funext j
  simp [ext1]

theorem ext1_zero_zero (g : Matrix (Fin n) (Fin n) F) : ext1 g 0 0 = 1 := by
  rw [ext1_zero, Pi.single_eq_same]

theorem ext1_zero_succ (g : Matrix (Fin n) (Fin n) F) (j : Fin n) :
    ext1 g 0 j.succ = 0 := by
  rw [ext1_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]

theorem ext1_succ_zero (g : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    ext1 g i.succ 0 = 0 := by
  simp [ext1]

theorem ext1_succ_succ (g : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    ext1 g i.succ j.succ = g i j := by
  simp [ext1]

theorem ext1_mul_transpose (g : Matrix (Fin n) (Fin n) F) :
    ext1 g * (ext1 g)ᵀ = ext1 (g * gᵀ) := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;>
    simp [mul_apply, Fin.sum_univ_succ, ext1_zero_zero, ext1_zero_succ,
      ext1_succ_zero, ext1_succ_succ]

theorem ext1_one : ext1 (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rw [ext1_zero_zero, one_apply_eq]
  · rw [ext1_zero_succ, one_apply_ne (Fin.succ_ne_zero j).symm]
  · rw [ext1_succ_zero, one_apply_ne (Fin.succ_ne_zero i)]
  · simp only [ext1_succ_succ, one_apply, Fin.succ_inj]

theorem ext1_injective :
    Function.Injective (ext1 : Matrix (Fin n) (Fin n) F → _) := by
  intro g g' h
  ext i j
  have h1 := congrFun (congrFun h i.succ) j.succ
  rwa [ext1_succ_succ, ext1_succ_succ] at h1

theorem submatrix_ext1 (g : Matrix (Fin n) (Fin n) F) :
    (ext1 g).submatrix Fin.succ Fin.succ = g := by
  ext i j
  rw [submatrix_apply, ext1_succ_succ]

theorem ext1_submatrix {g : Matrix (Fin (n + 1)) (Fin (n + 1)) F}
    (hg : g * gᵀ = 1) (hg0 : g 0 = Pi.single 0 1) :
    ext1 (g.submatrix Fin.succ Fin.succ) = g := by
  have hcol : ∀ i : Fin n, g i.succ 0 = 0 := by
    intro i
    have h1 := congrFun (congrFun hg i.succ) 0
    rw [one_apply_ne (Fin.succ_ne_zero i), mul_apply] at h1
    simpa [transpose_apply, hg0, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ] using h1
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rw [ext1_zero_zero, hg0, Pi.single_eq_same]
  · rw [ext1_zero_succ, hg0, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
  · rw [ext1_succ_zero, hcol]
  · rw [ext1_succ_succ, submatrix_apply]

/-- The fibre over the first basis vector is the orthogonal group one size
down. -/
def fibOneEquiv (n : ℕ) :
    Fib (Pi.single 0 1 : Fin (n + 1) → F) ≃
      {g : Matrix (Fin n) (Fin n) F // g * gᵀ = 1} where
  toFun g := ⟨g.1.submatrix Fin.succ Fin.succ, by
    apply ext1_injective
    rw [← ext1_mul_transpose, ext1_submatrix g.2.1 g.2.2, g.2.1, ext1_one]⟩
  invFun g := ⟨ext1 g.1, by rw [ext1_mul_transpose, g.2, ext1_one],
    ext1_zero g.1⟩
  left_inv g := Subtype.ext (ext1_submatrix g.2.1 g.2.2)
  right_inv g := Subtype.ext (submatrix_ext1 g.1)

end Fibration

/-- `|O_{n+1}| = N_{n+1}(1) |O_n|` in odd characteristic. -/
theorem card_orth_succ (hp : ringChar F ≠ 2) (n : ℕ) :
    Fintype.card {g : Matrix (Fin (n + 1)) (Fin (n + 1)) F // g * gᵀ = 1} =
      sqCount (n + 1) (1 : F) *
        Fintype.card {g : Matrix (Fin n) (Fin n) F // g * gᵀ = 1} := by
  have hfib : ∀ v : {v : Fin (n + 1) → F // v ⬝ᵥ v = 1},
      Fintype.card (Fib v.1) =
        Fintype.card {g : Matrix (Fin n) (Fin n) F // g * gᵀ = 1} := by
    intro v
    obtain ⟨h, hh, hv⟩ := exists_orth_row hp v.2
    rw [Fintype.card_congr (fibEquiv hh hv), Fintype.card_congr (fibOneEquiv n)]
  unfold sqCount
  rw [Fintype.card_congr (rowEquiv n), Fintype.card_sigma,
    Finset.sum_congr rfl fun v _ => hfib v, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

theorem card_orth_zero :
    Fintype.card {g : Matrix (Fin 0) (Fin 0) F // g * gᵀ = 1} = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨1, Subsingleton.elim _ _⟩, fun g => Subtype.ext (Subsingleton.elim _ _)⟩

/-- `|O_{2l+1}(q)| = 2 q ^ (l ^ 2) ∏_{i=1}^{l} (q ^ (2 i) - 1)` in odd
characteristic. -/
theorem card_orth_odd (hp : ringChar F ≠ 2) (l : ℕ) :
    (Fintype.card {g : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) F //
        g * gᵀ = 1} : ℤ) =
      2 * (Fintype.card F : ℤ) ^ (l ^ 2) *
        ∏ i ∈ Finset.Icc 1 l, ((Fintype.card F : ℤ) ^ (2 * i) - 1) := by
  induction l with
  | zero =>
    have h := card_orth_succ (F := F) hp 0
    rw [card_orth_zero, Nat.zero_add, sqCount_one_one hp] at h
    show (Fintype.card {g : Matrix (Fin 1) (Fin 1) F // g * gᵀ = 1} : ℤ) =
      2 * (Fintype.card F : ℤ) ^ (0 ^ 2) *
        ∏ i ∈ Finset.Icc 1 0, ((Fintype.card F : ℤ) ^ (2 * i) - 1)
    rw [h, Finset.Icc_eq_empty (by norm_num : ¬ (1 : ℕ) ≤ 0), Finset.prod_empty]
    norm_num
  | succ k ih =>
    have e1 : (sqCount (2 * k + 1 + 1 + 1) (1 : F) : ℤ) =
        (Fintype.card F : ℤ) ^ (2 * (k + 1)) +
          epsilon F ^ (k + 1) * (Fintype.card F : ℤ) ^ (k + 1) := by
      have h := sqCount_odd hp (k + 1)
      rwa [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring] at h
    have e2 := sqCount_even (F := F) hp k
    have hE : epsilon F ^ (k + 1) * epsilon F ^ (k + 1) = 1 := by
      rw [← mul_pow, epsilon_mul_self hp, one_pow]
    rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by ring, card_orth_succ hp,
      card_orth_succ hp]
    push_cast
    rw [ih, e1, e2, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1),
      show (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) by ring,
      pow_add (Fintype.card F : ℤ) (k ^ 2) (2 * k + 1)]
    linear_combination (-2 * (Fintype.card F : ℤ) ^ (k ^ 2) *
      (∏ i ∈ Finset.Icc 1 k, ((Fintype.card F : ℤ) ^ (2 * i) - 1)) *
        (Fintype.card F : ℤ) ^ (2 * k + 1)) * hE

end WeylTransferFiniteFields.Proofs.OddOrth
