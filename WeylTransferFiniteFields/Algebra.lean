/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Algebra of Weyl pairs in characteristic `p`

* `iterate_factorial`: pigeonhole for an iterated self-map of a finite set;
  for the `p`-power map it gives `x ^ p ^ (2 M) = x ^ p ^ M` with `M = N !`.
* Polynomial identities over the prime field inside a field `F` of
  characteristic `p`: `∏ (X - j) = X ^ p - X`, `∏ (X + j) = X ^ p - X`,
  `∏_{j = 1}^{p - 1} (X - j) = X ^ (p - 1) - 1` and the Lagrange identity
  `∑ (1 - (X - i) ^ (p - 1)) = 1`.
* For commuting square matrices `c,d` over a field of prime characteristic `p`, take
  `M ≥ 1` such that `x ^ p ^ (2*M) = x ^ p ^ M` throughout their matrix ring.
  Then `aP p M c` is a `p`-th root of `c ^ p ^ M` and `uP p M c` is nilpotent.
  With `t = tP p M c d` we have `t ^ p - t = uP p M c * uP p M d` and
  `(t ^ (p - 1) - 1) * GP p M c d = uP p M d`.
* For matrices over a field of prime characteristic `p` with `X Y - Y X = 1`,
  suppose `t` commutes with both `X` and `Y` and satisfies `t ^ p - t = X ^ p Y ^ p`. Then
  `X ^ k Y ^ k = ∏_{j < k} (X Y + j)`, `(X Y) ^ p - X Y = X ^ p Y ^ p` and
  `L = X Y - t` satisfies `L ^ p = L`, `L X = X (L - 1)`, `L Y = Y (L + 1)`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Polynomial Finset

/-! ## Pigeonhole -/

theorem iterate_periodic {α : Type*} (f : α → α) (x : α) {a d : ℕ}
    (h : f^[a + d] x = f^[a] x) (n s : ℕ) :
    f^[a + n + d * s] x = f^[a + n] x := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e : a + n + d * (s + 1) = n + d * s + (a + d) := by ring
    rw [e, Function.iterate_add_apply, h, ← Function.iterate_add_apply]
    rw [← ih]
    congr 1
    ring

/-- For a self-map of a finite set with at most `N` points,
`f^[N! + N!] x = f^[N!] x`. -/
theorem iterate_factorial {α : Type*} [Fintype α] (f : α → α) {N : ℕ}
    (hN : Fintype.card α ≤ N) (x : α) :
    f^[N.factorial + N.factorial] x = f^[N.factorial] x := by
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card α + 1) => f^[k] x) (by simp)
  have key : ∀ a b : ℕ, a < b → b ≤ N → f^[a] x = f^[b] x →
      f^[N.factorial + N.factorial] x = f^[N.factorial] x := by
    intro a b hab hb he
    set d := b - a with hd
    have hd0 : 0 < d := by omega
    have hdvd : d ∣ N.factorial := Nat.dvd_factorial hd0 (by omega)
    obtain ⟨s, hs⟩ := hdvd
    have haN : a ≤ N.factorial := (show a ≤ N by omega).trans (Nat.self_le_factorial N)
    have hper : f^[a + d] x = f^[a] x := by
      rw [show a + d = b by omega]; exact he.symm
    have := iterate_periodic f x hper (N.factorial - a) s
    rw [show a + (N.factorial - a) = N.factorial by omega, ← hs] at this
    exact this
  have hiN : (i : ℕ) ≤ N := by have := i.2; omega
  have hjN : (j : ℕ) ≤ N := by have := j.2; omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact key i j hlt hjN heq
  · exact key j i hlt hiN heq.symm

/-- The `p`-power version: in a finite monoid with at most `N` elements,
`x ^ p ^ (2 M) = x ^ p ^ M` for `M = N !`. -/
theorem pow_pow_two_factorial {R : Type*} [Monoid R] [Fintype R] (p : ℕ)
    {N : ℕ} (hN : Fintype.card R ≤ N) (x : R) :
    x ^ p ^ (2 * N.factorial) = x ^ p ^ N.factorial := by
  have h := iterate_factorial (fun y : R => y ^ p) hN x
  rw [pow_iterate, pow_iterate] at h
  rw [two_mul]
  exact h

/-! ## Polynomial identities over the prime field -/

section Poly

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p]

theorem natCast_pow_char (j : ℕ) : (j : F) ^ p = j := by
  rw [← frobenius_def, map_natCast]

theorem intCast_pow_char (j : ℤ) : (j : F) ^ p = j := by
  rw [← frobenius_def, map_intCast]

omit hp in
theorem natCast_inj_of_lt {i j : ℕ} (hi : i < p) (hj : j < p)
    (h : (i : F) = j) : i = j := by
  rw [CharP.natCast_eq_natCast F p] at h
  exact Nat.ModEq.eq_of_lt_of_lt h hi hj

theorem natCast_ne_zero_of_lt {i : ℕ} (hi0 : 0 < i) (hi : i < p) : (i : F) ≠ 0 := by
  intro h
  have := natCast_inj_of_lt (F := F) p hi hp.out.pos (by simpa using h)
  omega

omit [CharP F p] in
/-- Fermat's little theorem on the prime field inside `F`. -/
theorem pow_sub_one_eq_one_of_pow {x : F} (hx : x ≠ 0) (hxp : x ^ p = x) :
    x ^ (p - 1) = 1 := by
  have h : x ^ (p - 1) * x = 1 * x := by
    rw [pow_sub_one_mul hp.out.ne_zero, hxp, one_mul]
  exact mul_right_cancel₀ hx h

theorem intCast_pow_sub_one {j : ℤ} (hj : (j : F) ≠ 0) : (j : F) ^ (p - 1) = 1 :=
  pow_sub_one_eq_one_of_pow p hj (intCast_pow_char p j)

/-- `(j - i) ^ (p - 1) = 1` for distinct `i, j < p`. -/
theorem sub_pow_sub_one {i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) :
    ((j : F) - i) ^ (p - 1) = 1 := by
  have e : ((j : F) - i) = (((j : ℤ) - i : ℤ) : F) := by push_cast; ring
  rw [e]
  apply intCast_pow_sub_one p
  rw [← e]
  intro h
  exact hij (natCast_inj_of_lt p hi hj (by linear_combination -h))

/-- Two polynomials of degree `p` with leading coefficient `1` that agree on
`0, …, p - 1` are equal. -/
theorem eq_of_monic_of_eval {f g : F[X]} (hf : f.Monic) (hg : g.Monic)
    (hfd : f.natDegree = p) (hgd : g.natDegree = p)
    (h : ∀ j < p, f.eval (j : F) = g.eval (j : F)) : f = g := by
  rw [← sub_eq_zero]
  by_contra hne
  have hdeg : (f - g).natDegree < p := by
    have hlt : (f - g).degree < f.degree := by
      apply degree_sub_lt_left
      · rw [degree_eq_natDegree hf.ne_zero, degree_eq_natDegree hg.ne_zero, hfd, hgd]
      · exact hf.ne_zero
      · rw [hf.leadingCoeff, hg.leadingCoeff]
    rw [degree_eq_natDegree hne, degree_eq_natDegree hf.ne_zero, hfd] at hlt
    exact_mod_cast hlt
  apply hne
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f - g)
    (f := fun j : Fin p => ((j : ℕ) : F))
  · intro i j hij
    exact Fin.ext (natCast_inj_of_lt p i.2 j.2 hij)
  · intro j
    rw [eval_sub, h j j.2, sub_self]
  · simpa using hdeg

omit [CharP F p] in
theorem monic_X_pow_sub_X : (X ^ p - X : F[X]).Monic := by
  have h1 : 1 < p := hp.out.one_lt
  apply monic_X_pow_sub
  rw [degree_X]
  exact_mod_cast h1

omit [CharP F p] in
theorem natDegree_X_pow_sub_X : (X ^ p - X : F[X]).natDegree = p :=
  FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt

theorem eval_X_pow_sub_X (j : ℕ) : (X ^ p - X : F[X]).eval (j : F) = 0 := by
  simp [natCast_pow_char p j]

/-- `∏_{j < p} (X - j) = X ^ p - X`. -/
theorem prod_X_sub_natCast :
    ∏ j ∈ range p, (X - C (j : F)) = X ^ p - X := by
  apply eq_of_monic_of_eval p
  · exact monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  · exact monic_X_pow_sub_X p
  · rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]
  · exact natDegree_X_pow_sub_X p
  · intro j hj
    rw [eval_X_pow_sub_X, eval_prod]
    apply prod_eq_zero (mem_range.2 hj)
    simp

/-- `∏_{j < p} (X + j) = X ^ p - X`. -/
theorem prod_X_add_natCast :
    ∏ j ∈ range p, (X + C (j : F)) = X ^ p - X := by
  apply eq_of_monic_of_eval p
  · exact monic_prod_of_monic _ _ (fun j _ => monic_X_add_C _)
  · exact monic_X_pow_sub_X p
  · rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]
  · exact natDegree_X_pow_sub_X p
  · intro j hj
    rw [eval_X_pow_sub_X, eval_prod]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact prod_eq_zero (mem_range.2 hp.out.pos) (by simp)
    · apply prod_eq_zero (i := p - j) (mem_range.2 (by omega))
      have : ((p - j : ℕ) : F) = -(j : F) := by
        rw [Nat.cast_sub hj.le, CharP.cast_eq_zero, zero_sub]
      simp [this]

/-- `∏_{j < p - 1} (X - (j + 1)) = X ^ (p - 1) - 1`. -/
theorem prod_X_sub_succ :
    ∏ j ∈ range (p - 1), (X - C ((j + 1 : ℕ) : F)) = X ^ (p - 1) - 1 := by
  have h := prod_X_sub_natCast (F := F) p
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  rw [hp1, prod_range_succ'] at h
  simp only [Nat.cast_zero, map_zero, sub_zero] at h
  have h2 : (X ^ (p - 1 + 1) - X : F[X]) = (X ^ (p - 1) - 1) * X := by ring
  rw [h2] at h
  exact mul_right_cancel₀ X_ne_zero h

/-- `∏_{j < p - 1} (X + (j + 1)) = X ^ (p - 1) - 1`. -/
theorem prod_X_add_succ :
    ∏ j ∈ range (p - 1), (X + C ((j + 1 : ℕ) : F)) = X ^ (p - 1) - 1 := by
  have h := prod_X_add_natCast (F := F) p
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  rw [hp1, prod_range_succ'] at h
  simp only [Nat.cast_zero, map_zero, add_zero] at h
  have h2 : (X ^ (p - 1 + 1) - X : F[X]) = (X ^ (p - 1) - 1) * X := by ring
  rw [h2] at h
  exact mul_right_cancel₀ X_ne_zero h

/-- The Lagrange identity `∑_{i < p} (1 - (X - i) ^ (p - 1)) = 1`. -/
theorem sum_lagrange :
    ∑ i ∈ range p, (1 - (X - C (i : F)) ^ (p - 1)) = 1 := by
  rw [← sub_eq_zero]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun j : Fin p => ((j : ℕ) : F))
  · intro i j hij
    exact Fin.ext (natCast_inj_of_lt p i.2 j.2 hij)
  · intro j
    rw [eval_sub, eval_finsetSum, eval_one, sub_eq_zero]
    rw [sum_eq_single (j : ℕ)]
    · simp [zero_pow (show p - 1 ≠ 0 by have := hp.out.one_lt; omega)]
    · intro i hi hij
      rw [mem_range] at hi
      simp only [eval_sub, eval_one, eval_pow, eval_X, eval_C]
      rw [sub_pow_sub_one p hi j.2 hij, sub_self]
    · intro h
      exact absurd (mem_range.2 j.2) h
  · simp only [Fintype.card_fin]
    have h1 : 1 < p := hp.out.one_lt
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    rw [natDegree_one, Nat.max_zero]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := p - 1) ?_) (by omega)
    intro i _
    refine (natDegree_sub_le _ _).trans ?_
    rw [natDegree_one, Nat.zero_max]
    refine natDegree_pow_le_of_le _ ?_ |>.trans (by rw [mul_one])
    exact natDegree_X_sub_C_le _

end Poly

/-! ## Central data -/

section Central

variable {R : Type*} [Ring R] (p M : ℕ)

/-- `c ^ p ^ (2 * M - 1)`. If `M ≥ 1` and `x ^ p ^ (2*M) = x ^ p ^ M` for all `x`
(the hypothesis `hM`), this is a `p`-th root of `c ^ p ^ M`. -/
def aP (c : R) : R := c ^ p ^ (2 * M - 1)

/-- `c - c ^ p ^ M`. In prime characteristic `p` this is nilpotent if
`x ^ p ^ (2*M) = x ^ p ^ M` for all `x`. -/
def uP (c : R) : R := c - c ^ p ^ M

/-- The sum `t = -∑_{j < M} z ^ p ^ j` with `z = uP p M c * uP p M d` solves
`t ^ p - t = z` for commuting `c,d` in prime characteristic `p` when
`x ^ p ^ (2*M) = x ^ p ^ M` for all `x`. -/
def tP (c d : R) : R := -∑ j ∈ range M, (uP p M c * uP p M d) ^ p ^ j

/-- The negative of the geometric sum in `(tP p M c d) ^ (p - 1)` with
`p ^ M` terms, multiplied on the right by `uP p M d`. -/
def GP (c d : R) : R :=
  -(∑ r ∈ range (p ^ M), (tP p M c d ^ (p - 1)) ^ r) * uP p M d

/-- `X = P - aP (P ^ p)`. -/
def XP (P : R) : R := P - aP p M (P ^ p)

/-- `L = X Y - t`. -/
def LP (P Q : R) : R := XP p M P * XP p M Q - tP p M (P ^ p) (Q ^ p)

variable {p M}

theorem comm_aP {c x : R} (h : Commute c x) : Commute (aP p M c) x :=
  h.pow_left _

theorem comm_uP {c x : R} (h : Commute c x) : Commute (uP p M c) x :=
  (h.sub_left (h.pow_left _))

theorem comm_tP {c d x : R} (hc : Commute c x) (hd : Commute d x) :
    Commute (tP p M c d) x :=
  Commute.neg_left (Commute.sum_left _ _ _
    (fun _ _ => ((comm_uP hc).mul_left (comm_uP hd)).pow_left _))

theorem comm_GP {c d x : R} (hc : Commute c x) (hd : Commute d x) :
    Commute (GP p M c d) x :=
  ((Commute.sum_left _ _ _ (fun _ _ =>
    ((comm_tP hc hd).pow_left _).pow_left _)).neg_left).mul_left (comm_uP hd)

variable [hp : Fact p.Prime] [CharP R p]

theorem pow_char_sum {ι : Type*} (s : Finset ι) (f : ι → R)
    (hc : ∀ i j, Commute (f i) (f j)) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.out.ne_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha,
      add_pow_char_of_commute p (Commute.sum_right _ _ _ (fun j _ => hc a j)), ih]

variable (hM : ∀ x : R, x ^ p ^ (2 * M) = x ^ p ^ M)
include hM

theorem uP_pow (c : R) : uP p M c ^ p ^ M = 0 := by
  unfold uP
  rw [sub_pow_char_pow_of_commute p M (Commute.pow_right (Commute.refl c) _),
    ← pow_mul, ← pow_add, ← two_mul, hM, sub_self]

omit hp [CharP R p] in
theorem aP_pow (hM1 : 1 ≤ M) (c : R) : aP p M c ^ p = c ^ p ^ M := by
  unfold aP
  rw [← pow_mul, ← pow_succ, show 2 * M - 1 + 1 = 2 * M by omega, hM]

theorem zP_pow {c d : R} (hcd : Commute c d) :
    (uP p M c * uP p M d) ^ p ^ M = 0 := by
  rw [(comm_uP (comm_uP hcd).symm).symm.mul_pow, uP_pow hM, zero_mul]

theorem tP_sub {c d : R} (hcd : Commute c d) :
    tP p M c d ^ p - tP p M c d = uP p M c * uP p M d := by
  set z := uP p M c * uP p M d
  have hz := zP_pow hM hcd
  have hcomm : ∀ i j : ℕ, Commute (z ^ p ^ i) (z ^ p ^ j) :=
    fun i j => (Commute.refl z).pow_pow _ _
  unfold tP
  rw [neg_pow, neg_one_pow_char R p, pow_char_sum _ _ hcomm]
  simp_rw [← pow_mul, ← pow_succ]
  have h1 := sum_range_succ' (fun j => z ^ p ^ j) M
  have h2 := sum_range_succ (fun j => z ^ p ^ j) M
  simp only [pow_zero, pow_one] at h1
  rw [h2] at h1
  have e : ∑ j ∈ range M, z ^ p ^ (j + 1) = ∑ j ∈ range M, z ^ p ^ j - z + z ^ p ^ M := by
    calc ∑ j ∈ range M, z ^ p ^ (j + 1)
        = (∑ j ∈ range M, z ^ p ^ (j + 1) + z) - z := by abel
      _ = (∑ j ∈ range M, z ^ p ^ j + z ^ p ^ M) - z := by rw [h1]
      _ = _ := by abel
  rw [e, hz]
  noncomm_ring

theorem tP_pow {c d : R} (hcd : Commute c d) : tP p M c d ^ p ^ M = 0 := by
  set z := uP p M c * uP p M d
  have hz := zP_pow hM hcd
  have e : tP p M c d = z * -∑ j ∈ range M, z ^ (p ^ j - 1) := by
    unfold tP
    rw [mul_neg, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)]
  rw [e, Commute.mul_pow]
  · rw [hz, zero_mul]
  · exact (Commute.sum_right _ _ _ (fun j _ => (Commute.refl z).pow_right _)).neg_right

theorem geom_tP {c d : R} (hcd : Commute c d) :
    (∑ r ∈ range (p ^ M), (tP p M c d ^ (p - 1)) ^ r) *
      (tP p M c d ^ (p - 1) - 1) = -1 := by
  rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, tP_pow hM hcd,
    zero_pow (by have := hp.out.one_lt; omega), zero_sub]

theorem uP_mul_GP {c d : R} (hcd : Commute c d) :
    uP p M c * GP p M c d = tP p M c d := by
  set t := tP p M c d
  set S := ∑ r ∈ range (p ^ M), (t ^ (p - 1)) ^ r
  have hu : Commute (uP p M c) S :=
    Commute.sum_right _ _ _ (fun r _ =>
      (((comm_tP (comm_uP (Commute.refl c)).symm (comm_uP hcd).symm).symm.pow_right _).pow_right _))
  have hS : Commute S t :=
    Commute.sum_left _ _ _ (fun r _ => ((Commute.refl t).pow_left _).pow_left _)
  have hz := tP_sub hM hcd
  have hg := geom_tP hM hcd
  unfold GP
  change uP p M c * (-S * uP p M d) = t
  have e1 : uP p M c * (-S * uP p M d) = -(S * (uP p M c * uP p M d)) := by
    rw [neg_mul, mul_neg, ← mul_assoc, hu.eq, mul_assoc]
  rw [e1, ← hz]
  have e2 : t ^ p - t = (t ^ (p - 1) - 1) * t := by
    rw [sub_mul, one_mul, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
  rw [e2, ← mul_assoc, hg]
  noncomm_ring

theorem GP_mul {c d : R} (hcd : Commute c d) :
    (tP p M c d ^ (p - 1) - 1) * GP p M c d = uP p M d := by
  set t := tP p M c d
  set S := ∑ r ∈ range (p ^ M), (t ^ (p - 1)) ^ r
  have hS : Commute S (t ^ (p - 1) - 1) :=
    (Commute.sum_left _ _ _ (fun r _ =>
      ((Commute.refl t).pow_left _).pow_left _ |>.pow_right _)).sub_right
      (Commute.one_right _)
  have hg := geom_tP hM hcd
  unfold GP
  change (t ^ (p - 1) - 1) * (-S * uP p M d) = uP p M d
  rw [neg_mul, mul_neg, ← mul_assoc, ← hS.eq, hg]
  noncomm_ring

end Central

/-! ## Weyl pairs -/

section Weyl

variable {R : Type*} [Ring R] {p : ℕ} [hp : Fact p.Prime] [CharP R p]

theorem pow_succ_mul_sub (P Q : R) (h : P * Q - Q * P = 1) (k : ℕ) :
    P ^ (k + 1) * Q - Q * P ^ (k + 1) = ((k + 1 : ℕ) : R) * P ^ k := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have e : P ^ (k + 1 + 1) * Q - Q * P ^ (k + 1 + 1) =
        P * (P ^ (k + 1) * Q - Q * P ^ (k + 1)) + (P * Q - Q * P) * P ^ (k + 1) := by
      rw [show P ^ (k + 1 + 1) = P * P ^ (k + 1) from pow_succ' P (k + 1)]
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    rw [e, ih, h, ← mul_assoc, ← (Nat.cast_commute _ P).eq, mul_assoc, ← pow_succ']
    push_cast
    noncomm_ring

theorem commute_pow_char_left (P Q : R) (h : P * Q - Q * P = 1) :
    Commute (P ^ p) Q := by
  have := pow_succ_mul_sub P Q h (p - 1)
  rw [Nat.sub_add_cancel hp.out.one_lt.le, CharP.cast_eq_zero, zero_mul,
    sub_eq_zero] at this
  exact this

theorem commute_pow_char_right (P Q : R) (h : P * Q - Q * P = 1) :
    Commute P (Q ^ p) := by
  have h' : Q * (-P) - (-P) * Q = 1 := by rw [← h]; noncomm_ring
  have := (commute_pow_char_left Q (-P) h').neg_right
  rw [neg_neg] at this
  exact this.symm

end Weyl

end WeylTransferFiniteFields.Proofs
