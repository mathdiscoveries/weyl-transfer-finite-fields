/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Model
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Structure of an arbitrary Weyl pair

Let `X Y - Y X = 1` on `α → F` with `t` central-like, nilpotent,
`t ^ p - t = X ^ p Y ^ p`, and `G` with `X ^ p G = t`,
`(t ^ (p - 1) - 1) G = Y ^ p`. Put `L = X Y - t` and `V₀ = ker L`.
* `X ^ k` maps `V₀` into the `-k` eigenspace of `L`, and
  `Y ^ k X ^ k = ∏_{j < k} (t - (j + 1))` on `V₀`;
* `Y = X ^ (p - 1) G` on `V₀`;
* for a frame `φ` of `V₀` the map `Φ (ins k w) = X ^ k φ w` is bijective
  (Lagrange idempotents of `L`, which satisfies `L ^ p = L`).

For a Weyl pair `(P, Q)` this gives `Φ` with `P Φ = Φ Pt C D` and
`Q Φ = Φ Qt C D` for the commuting pair `(C, D)` that `(P ^ p, Q ^ p)`
induces on `V₀` (`weyl_structure`).

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix Finset Polynomial

variable {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
  {α : Type*} [Fintype α] [DecidableEq α]

section Eval

variable {R : Type*} [Ring R] [Algebra F R]

omit hp [CharP F p] in
theorem aeval_mulVec_eig (A : Matrix α α F) (f : F[X]) (y : α → F) (c : F)
    (h : A *ᵥ y = c • y) : aeval A f *ᵥ y = f.eval c • y := by
  have hpow : ∀ n : ℕ, A ^ n *ᵥ y = c ^ n • y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, add_mulVec, hf, hg, eval_add, add_smul]
  | monomial n a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mulVec, hpow, eval_monomial, smul_smul]

omit hp [CharP F p] in
theorem aeval_mulVec_congr {A B : Matrix α α F} (hAB : Commute A B) {y : α → F}
    (h : A *ᵥ y = B *ᵥ y) (f : F[X]) : aeval A f *ᵥ y = aeval B f *ᵥ y := by
  have hpow : ∀ n : ℕ, A ^ n *ᵥ y = B ^ n *ᵥ y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, h, mulVec_mulVec, ← (hAB.symm.pow_right n).eq,
        ← mulVec_mulVec, ih, mulVec_mulVec, ← pow_succ']
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, add_mulVec, add_mulVec, hf, hg]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← mulVec_mulVec, ← mulVec_mulVec, hpow]

omit hp [CharP F p] in
theorem isUnit_aeval_of_isNilpotent {t : R} (ht : IsNilpotent t) (f : F[X])
    (hf : f.eval 0 ≠ 0) : IsUnit (aeval t f) := by
  obtain ⟨g, hg⟩ := X_dvd_sub_C (p := f)
  have hf' : f = C (f.coeff 0) + X * g := by rw [← hg]; ring
  rw [hf', map_add, aeval_C, map_mul, aeval_X]
  apply IsNilpotent.isUnit_add_left_of_commute
  · exact (comm_aeval (Commute.refl t) g).symm.isNilpotent_mul_right ht
  · rw [coeff_zero_eq_eval_zero]
    exact (IsUnit.mk0 _ hf).map (algebraMap F R)
  · exact ((Algebra.commute_algebraMap_left _ _).symm.mul_left
      ((Algebra.commute_algebraMap_left _ _).symm))

omit hp [CharP F p] in
theorem eq_zero_of_isUnit_mulVec {A : Matrix α α F} (hA : IsUnit A) {y : α → F}
    (h : A *ᵥ y = 0) : y = 0 :=
  (mulVec_injective_iff_isUnit.2 hA) (h.trans (mulVec_zero A).symm)

end Eval

/-- Evaluate `1 - (X - c) ^ (p - 1)` at `L`. In prime characteristic `p`, when
`L ^ p = L` and `c` lies in the prime field, this projects onto the `c`-eigenspace. -/
noncomputable def eidem (p : ℕ) (L : Matrix α α F) (c : F) : Matrix α α F :=
  aeval L (1 - (Polynomial.X - C c) ^ (p - 1))

/-- The data of a Weyl pair in normal form. -/
structure WData (p : ℕ) (X Y t G : Matrix α α F) : Prop where
  hXY : X * Y - Y * X = 1
  htX : Commute t X
  htY : Commute t Y
  ht : t ^ p - t = X ^ p * Y ^ p
  hnil : IsNilpotent t
  hGX : Commute G X
  hGY : Commute G Y
  hGt : Commute G t
  huG : X ^ p * G = t
  hgG : (t ^ (p - 1) - 1) * G = Y ^ p

namespace WData

variable [Nonempty α] {X Y t G : Matrix α α F} (W : WData p X Y t G)
include W

omit hp [CharP F p] [Nonempty α] in
theorem hLt : Commute (X * Y - t) t :=
  ((W.htX.mul_right W.htY).symm.sub_left (Commute.refl t))

omit hp [CharP F p] [Nonempty α] in
theorem hLG : Commute (X * Y - t) G :=
  ((W.hGX.mul_right W.hGY).symm.sub_left W.hGt.symm)

omit hp [CharP F p] [Nonempty α] in
theorem L_mul_pow (k : ℕ) :
    (X * Y - t) * X ^ k = X ^ k * ((X * Y - t) - (k : F) • 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ((k : F) • (1 : Matrix α α F)) * X = X * ((k : F) • 1) := by
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    calc (X * Y - t) * X ^ (k + 1) = ((X * Y - t) * X ^ k) * X := by
          rw [pow_succ, mul_assoc]
      _ = X ^ k * ((X * Y - t) * X - ((k : F) • 1) * X) := by
          rw [ih, mul_assoc, sub_mul]
      _ = X ^ k * (X * ((X * Y - t) - 1) - X * ((k : F) • 1)) := by
          rw [L_mul_x W.hXY W.htX, hs]
      _ = X ^ (k + 1) * ((X * Y - t) - ((k + 1 : ℕ) : F) • 1) := by
          rw [pow_succ, mul_assoc, ← mul_sub]
          congr 2
          push_cast
          rw [add_smul, one_smul]
          abel

omit hp [CharP F p] [Nonempty α] in
theorem L_mul_Ypow (k : ℕ) :
    (X * Y - t) * Y ^ k = Y ^ k * ((X * Y - t) + (k : F) • 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ((k : F) • (1 : Matrix α α F)) * Y = Y * ((k : F) • 1) := by
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    calc (X * Y - t) * Y ^ (k + 1) = ((X * Y - t) * Y ^ k) * Y := by
          rw [pow_succ, mul_assoc]
      _ = Y ^ k * ((X * Y - t) * Y + ((k : F) • 1) * Y) := by
          rw [ih, mul_assoc, add_mul]
      _ = Y ^ k * (Y * ((X * Y - t) + 1) + Y * ((k : F) • 1)) := by
          rw [L_mul_y W.hXY W.htY, hs]
      _ = Y ^ (k + 1) * ((X * Y - t) + ((k + 1 : ℕ) : F) • 1) := by
          rw [pow_succ, mul_assoc, ← mul_add]
          congr 2
          push_cast
          rw [add_smul, one_smul]
          abel

/-- `L (X ^ k x) = -k X ^ k x` for `x ∈ ker L`. -/
theorem L_Xpow_ker {x : α → F} (hx : (X * Y - t) *ᵥ x = 0) (k : ℕ) :
    (X * Y - t) *ᵥ (X ^ k *ᵥ x) = (-(k : F)) • (X ^ k *ᵥ x) := by
  rw [mulVec_mulVec, W.L_mul_pow k, ← mulVec_mulVec, sub_mulVec, hx, smul_mulVec,
    one_mulVec, zero_sub, mulVec_neg, mulVec_smul, neg_smul]

theorem ker_comm {A : Matrix α α F} (hA : Commute A (X * Y - t)) {x : α → F}
    (hx : (X * Y - t) *ᵥ x = 0) : (X * Y - t) *ᵥ (A *ᵥ x) = 0 := by
  rw [mulVec_mulVec, ← hA.eq, ← mulVec_mulVec, hx, mulVec_zero]

/-- `Y ^ k X ^ k = ∏_{j < k} (t - (j + 1))` on `ker L`. -/
theorem YpowXpow_ker (k : ℕ) {x : α → F} (hx : (X * Y - t) *ᵥ x = 0) :
    (Y ^ k * X ^ k) *ᵥ x = aeval t (∏ j ∈ range k, (Polynomial.X - C ((j + 1 : ℕ) : F)))
      *ᵥ x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hYX : Y * X = (X * Y - t) + t - 1 := by rw [yx_eq W.hXY]; abel
    have hv : (Y * X) *ᵥ (X ^ k *ᵥ x) =
        X ^ k *ᵥ ((t - ((k + 1 : ℕ) : F) • 1) *ᵥ x) := by
      rw [hYX, sub_mulVec, add_mulVec, W.L_Xpow_ker hx k, mulVec_mulVec (M := t),
        (W.htX.pow_right k).eq, ← mulVec_mulVec, one_mulVec, sub_mulVec, mulVec_sub,
        smul_mulVec, one_mulVec, mulVec_smul]
      push_cast
      rw [add_smul, one_smul, neg_smul]
      abel
    have e1 : (Y ^ (k + 1) * X ^ (k + 1)) *ᵥ x = (Y ^ k * X ^ k) *ᵥ
        ((t - ((k + 1 : ℕ) : F) • 1) *ᵥ x) := by
      have : Y ^ (k + 1) * X ^ (k + 1) = Y ^ k * (Y * X) * X ^ k := by
        rw [pow_succ Y k, pow_succ' X k]; simp only [mul_assoc]
      rw [this, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_mulVec]
    have hx' : (X * Y - t) *ᵥ ((t - ((k + 1 : ℕ) : F) • 1) *ᵥ x) = 0 :=
      W.ker_comm ((W.hLt.symm.sub_left ((Commute.one_left _).smul_left _))) hx
    rw [e1, ih hx', prod_range_succ, map_mul, ← mulVec_mulVec]
    congr 2
    simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

theorem L_pow_eq : (X * Y - t) ^ p = X * Y - t :=
  L_pow (p := p) W.hXY W.htX W.htY F W.ht

theorem E_ker_shift {y : α → F} {c : F} (hy : (X * Y - t) *ᵥ y = c • y) :
    (X * Y) *ᵥ y = (t + c • 1) *ᵥ y := by
  have : X * Y = (X * Y - t) + t := by abel
  rw [this, add_mulVec, hy, add_mulVec, smul_mulVec, one_mulVec]
  abel

omit hp [CharP F p] [Nonempty α] in
theorem comm_E_shift (c : F) : Commute (X * Y) (t + c • 1) :=
  ((W.htX.mul_right W.htY).symm).add_right ((Commute.one_right _).smul_right _)

/-- `X ^ k Y ^ k` acts on the `c`-eigenspace of `L` as `∏_{j < k} (t + c + j)`. -/
theorem XpowYpow_eig (k : ℕ) {y : α → F} {c : F} (hy : (X * Y - t) *ᵥ y = c • y) :
    (X ^ k * Y ^ k) *ᵥ y =
      aeval t ((risingPoly F k).comp (Polynomial.X + C c)) *ᵥ y := by
  rw [pow_mul_pow_eq_aeval W.hXY F, aeval_mulVec_congr (W.comm_E_shift c) (W.E_ker_shift hy),
    aeval_comp]
  simp [Algebra.algebraMap_eq_smul_one]

omit W [Nonempty α] [Fintype α] [DecidableEq α] in
theorem natCast_pred_eq : (((p - 1 : ℕ) : F)) = -1 := by
  rw [Nat.cast_sub hp.out.one_lt.le, CharP.cast_eq_zero, Nat.cast_one, zero_sub]

/-- On `ker L`, `Y = X ^ (p - 1) G`. -/
theorem Y_ker {x : α → F} (hx : (X * Y - t) *ᵥ x = 0) :
    Y *ᵥ x = X ^ (p - 1) *ᵥ (G *ᵥ x) := by
  have hGx : (X * Y - t) *ᵥ (G *ᵥ x) = 0 := W.ker_comm W.hLG.symm hx
  set y := Y *ᵥ x - X ^ (p - 1) *ᵥ (G *ᵥ x) with hydef
  have hLy : (X * Y - t) *ᵥ y = (1 : F) • y := by
    rw [one_smul, hydef, mulVec_sub, mulVec_mulVec, L_mul_y W.hXY W.htY, ← mulVec_mulVec,
      add_mulVec, hx, one_mulVec, zero_add, W.L_Xpow_ker hGx, natCast_pred_eq, neg_neg,
      one_smul]
  have hY : Y ^ (p - 1) *ᵥ y = 0 := by
    rw [hydef, mulVec_sub, mulVec_mulVec, ← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le,
      mulVec_mulVec, W.YpowXpow_ker (p - 1) hGx, prod_X_sub_succ p]
    simp only [map_sub, map_pow, aeval_X, map_one]
    rw [mulVec_mulVec, W.hgG, sub_self]
  have hXY := W.XpowYpow_eig (p - 1) hLy
  rw [← mulVec_mulVec, hY, mulVec_zero] at hXY
  have hunit : IsUnit (aeval t ((risingPoly F (p - 1)).comp (Polynomial.X + C 1))) := by
    apply isUnit_aeval_of_isNilpotent W.hnil
    rw [eval_comp]
    simp only [eval_add, eval_X, eval_C, zero_add, risingPoly, eval_prod]
    rw [prod_ne_zero_iff]
    intro j hj
    rw [mem_range] at hj
    have := natCast_ne_zero_of_lt (F := F) p (i := j + 1) (by omega) (by omega)
    push_cast at this
    rwa [add_comm]
  have := eq_zero_of_isUnit_mulVec hunit hXY.symm
  rw [hydef, sub_eq_zero] at this
  exact this

theorem eidem_eig {y : α → F} {c d : F} (hy : (X * Y - t) *ᵥ y = c • y) :
    eidem p (X * Y - t) d *ᵥ y = (1 - (c - d) ^ (p - 1)) • y := by
  unfold eidem
  rw [aeval_mulVec_eig _ _ _ _ hy]
  simp

theorem sum_eidem : ∑ i ∈ range p, eidem p (X * Y - t) ((i : ℕ) : F) = 1 := by
  unfold eidem
  rw [← map_sum, sum_lagrange p, map_one]

theorem L_eidem (i : ℕ) (v : α → F) :
    (X * Y - t) *ᵥ (eidem p (X * Y - t) (i : F) *ᵥ v) = (i : F) • (eidem p (X * Y - t) (i : F) *ᵥ v) := by
  have hpoly : (Polynomial.X - C (i : F)) * (1 - (Polynomial.X - C (i : F)) ^ (p - 1)) =
      Polynomial.X - Polynomial.X ^ p := by
    have h1 : (Polynomial.X - C (i : F)) ^ p = Polynomial.X ^ p - C (i : F) := by
      rw [sub_pow_char, ← C_pow, natCast_pow_char p i]
    have h2 : (Polynomial.X - C (i : F)) * (1 - (Polynomial.X - C (i : F)) ^ (p - 1)) =
        (Polynomial.X - C (i : F)) - (Polynomial.X - C (i : F)) ^ p := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le]
    rw [h2, h1]; ring
  have hzero : ((X * Y - t) - (i : F) • 1) * eidem p (X * Y - t) (i : F) = 0 := by
    unfold eidem
    have : (X * Y - t) - (i : F) • 1 = aeval (X * Y - t) (Polynomial.X - C (i : F)) := by
      rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [this, ← map_mul, hpoly, map_sub, map_pow, aeval_X, W.L_pow_eq, sub_self]
  have := congrArg (· *ᵥ v) hzero
  simp only [zero_mulVec] at this
  rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
  exact this

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The frame map `Φ (ins k w) = X ^ k φ w`. -/
def frameMap (X : Matrix α α F) (φ : Matrix α β F) : Matrix α (Fin p × β) F :=
  Matrix.of fun r x => (X ^ x.1.val * φ) r x.2

omit W in
omit hp [CharP F p] [Nonempty α] in
theorem frameMap_ins (φ : Matrix α β F) (k : Fin p) (w : β → F) :
    frameMap (p := p) X φ *ᵥ ins k w = X ^ k.val *ᵥ (φ *ᵥ w) := by
  rw [mulVec_ins, mulVec_mulVec]
  rfl

theorem frameMap_injective {φ : Matrix α β F}
    (hLφ : ∀ w, (X * Y - t) *ᵥ (φ *ᵥ w) = 0) (hφ : Function.Injective φ.mulVec) :
    Function.Injective (frameMap (p := p) X φ).mulVec := by
  have key : ∀ g, frameMap (p := p) X φ *ᵥ g = 0 → g = 0 := by
    intro g hg
    have hsum : frameMap (p := p) X φ *ᵥ g =
        ∑ l : Fin p, X ^ l.val *ᵥ (φ *ᵥ blk g l) := by
      conv_lhs => rw [sum_ins g]
      rw [mulVec_sum]
      simp only [frameMap_ins]
    have hblk : ∀ k : Fin p, blk g k = 0 := by
      intro k
      have hk := congrArg (eidem p (X * Y - t) (-(k.val : F)) *ᵥ ·) hg
      simp only [mulVec_zero] at hk
      rw [hsum, mulVec_sum] at hk
      rw [Finset.sum_eq_single k] at hk
      · rw [W.eidem_eig (W.L_Xpow_ker (hLφ _) k.val), sub_self,
          zero_pow (by have := hp.out.one_lt; omega), sub_zero, one_smul] at hk
        have h2 : (Y ^ k.val * X ^ k.val) *ᵥ (φ *ᵥ blk g k) = 0 := by
          rw [← mulVec_mulVec, hk, mulVec_zero]
        rw [W.YpowXpow_ker k.val (hLφ _)] at h2
        have hunit : IsUnit (aeval t
            (∏ j ∈ range k.val, (Polynomial.X - C ((j + 1 : ℕ) : F)))) := by
          apply isUnit_aeval_of_isNilpotent W.hnil
          rw [eval_prod, prod_ne_zero_iff]
          intro j hj
          rw [mem_range] at hj
          simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
          exact natCast_ne_zero_of_lt p (by omega) (by have := k.2; omega)
        have h3 := eq_zero_of_isUnit_mulVec hunit h2
        exact hφ (h3.trans (mulVec_zero φ).symm)
      · intro l _ hl
        rw [W.eidem_eig (W.L_Xpow_ker (hLφ _) l.val)]
        have : (-(l.val : F) - -(k.val : F)) = (k.val : F) - l.val := by ring
        rw [this, sub_pow_sub_one p l.2 k.2 (fun h => hl (Fin.ext h)), sub_self, zero_smul]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [sum_ins g]
    simp [hblk]
  intro g g' h
  have := key (g - g') (by rw [mulVec_sub, h, sub_self])
  exact sub_eq_zero.1 this

theorem frameMap_surjective {φ : Matrix α β F}
    (hspan : ∀ x, (X * Y - t) *ᵥ x = 0 → ∃ w, φ *ᵥ w = x) :
    Function.Surjective (frameMap (p := p) X φ).mulVec := by
  have heig : ∀ i : ℕ, i < p → ∀ y : α → F, (X * Y - t) *ᵥ y = (i : F) • y →
      ∃ f, frameMap (p := p) X φ *ᵥ f = y := by
    intro i hi y hy
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · obtain ⟨w, hw⟩ := hspan y (by simpa using hy)
      refine ⟨ins ⟨0, hp.out.pos⟩ w, ?_⟩
      rw [frameMap_ins, pow_zero, one_mulVec, hw]
    · set k := p - i with hk
      have hunit : IsUnit (aeval t ((risingPoly F k).comp (Polynomial.X + C (i : F)))) := by
        apply isUnit_aeval_of_isNilpotent W.hnil
        rw [eval_comp]
        simp only [eval_add, eval_X, eval_C, zero_add, risingPoly, eval_prod]
        rw [prod_ne_zero_iff]
        intro j hj
        rw [mem_range] at hj
        have := natCast_ne_zero_of_lt (F := F) p (i := i + j) (by omega) (by omega)
        push_cast at this
        exact this
      set c := aeval t ((risingPoly F k).comp (Polynomial.X + C (i : F)))
      have hcL : Commute c (X * Y - t) := comm_aeval W.hLt.symm _
      set c' : Matrix α α F := ↑(hunit.unit⁻¹)
      have hc'L : Commute c' (X * Y - t) := Commute.units_inv_left hcL
      have hy' : (X * Y - t) *ᵥ (c' *ᵥ y) = (i : F) • (c' *ᵥ y) := by
        rw [mulVec_mulVec, ← hc'L.eq, ← mulVec_mulVec, hy, mulVec_smul]
      have hz : (X * Y - t) *ᵥ (Y ^ k *ᵥ (c' *ᵥ y)) = 0 := by
        rw [mulVec_mulVec, W.L_mul_Ypow k, ← mulVec_mulVec, add_mulVec, hy', smul_mulVec,
          one_mulVec, ← add_smul]
        have : ((i : F) + (k : F)) = 0 := by
          rw [← Nat.cast_add, show i + k = p by omega, CharP.cast_eq_zero]
        rw [this, zero_smul, mulVec_zero]
      obtain ⟨w, hw⟩ := hspan _ hz
      refine ⟨ins ⟨k, by omega⟩ w, ?_⟩
      rw [frameMap_ins, hw, mulVec_mulVec, W.XpowYpow_eig k hy', mulVec_mulVec]
      rw [hunit.mul_val_inv, one_mulVec]
  intro v
  have hv : v = ∑ i ∈ range p, eidem p (X * Y - t) ((i : ℕ) : F) *ᵥ v := by
    rw [← sum_mulVec, W.sum_eidem, one_mulVec]
  have : ∀ i ∈ range p, ∃ f, frameMap (p := p) X φ *ᵥ f = eidem p (X * Y - t) ((i : ℕ) : F) *ᵥ v :=
    fun i hi => heig i (mem_range.1 hi) _ (W.L_eidem i v)
  choose f hf using this
  refine ⟨∑ i ∈ (range p).attach, f i.1 i.2, ?_⟩
  rw [mulVec_sum, hv]
  rw [← Finset.sum_attach (range p) (fun i => eidem p (X * Y - t) ((i : ℕ) : F) *ᵥ v)]
  exact Finset.sum_congr rfl (fun i _ => hf i.1 i.2)

theorem card_eq_of_frame {φ : Matrix α β F}
    (hLφ : ∀ w, (X * Y - t) *ᵥ (φ *ᵥ w) = 0) (hφ : Function.Injective φ.mulVec)
    (hspan : ∀ x, (X * Y - t) *ᵥ x = 0 → ∃ w, φ *ᵥ w = x) [Fintype F] :
    Fintype.card α = p * Fintype.card β := by
  have hbij : Function.Bijective (frameMap (p := p) X φ).mulVec :=
    ⟨W.frameMap_injective hLφ hφ, W.frameMap_surjective hspan⟩
  have h := Fintype.card_congr (Equiv.ofBijective _ hbij)
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] at h
  exact (Nat.pow_right_injective (Fintype.one_lt_card (α := F))).eq_iff.1 h.symm

end WData


/-! ## Frames and the structure theorem -/

section Frames

variable {β : Type*} [Fintype β] [DecidableEq β]

omit hp [CharP F p] in
omit [Fintype α] [DecidableEq α] in
theorem matrix_eq_of_mulVec {A B : Matrix α β F} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext r j
  have := congrFun (h (Pi.single j 1)) r
  simpa [mulVec_single_one] using this

omit hp [CharP F p] in
omit [Fintype α] [DecidableEq α] in
theorem cancel_left_of_injective {φ : Matrix α β F} (hφ : Function.Injective φ.mulVec)
    {A B : Matrix β β F} (h : φ * A = φ * B) : A = B := by
  apply matrix_eq_of_mulVec
  intro v
  apply hφ
  rw [mulVec_mulVec, mulVec_mulVec, h]

omit hp [CharP F p] in
omit [DecidableEq α] in
/-- A basis of `ker L`, as a matrix. -/
theorem exists_frame (L : Matrix α α F) :
    ∃ d : ℕ, ∃ φ : Matrix α (Fin d) F, (∀ w, L *ᵥ (φ *ᵥ w) = 0) ∧
      Function.Injective φ.mulVec ∧ (∀ x, L *ᵥ x = 0 → ∃ w, φ *ᵥ w = x) := by
  set K := LinearMap.ker (Matrix.mulVecLin L)
  let b := Module.finBasis F K
  set φ : Matrix α (Fin (Module.finrank F K)) F := Matrix.of fun r j => (b j : α → F) r
  have hφ : ∀ w, φ *ᵥ w = ((∑ j, w j • b j : K) : α → F) := by
    intro w
    ext r
    simp [φ, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  refine ⟨_, φ, ?_, ?_, ?_⟩
  · intro w
    rw [hφ]
    exact (∑ j, w j • b j).2
  · intro w w' h
    rw [hφ, hφ] at h
    have h' := Subtype.ext h
    have := (Fintype.linearIndependent_iff.1 b.linearIndependent) (w - w')
      (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h', sub_self])
    funext j
    exact sub_eq_zero.1 (this j)
  · intro x hx
    refine ⟨fun j => b.repr ⟨x, hx⟩ j, ?_⟩
    rw [hφ, b.sum_repr]

omit hp [CharP F p] in
omit [DecidableEq α] in
theorem exists_intw {L A : Matrix α α F} {φ : Matrix α β F} (hA : Commute A L)
    (hLφ : ∀ w, L *ᵥ (φ *ᵥ w) = 0) (hspan : ∀ x, L *ᵥ x = 0 → ∃ w, φ *ᵥ w = x) :
    ∃ A' : Matrix β β F, A * φ = φ * A' := by
  have : ∀ j, ∃ w, φ *ᵥ w = A *ᵥ (φ *ᵥ Pi.single j 1) := by
    intro j
    apply hspan
    rw [mulVec_mulVec, ← hA.eq, ← mulVec_mulVec, hLφ, mulVec_zero]
  choose w hw using this
  refine ⟨Matrix.of fun i j => w j i, ?_⟩
  ext r j
  have h1 := congrFun (hw j) r
  rw [mulVec_mulVec] at h1
  have h2 : (A * φ) r j = ((A * φ) *ᵥ Pi.single j 1) r := by simp
  have h3 : (φ * Matrix.of fun i j => w j i) r j = (φ *ᵥ w j) r := by
    simp [mul_apply, mulVec, dotProduct]
  rw [h2, h3, h1]

end Frames

section Pair

variable [Nonempty α] {M : ℕ} (hM : ∀ x : Matrix α α F, x ^ p ^ (2 * M) = x ^ p ^ M)
  (hM1 : 1 ≤ M)

include hM hM1

theorem XP_pow_char {P : Matrix α α F} :
    XP p M P ^ p = uP p M (P ^ p) := by
  unfold XP uP
  rw [sub_pow_char_of_commute p (comm_aP ((Commute.refl P).pow_left p)).symm,
    aP_pow hM hM1]

theorem wdata_of_weyl {P Q : Matrix α α F} (h : P * Q - Q * P = 1) :
    WData p (XP p M P) (XP p M Q) (tP p M (P ^ p) (Q ^ p)) (GP p M (P ^ p) (Q ^ p)) := by
  set C := P ^ p
  set D := Q ^ p
  have hCQ : Commute C Q := commute_pow_char_left P Q h
  have hPD : Commute P D := commute_pow_char_right P Q h
  have hCD : Commute C D := hCQ.pow_right p
  have hCP : Commute C P := (Commute.refl P).pow_left p
  have hDQ : Commute D Q := (Commute.refl Q).pow_left p
  have hCX : Commute C (XP p M P) := hCP.sub_right (comm_aP (Commute.refl C)).symm
  have hCY : Commute C (XP p M Q) := hCQ.sub_right (comm_aP hCD.symm).symm
  have hDX : Commute D (XP p M P) := hPD.symm.sub_right (comm_aP hCD).symm
  have hDY : Commute D (XP p M Q) := hDQ.sub_right (comm_aP (Commute.refl D)).symm
  have haQ : Commute (aP p M C) Q := comm_aP hCQ
  have hbP : Commute (aP p M D) P := comm_aP hPD.symm
  have hab : Commute (aP p M C) (aP p M D) := comm_aP (comm_aP hCD.symm).symm
  have haP : Commute (aP p M C) P := comm_aP hCP
  have hbQ : Commute (aP p M D) Q := comm_aP hDQ
  refine ⟨?_, comm_tP hCX hDX, comm_tP hCY hDY, ?_, ⟨p ^ M, tP_pow hM hCD⟩,
    comm_GP hCX hDX, comm_GP hCY hDY,
    comm_GP (comm_tP (Commute.refl C) hCD.symm).symm (comm_tP hCD (Commute.refl D)).symm,
    ?_, ?_⟩
  · have e : XP p M P * XP p M Q - XP p M Q * XP p M P =
        (P * Q - Q * P) - (P * aP p M D - aP p M D * P) - (aP p M C * Q - Q * aP p M C) +
          (aP p M C * aP p M D - aP p M D * aP p M C) := by
      simp only [XP]; noncomm_ring
    rw [e, h, hbP.eq, haQ.eq, hab.eq]
    simp
  · rw [XP_pow_char hM hM1, XP_pow_char hM hM1]; exact tP_sub hM hCD
  · rw [XP_pow_char hM hM1]; exact uP_mul_GP hM hCD
  · rw [XP_pow_char hM hM1]; exact GP_mul hM hCD

/-- The structure theorem: every Weyl pair is conjugate to a model pair. -/
theorem weyl_structure [Fintype F] (m : ℕ) (hcard : Fintype.card α = p * m)
    {P Q : Matrix α α F} (h : P * Q - Q * P = 1) :
    ∃ (Φ : Matrix α (Fin p × Fin m) F) (C D : Matrix (Fin m) (Fin m) F),
      Function.Bijective Φ.mulVec ∧ Commute C D ∧
      P * Φ = Φ * Pt p M C D ∧ Q * Φ = Φ * Qt p M C D := by
  have W := wdata_of_weyl hM hM1 h
  set X := XP p M P
  set Y := XP p M Q
  set t := tP p M (P ^ p) (Q ^ p)
  set G := GP p M (P ^ p) (Q ^ p)
  obtain ⟨d, φ, hLφ, hφ, hspan⟩ := exists_frame (X * Y - t)
  have hd := W.card_eq_of_frame hLφ hφ hspan
  rw [Fintype.card_fin, hcard] at hd
  have hdm : m = d := Nat.eq_of_mul_eq_mul_left hp.out.pos hd
  subst hdm
  set C := P ^ p
  set D := Q ^ p
  have hCQ : Commute C Q := commute_pow_char_left P Q h
  have hPD : Commute P D := commute_pow_char_right P Q h
  have hCD : Commute C D := hCQ.pow_right p
  have hCX : Commute C X := ((Commute.refl P).pow_left p).sub_right (comm_aP (Commute.refl C)).symm
  have hCY : Commute C Y := hCQ.sub_right (comm_aP hCD.symm).symm
  have hDX : Commute D X := hPD.symm.sub_right (comm_aP hCD).symm
  have hDY : Commute D Y := ((Commute.refl Q).pow_left p).sub_right (comm_aP (Commute.refl D)).symm
  have hCL : Commute C (X * Y - t) := (hCX.mul_right hCY).sub_right (comm_tP (Commute.refl C) hCD.symm).symm
  have hDL : Commute D (X * Y - t) := (hDX.mul_right hDY).sub_right (comm_tP hCD (Commute.refl D)).symm
  obtain ⟨C', hC'⟩ := exists_intw hCL hLφ hspan
  obtain ⟨D', hD'⟩ := exists_intw hDL hLφ hspan
  have iC : Intw φ C C' := hC'
  have iD : Intw φ D D' := hD'
  have hCD' : Commute C' D' := by
    apply cancel_left_of_injective hφ
    show φ * (C' * D') = φ * (D' * C')
    rw [← Matrix.mul_assoc, ← hC', Matrix.mul_assoc, ← hD', ← Matrix.mul_assoc, hCD.eq,
      Matrix.mul_assoc, hC', ← Matrix.mul_assoc, hD', Matrix.mul_assoc]
  set Φ := WData.frameMap (p := p) X φ
  have hX0 : ∀ w : Fin m → F, (X * Y - t) *ᵥ (φ *ᵥ w) = 0 := hLφ
  -- central data on the frame
  have ia := iC.aP p M
  have ib := iD.aP p M
  have iu := iC.uP p M
  have it := iC.tP p M iD
  have iG := iC.GP p M iD
  unfold Intw at ia ib iu it iG
  have haX : Commute (aP p M C) X := comm_aP hCX
  have hbX : Commute (aP p M D) X := comm_aP hDX
  have hPX : P = X + aP p M C := (sub_add_cancel P _).symm
  have hQY : Q = Y + aP p M D := (sub_add_cancel Q _).symm
  have hXp : X ^ p = uP p M C := XP_pow_char hM hM1
  have hlift : ∀ (A : Matrix α α F) (A' : Matrix (Fin m) (Fin m) F), A * φ = φ * A' →
      Commute A X → ∀ (k : Fin p) w, X ^ k.val *ᵥ (A *ᵥ (φ *ᵥ w)) =
        X ^ k.val *ᵥ (φ *ᵥ (A' *ᵥ w)) := by
    intro A A' hA _ k w
    rw [mulVec_mulVec (M := A), hA, ← mulVec_mulVec]
  have hcomm : ∀ (A : Matrix α α F), Commute A X → ∀ (k : ℕ) v,
      A *ᵥ (X ^ k *ᵥ v) = X ^ k *ᵥ (A *ᵥ v) := by
    intro A hA k v
    rw [mulVec_mulVec, (hA.pow_right k).eq, ← mulVec_mulVec]
  refine ⟨Φ, C', D', ⟨W.frameMap_injective hLφ hφ, W.frameMap_surjective hspan⟩, hCD', ?_, ?_⟩
  · apply ext_ins
    intro k w
    have L1 : (P * Φ) *ᵥ ins k w =
        X ^ (k.val + 1) *ᵥ (φ *ᵥ w) + X ^ k.val *ᵥ (φ *ᵥ (aP p M C' *ᵥ w)) := by
      rw [← mulVec_mulVec, WData.frameMap_ins, hPX, add_mulVec, mulVec_mulVec (M := X),
        ← pow_succ', hcomm _ haX, hlift _ _ ia haX]
    have L2 : (Φ * Pt p M C' D') *ᵥ ins k w =
        Φ *ᵥ (Xt p (uP p M C') *ᵥ ins k w) + X ^ k.val *ᵥ (φ *ᵥ (aP p M C' *ᵥ w)) := by
      rw [← mulVec_mulVec, Pt, add_mulVec, mulVec_add, liftHom_ins, WData.frameMap_ins]
    rw [L1, L2]
    congr 1
    by_cases hk : k.val + 1 = p
    · rw [Xt_ins_last _ hk (k := ⟨0, hp.out.pos⟩) rfl, WData.frameMap_ins, pow_zero,
        one_mulVec, mulVec_mulVec (M := φ), ← iu, hk, hXp, mulVec_mulVec]
    · rw [Xt_ins_succ _ (k := ⟨k.val + 1, by have := k.2; omega⟩) rfl, WData.frameMap_ins]
  · apply ext_ins
    intro k w
    have L1 : (Q * Φ) *ᵥ ins k w =
        Y *ᵥ (X ^ k.val *ᵥ (φ *ᵥ w)) + X ^ k.val *ᵥ (φ *ᵥ (aP p M D' *ᵥ w)) := by
      rw [← mulVec_mulVec, WData.frameMap_ins, hQY, add_mulVec, hcomm _ hbX,
        hlift _ _ ib hbX]
    have L2 : (Φ * Qt p M C' D') *ᵥ ins k w =
        Φ *ᵥ (Yt p (tP p M C' D') (GP p M C' D') *ᵥ ins k w) +
          X ^ k.val *ᵥ (φ *ᵥ (aP p M D' *ᵥ w)) := by
      rw [← mulVec_mulVec, Qt, add_mulVec, mulVec_add, liftHom_ins, WData.frameMap_ins]
    rw [L1, L2]
    congr 1
    by_cases hk : k.val = 0
    · rw [Yt_ins_zero _ _ hk (k := ⟨p - 1, by have := hp.out.pos; omega⟩)
        (by simp; have := hp.out.pos; omega), WData.frameMap_ins, hk, pow_zero, one_mulVec,
        W.Y_ker (hX0 w), mulVec_mulVec (M := G), iG, ← mulVec_mulVec]
    · obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
      rw [Yt_ins_pred _ _ (k := ⟨j, by have := k.2; omega⟩) (by simp; omega),
        WData.frameMap_ins]
      have hcomm' := pow_succ_mul_sub X Y W.hXY j
      have e : Y * X ^ (j + 1) =
          X ^ (j + 1) * Y - ((j + 1 : ℕ) : F) • X ^ j := by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul F] at hcomm'
        rw [← hcomm']; abel
      have hXjp : X ^ (j + 1) * X ^ (p - 1) = X ^ j * X ^ p := by
        rw [← pow_add, ← pow_add]; congr 1; have := hp.out.pos; omega
      simp only
      rw [hj, mulVec_mulVec (M := Y), e, sub_mulVec, ← mulVec_mulVec (M := X ^ (j + 1)),
        W.Y_ker (hX0 w), mulVec_mulVec (M := X ^ (j + 1)), hXjp, ← mulVec_mulVec (M := X ^ j),
        mulVec_mulVec (M := X ^ p), W.huG, mulVec_mulVec (M := t), it, ← mulVec_mulVec]
      simp only [sub_mulVec, mulVec_sub, smul_mulVec, one_mulVec, mulVec_smul]

end Pair

end WeylTransferFiniteFields.Proofs
