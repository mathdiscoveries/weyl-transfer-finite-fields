/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Hermitian
public import WeylTransferFiniteFields.Forms
public import WeylTransferFiniteFields.Star
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Hermitian decomposition and the `u_m(q)` bijection

Let `K` have `q ^ 2` elements and `A^* = fstar q A`, the transpose of the
entrywise `q`-th power (the library's `frobStar`, written out so that this
helper module sits below `WeylTransferFiniteFields.Basic`). In every
characteristic (including `2`):

* there is `e : K` with `e ^ q ≠ e` (`exists_pow_ne_self`);
* every `A` is `H + e • K'` with `H^* = H`, `K'^* = K'`, uniquely
  (`exists_herm_decomp`, `herm_decomp_unique`), and then
  `A A^* - A^* A = (e ^ q - e) • (H K' - K' H)` (`normal_comm_herm`);
* `νU_m(q)` equals the number of commuting pairs of skew-Hermitian `m × m`
  matrices, i.e. of commuting pairs in `u_m(q)` (`card_normal_eq_card_skew`).

The bijection used is `A ↦ (e • A^* - e ^ q • A, A - A^*)`, which is the
paper's `(H, K') ↦ (θ • H, θ • K')` with `θ = e - e ^ q`; its inverse is
`(S₁, S₂) ↦ θ⁻¹ • (S₁ + e • S₂)`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs.Herm

/-- `A^*`: the transpose of the entrywise `q`-th power of `A`. -/
def fstar {K : Type} [Field K] {m : ℕ} (q : ℕ) (A : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.transpose (A.map (fun x => x ^ q))

/-! ## Two commutator identities in any algebra -/

section Identities

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

/-- `(a • B - b • A) (A - B) - (A - B) (a • B - b • A)
= (b - a) • (A B - B A)`. -/
theorem comm_split (A B : R) (a b : k) :
    (a • B - b • A) * (A - B) - (A - B) * (a • B - b • A) =
      (b - a) • (A * B - B * A) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  module

/-- `(X + a • Y) (X + b • Y) - (X + b • Y) (X + a • Y)
= (b - a) • (X Y - Y X)`. -/
theorem comm_join (X Y : R) (a b : k) :
    (X + a • Y) * (X + b • Y) - (X + b • Y) * (X + a • Y) =
      (b - a) • (X * Y - Y * X) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

end Identities

/-! ## The conjugate transpose over a field with `q ^ 2` elements -/

section Star

variable {K : Type} [Field K] [Fintype K] {q : ℕ}
  (hq : Fintype.card K = q ^ 2) {m : ℕ}

include hq

theorem fstar_eq_st (A : Matrix (Fin m) (Fin m) K) :
    fstar q A = st (Forms.conj hq) A := rfl

theorem pow_pow_q (x : K) : (x ^ q) ^ q = x := Forms.conj_conj hq x

theorem sub_pow_q' (x y : K) : (x - y) ^ q = x ^ q - y ^ q :=
  map_sub (Forms.conj hq) x y

theorem fstar_fstar (A : Matrix (Fin m) (Fin m) K) :
    fstar q (fstar q A) = A := by
  rw [fstar_eq_st hq, fstar_eq_st hq]
  exact st_st _ (Forms.conj_conj hq) A

theorem fstar_add (A B : Matrix (Fin m) (Fin m) K) :
    fstar q (A + B) = fstar q A + fstar q B := by
  simp only [fstar_eq_st hq, st_add]

theorem fstar_sub (A B : Matrix (Fin m) (Fin m) K) :
    fstar q (A - B) = fstar q A - fstar q B := by
  simp only [fstar_eq_st hq, st_sub]

theorem fstar_smul (c : K) (A : Matrix (Fin m) (Fin m) K) :
    fstar q (c • A) = c ^ q • fstar q A := by
  rw [fstar_eq_st hq, fstar_eq_st hq, st_smul]
  rfl

/-- Some `e` is not fixed by `x ↦ x ^ q`: the nonzero fixed points number at
most `q - 1 < q ^ 2 - 1`. -/
theorem exists_pow_ne_self : ∃ e : K, e ^ q ≠ e := by
  classical
  have hq2 := two_le_of_card_eq_sq hq
  by_contra hcon
  have hall : ∀ y : K, y ^ q = y := fun y => by
    by_contra hy
    exact hcon ⟨y, hy⟩
  have hsub : Finset.univ.erase (0 : K) ⊆ fixedUnits q := by
    intro y hy
    simp only [fixedUnits, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Finset.ne_of_mem_erase hy, hall y⟩
  have h := (Finset.card_le_card hsub).trans (card_fixedUnits_le hq)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    hq] at h
  have h' : q ^ 2 ≤ q := by omega
  nlinarith

/-- `((e - e ^ q)⁻¹) ^ q = -(e - e ^ q)⁻¹`. -/
theorem inv_sub_pow_q (e : K) :
    ((e - e ^ q)⁻¹) ^ q = -(e - e ^ q)⁻¹ := by
  rw [inv_pow, sub_pow_q' hq, pow_pow_q hq, ← neg_sub, inv_neg]

end Star

/-! ## The Hermitian decomposition `A = H + e • K'` -/

section Decomp

variable {K : Type} [Field K] [Fintype K] {q : ℕ}
  (hq : Fintype.card K = q ^ 2) {m : ℕ}

include hq

/-- For Hermitian `H`, `K'`: `A = H + e • K'` has
`A A^* - A^* A = (e ^ q - e) • (H K' - K' H)`. -/
theorem normal_comm_herm (e : K) {H K' : Matrix (Fin m) (Fin m) K}
    (hH : fstar q H = H) (hK : fstar q K' = K') :
    (H + e • K') * fstar q (H + e • K') -
        fstar q (H + e • K') * (H + e • K') =
      (e ^ q - e) • (H * K' - K' * H) := by
  rw [fstar_add hq, fstar_smul hq, hH, hK]
  exact comm_join H K' e (e ^ q)

/-- Every `A` is `H + e • K'` with `H`, `K'` Hermitian, once `e ^ q ≠ e`:
`K' = (e - e ^ q)⁻¹ • (A - A^*)` and `H = A - e • K'`. -/
theorem exists_herm_decomp {e : K} (he : e ^ q ≠ e)
    (A : Matrix (Fin m) (Fin m) K) :
    ∃ H K' : Matrix (Fin m) (Fin m) K, fstar q H = H ∧
      fstar q K' = K' ∧ A = H + e • K' := by
  have hd : e - e ^ q ≠ 0 := sub_ne_zero.2 (Ne.symm he)
  set K' := (e - e ^ q)⁻¹ • (A - fstar q A) with hK'
  have hdK : (e - e ^ q) • K' = A - fstar q A := by
    rw [hK', smul_smul, mul_inv_cancel₀ hd, one_smul]
  have hKs : fstar q K' = K' := by
    rw [hK', fstar_smul hq, fstar_sub hq, fstar_fstar hq,
      inv_sub_pow_q hq, neg_smul, ← smul_neg, neg_sub]
  have hAs : fstar q A = A - (e - e ^ q) • K' := by
    rw [hdK, sub_sub_cancel]
  refine ⟨A - e • K', K', ?_, hKs, by abel⟩
  rw [fstar_sub hq, fstar_smul hq, hKs, hAs]
  module

/-- The decomposition is unique. -/
theorem herm_decomp_unique {e : K} (he : e ^ q ≠ e)
    {H K' H' K'' : Matrix (Fin m) (Fin m) K}
    (hH : fstar q H = H) (hK : fstar q K' = K')
    (hH' : fstar q H' = H') (hK' : fstar q K'' = K'')
    (h : H + e • K' = H' + e • K'') : H = H' ∧ K' = K'' := by
  have hd : e - e ^ q ≠ 0 := sub_ne_zero.2 (Ne.symm he)
  have hs := congrArg (fstar q) h
  rw [fstar_add hq, fstar_add hq, fstar_smul hq, fstar_smul hq,
    hH, hK, hH', hK'] at hs
  have h0 : (e - e ^ q) • (K' - K'') = 0 := by
    have : (e - e ^ q) • (K' - K'') =
        (H + e • K' - (H' + e • K'')) - (H + e ^ q • K' - (H' + e ^ q • K''))
        := by module
    rw [this, h, hs, sub_self, sub_self, sub_zero]
  have hKK : K' = K'' := sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left hd)
  subst hKK
  exact ⟨add_right_cancel h, rfl⟩

end Decomp

/-! ## The bijection onto commuting skew-Hermitian pairs -/

section Bijection

variable {K : Type} [Field K] [Fintype K] {q : ℕ}
  (hq : Fintype.card K = q ^ 2) {m : ℕ} {e : K}

include hq

theorem skew_fst (e : K) (A : Matrix (Fin m) (Fin m) K) :
    fstar q (e • fstar q A - e ^ q • A) =
      -(e • fstar q A - e ^ q • A) := by
  rw [fstar_sub hq, fstar_smul hq, fstar_smul hq,
    fstar_fstar hq, pow_pow_q hq, neg_sub]

theorem skew_snd (A : Matrix (Fin m) (Fin m) K) :
    fstar q (A - fstar q A) = -(A - fstar q A) := by
  rw [fstar_sub hq, fstar_fstar hq, neg_sub]

omit hq [Fintype K] in
/-- The pair `(e • A^* - e ^ q • A, A - A^*)` commutes if and only if `A`
 is normal. -/
theorem comm_iff_normal (he : e ^ q ≠ e) (A : Matrix (Fin m) (Fin m) K) :
    (e • fstar q A - e ^ q • A) * (A - fstar q A) =
        (A - fstar q A) * (e • fstar q A - e ^ q • A) ↔
      A * fstar q A = fstar q A * A := by
  rw [← sub_eq_zero, comm_split, smul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_iff_right he

/-- For skew-Hermitian `S₁`, `S₂`:
`(θ⁻¹ • (S₁ + e • S₂))^* = θ⁻¹ • (S₁ + e ^ q • S₂)`, `θ = e - e ^ q`. -/
theorem fstar_join {S₁ S₂ : Matrix (Fin m) (Fin m) K}
    (h₁ : fstar q S₁ = -S₁) (h₂ : fstar q S₂ = -S₂) :
    fstar q ((e - e ^ q)⁻¹ • (S₁ + e • S₂)) =
      (e - e ^ q)⁻¹ • (S₁ + e ^ q • S₂) := by
  rw [fstar_smul hq, fstar_add hq, fstar_smul hq, h₁, h₂,
    inv_sub_pow_q hq]
  module

/-- `A ↦ (e • A^* - e ^ q • A, A - A^*)`, a bijection from normal matrices
onto commuting pairs of skew-Hermitian matrices. -/
def normalSkewEquiv (he : e ^ q ≠ e) :
    {X : Matrix (Fin m) (Fin m) K // X * fstar q X = fstar q X * X} ≃
      {S : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K //
        fstar q S.1 = -S.1 ∧ fstar q S.2 = -S.2 ∧
          S.1 * S.2 = S.2 * S.1} where
  toFun X := ⟨(e • fstar q X.1 - e ^ q • X.1, X.1 - fstar q X.1),
    skew_fst hq e X.1, skew_snd hq X.1, (comm_iff_normal he X.1).2 X.2⟩
  invFun S := ⟨(e - e ^ q)⁻¹ • (S.1.1 + e • S.1.2), by
    obtain ⟨⟨S₁, S₂⟩, h₁, h₂, h₁₂⟩ := S
    rw [← sub_eq_zero, fstar_join hq h₁ h₂, smul_mul_smul_comm,
      smul_mul_smul_comm, ← smul_sub, comm_join, sub_eq_zero.2 h₁₂,
      smul_zero, smul_zero]⟩
  left_inv X := by
    have hd : e - e ^ q ≠ 0 := sub_ne_zero.2 (Ne.symm he)
    apply Subtype.ext
    change (e - e ^ q)⁻¹ • ((e • fstar q X.1 - e ^ q • X.1) +
      e • (X.1 - fstar q X.1)) = X.1
    have : (e • fstar q X.1 - e ^ q • X.1) + e • (X.1 - fstar q X.1) =
        (e - e ^ q) • X.1 := by module
    rw [this, smul_smul, inv_mul_cancel₀ hd, one_smul]
  right_inv S := by
    have hd : e - e ^ q ≠ 0 := sub_ne_zero.2 (Ne.symm he)
    obtain ⟨⟨S₁, S₂⟩, h₁, h₂, h₁₂⟩ := S
    apply Subtype.ext
    change (e • fstar q ((e - e ^ q)⁻¹ • (S₁ + e • S₂)) -
        e ^ q • ((e - e ^ q)⁻¹ • (S₁ + e • S₂)),
      (e - e ^ q)⁻¹ • (S₁ + e • S₂) -
        fstar q ((e - e ^ q)⁻¹ • (S₁ + e • S₂))) = (S₁, S₂)
    rw [fstar_join hq h₁ h₂]
    have e1 : e • ((e - e ^ q)⁻¹ • (S₁ + e ^ q • S₂)) -
        e ^ q • ((e - e ^ q)⁻¹ • (S₁ + e • S₂)) =
        (e - e ^ q)⁻¹ • ((e - e ^ q) • S₁) := by module
    have e2 : (e - e ^ q)⁻¹ • (S₁ + e • S₂) -
        (e - e ^ q)⁻¹ • (S₁ + e ^ q • S₂) =
        (e - e ^ q)⁻¹ • ((e - e ^ q) • S₂) := by module
    rw [e1, e2]
    simp only [smul_smul, inv_mul_cancel₀ hd, one_smul]

end Bijection

/-! ## General-`θ` bijection and full decomposition (Lemma 25) -/

section Lemma25

/-- Some nonzero `θ : K` satisfies `θ ^ q = -θ`, e.g. `θ = e - e ^ q`. -/
theorem exists_skew_scalar {K : Type} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q ^ 2) : ∃ θ : K, θ ≠ 0 ∧ θ ^ q = -θ := by
  obtain ⟨e, he⟩ := exists_pow_ne_self hq
  refine ⟨e - e ^ q, sub_ne_zero.2 (Ne.symm he), ?_⟩
  rw [sub_pow_q' hq, pow_pow_q hq, neg_sub]

/-- In characteristic `2`, `θ = 1` satisfies `θ ≠ 0` and `θ ^ q = -θ`. -/
theorem one_skew_of_ringChar_eq_two {K : Type} [Field K] (q : ℕ)
    (hp : ringChar K = 2) : (1 : K) ≠ 0 ∧ (1 : K) ^ q = -(1 : K) := by
  refine ⟨one_ne_zero, ?_⟩
  have h2 : (2 : K) = 0 := by
    have : CharP K 2 := ringChar.of_eq hp
    exact_mod_cast CharP.cast_eq_zero K 2
  rw [one_pow, eq_neg_iff_add_eq_zero, one_add_one_eq_two]
  exact h2

/-- Explicit unique Hermitian decomposition `A = H + e • K'` with commutator
formula `A A^* - A^* A = (e ^ q - e) • (H K' - K' H)`. -/
theorem herm_decomp_explicit {K : Type} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q ^ 2) {m : ℕ} {e : K} (he : e ^ q ≠ e)
    (A : Matrix (Fin m) (Fin m) K) :
    let K' := (e - e ^ q)⁻¹ • (A - fstar q A)
    let H := A - e • K'
    fstar q H = H ∧ fstar q K' = K' ∧ A = H + e • K' ∧
    (∀ H' K'' : Matrix (Fin m) (Fin m) K,
      fstar q H' = H' → fstar q K'' = K'' → A = H' + e • K'' →
      H' = H ∧ K'' = K') ∧
    A * fstar q A - fstar q A * A = (e ^ q - e) • (H * K' - K' * H) := by
  intro K' H
  have hd : e - e ^ q ≠ 0 := sub_ne_zero.2 (Ne.symm he)
  have hdK : (e - e ^ q) • K' = A - fstar q A := by
    show (e - e ^ q) • ((e - e ^ q)⁻¹ • (A - fstar q A)) = A - fstar q A
    rw [smul_smul, mul_inv_cancel₀ hd, one_smul]
  have hKs : fstar q K' = K' := by
    show fstar q ((e - e ^ q)⁻¹ • (A - fstar q A)) = (e - e ^ q)⁻¹ • (A - fstar q A)
    rw [fstar_smul hq, fstar_sub hq, fstar_fstar hq,
      inv_sub_pow_q hq, neg_smul, ← smul_neg, neg_sub]
  have hAs : fstar q A = A - (e - e ^ q) • K' := by
    rw [hdK, sub_sub_cancel]
  have hHs : fstar q H = H := by
    show fstar q (A - e • K') = A - e • K'
    rw [fstar_sub hq, fstar_smul hq, hKs, hAs]
    module
  have hA : A = H + e • K' := by
    show A = (A - e • K') + e • K'
    abel
  refine ⟨hHs, hKs, hA, ?_, ?_⟩
  · intro H' K'' hH' hK'' hA'
    exact herm_decomp_unique hq he hH' hK'' hHs hKs (hA'.symm.trans hA)
  · have hcomm := normal_comm_herm hq e hHs hKs
    rwa [← hA] at hcomm

/-- For any nonzero `θ : K` with `θ ^ q = -θ`, `(H, K') ↦ (θ • H, θ • K')`
bijects commuting Hermitian pairs onto commuting skew-Hermitian pairs. -/
theorem smul_bijOn_skew {K : Type} [Field K] [Fintype K] {q : ℕ}
    (hq : Fintype.card K = q ^ 2) {m : ℕ} {θ : K}
    (hθ0 : θ ≠ 0) (hθ : θ ^ q = -θ) :
    Set.BijOn
      (fun HK : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K =>
        (θ • HK.1, θ • HK.2))
      {HK : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K |
        fstar q HK.1 = HK.1 ∧ fstar q HK.2 = HK.2 ∧ HK.1 * HK.2 = HK.2 * HK.1}
      {S : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K |
        fstar q S.1 = -S.1 ∧ fstar q S.2 = -S.2 ∧ S.1 * S.2 = S.2 * S.1} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨H, K'⟩ ⟨hH, hK', hcomm⟩
    refine ⟨?_, ?_, ?_⟩
    · change fstar q (θ • H) = -(θ • H)
      rw [fstar_smul hq, hθ, hH, neg_smul]
    · change fstar q (θ • K') = -(θ • K')
      rw [fstar_smul hq, hθ, hK', neg_smul]
    · change (θ • H) * (θ • K') = (θ • K') * (θ • H)
      rw [smul_mul_smul_comm, smul_mul_smul_comm, hcomm]
  · rintro ⟨H₁, K₁⟩ _ ⟨H₂, K₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    have hinj : ∀ {A B : Matrix (Fin m) (Fin m) K}, θ • A = θ • B → A = B := by
      intro A B hAB
      have h' := congrArg (fun M => θ⁻¹ • M) hAB
      simpa only [smul_smul, inv_mul_cancel₀ hθ0, one_smul] using h'
    exact Prod.ext (hinj h.1) (hinj h.2)
  · rintro ⟨S₁, S₂⟩ ⟨hS₁, hS₂, hcomm⟩
    have hθinv : (θ⁻¹) ^ q = -(θ⁻¹) := by rw [inv_pow, hθ, inv_neg]
    refine ⟨(θ⁻¹ • S₁, θ⁻¹ • S₂), ⟨?_, ?_, ?_⟩, ?_⟩
    · change fstar q (θ⁻¹ • S₁) = θ⁻¹ • S₁
      rw [fstar_smul hq, hθinv, hS₁, neg_smul, smul_neg, neg_neg]
    · change fstar q (θ⁻¹ • S₂) = θ⁻¹ • S₂
      rw [fstar_smul hq, hθinv, hS₂, neg_smul, smul_neg, neg_neg]
    · change (θ⁻¹ • S₁) * (θ⁻¹ • S₂) = (θ⁻¹ • S₂) * (θ⁻¹ • S₁)
      rw [smul_mul_smul_comm, smul_mul_smul_comm, hcomm]
    · change (θ • (θ⁻¹ • S₁), θ • (θ⁻¹ • S₂)) = (S₁, S₂)
      simp only [smul_smul, mul_inv_cancel₀ hθ0, one_smul]

end Lemma25

/-! ## The count -/

/-- Lemma (Hermitian decomposition and `u_m(q)` bijection): over a field
with `q ^ 2` elements, the number of `m × m` matrices `X` with
`X X^* = X^* X` equals the number of commuting pairs `(S₁, S₂)` with
`S₁^* = -S₁` and `S₂^* = -S₂`, in every characteristic. -/
theorem card_normal_eq_card_skew (K : Type) [Field K] [Fintype K]
    [DecidableEq K] (q : ℕ) (hq : Fintype.card K = q ^ 2) (m : ℕ) :
    Fintype.card
        {X : Matrix (Fin m) (Fin m) K // X * fstar q X = fstar q X * X} =
      Fintype.card
        {S : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K //
          fstar q S.1 = -S.1 ∧ fstar q S.2 = -S.2 ∧ S.1 * S.2 = S.2 * S.1} := by
  obtain ⟨e, he⟩ := exists_pow_ne_self hq
  exact Fintype.card_congr (normalSkewEquiv hq he)

end WeylTransferFiniteFields.Proofs.Herm
