/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Trace
public import WeylTransferFiniteFields.FormClasses

@[expose] public section

/-!
# `GL`-equivariant `p`-cycle kernel reduction and form-class transfer (Proposition 21)

Packages the internal matrix-level structure, model-fibre, and form-class
theorems (`Trace`, `Structure`, `Model`, `Star`, `SigmaTransfer`, `Forms`,
`FormClasses`) into the compared statement of Proposition 21 (`weyl_canonical_reduction`),
instantiating the existentially quantified operator `L` in positive dimension via the
explicit operator `LP p M` defined in `Algebra.lean`:

1. Every `n × n` Weyl pair `P * Q - Q * P = 1` over a finite field `F` of
   characteristic `p = ringChar F` forces `p ∣ n`.
2. For every `m : ℕ`, there exists a `GL`-equivariant operator `L P Q`
   (intertwined by every `GL`-isomorphism) with `L P Q ^ p = L P Q` such that
   restriction of `(P ^ p, Q ^ p)` (and the form `H` in every involutive form
   setting `σ`, covering both symmetric bilinear `σ = id` and Hermitian
   `σ(x) = x ^ q`) to `W = ker (L P Q)` induces a bijection on isomorphism
   classes from dimension `p * m` Weyl objects to dimension `m` commuting
   objects, and restriction induces a group isomorphism `Aut(V) ≃* Aut(W)`.
3. Under this restriction:
   * in the Hermitian setting (`|F| = q ^ 2`), every nondegenerate Hermitian
     form is isometric to the standard Hermitian dot product;
   * in the symmetric setting with `p` odd, `H` is isometric to the dot product
     iff `H_W` is isometric to `δ • 1`, where
     `δ = ∏_{i = 0}^{p - 1} (-1) ^ i * i! ≠ 0`;
   * in the symmetric setting with `p = 2`, `H` is isometric to the dot product
     iff `H_W` is isometric to the dot product, and `H` is alternating iff
     `H_W` is alternating.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix Finset

/-! ## The twist constant `δ = ∏_{i < p} (-1) ^ i * i!` -/

section Delta

theorem st_id_rect {F : Type} [Field F] {α β : Type*} (A : Matrix α β F) :
    st (RingHom.id F) A = Aᵀ := by
  ext i j; rfl

theorem intw_units_inv {F : Type} [Field F] {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α F} {g : GL α F} (h : B * g.val = g.val * A) :
    A * g⁻¹.val = g⁻¹.val * B := by
  calc A * g⁻¹.val = (g⁻¹.val * g.val) * A * g⁻¹.val := by rw [Units.inv_mul, Matrix.one_mul]
    _ = g⁻¹.val * (g.val * A) * g⁻¹.val := by rw [Matrix.mul_assoc g⁻¹.val]
    _ = g⁻¹.val * (B * g.val) * g⁻¹.val := by rw [← h]
    _ = g⁻¹.val * (B * (g.val * g⁻¹.val)) := by rw [Matrix.mul_assoc g⁻¹.val, Matrix.mul_assoc B]
    _ = g⁻¹.val * B := by rw [Units.mul_inv, Matrix.mul_one]

theorem prod_neg_succ_eq_factorial {F : Type} [Field F] (n : ℕ) :
    (∏ i ∈ Finset.range n, (-((i + 1 : ℕ) : F))) =
      (-1 : F) ^ n * (Nat.factorial n : F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

theorem prod_neg_one_pow_factorial_eq_deltaT (F : Type) [Field F] (p : ℕ) :
    (∏ i ∈ Finset.range p, (-1 : F) ^ i * (Nat.factorial i : F)) = deltaT F p := by
  unfold deltaT
  rw [Fin.prod_univ_eq_prod_range
    (fun j => ∏ i ∈ Finset.range j, (-((i + 1 : ℕ) : F))) p]
  exact Finset.prod_congr rfl fun j _ => (prod_neg_succ_eq_factorial j).symm

theorem good_id_delta_iff {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {δ : F} (hδ : δ ≠ 0) (k : Matrix (Fin m) (Fin m) F) :
    Good (RingHom.id F) (δ • k) ↔
      ∃ h : GL (Fin m) F, h.valᵀ * (δ • (1 : Matrix (Fin m) (Fin m) F)) * h.val = k := by
  constructor
  · rintro ⟨g, hg⟩
    let h : GL (Fin m) F :=
      ⟨δ⁻¹ • g.val, δ • g⁻¹.val,
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hδ, Units.mul_inv, one_smul],
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hδ, Units.inv_mul, one_smul]⟩
    refine ⟨h, ?_⟩
    change (δ⁻¹ • g.val)ᵀ * (δ • (1 : Matrix (Fin m) (Fin m) F)) * (δ⁻¹ • g.val) = k
    rw [Matrix.transpose_smul, smul_mul_smul_comm, inv_mul_cancel₀ hδ, Matrix.mul_one,
      one_smul, Matrix.mul_smul, ← st_id, hg, smul_smul, inv_mul_cancel₀ hδ, one_smul]
  · rintro ⟨h, hh⟩
    let g : GL (Fin m) F :=
      ⟨δ • h.val, δ⁻¹ • h⁻¹.val,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hδ, Units.mul_inv, one_smul],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hδ, Units.inv_mul, one_smul]⟩
    refine ⟨g, ?_⟩
    change st (RingHom.id F) (δ • h.val) * (δ • h.val) = δ • k
    rw [st_id, Matrix.transpose_smul, smul_mul_smul_comm]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at hh
    rw [← hh, smul_smul]

end Delta

/-! ## Reindexing permutation matrices `permE` and `permEinv` -/

section Perm

variable {F : Type} [Field F] {α β : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- Permutation matrix `β × α` representing `e : α ≃ β`. -/
def permE (e : α ≃ β) : Matrix β α F :=
  Matrix.of fun x j => if x = e j then 1 else 0

/-- Inverse permutation matrix `α × β` representing `e.symm : β ≃ α`. -/
def permEinv (e : α ≃ β) : Matrix α β F :=
  Matrix.of fun j x => if e j = x then 1 else 0

theorem permE_mul_permEinv (e : α ≃ β) :
    (permE (F := F) e) * permEinv (F := F) e = 1 := by
  ext x y
  simp only [Matrix.mul_apply, permE, permEinv, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm x)]
  · simp
  · intro j _ hj
    have hne : x ≠ e j := fun h => hj (by rw [h, e.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permEinv_mul_permE (e : α ≃ β) :
    (permEinv (F := F) e) * permE (F := F) e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, permE, permEinv, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e i)]
  · simp [e.injective.eq_iff]
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem st_permE (σ : F →+* F) (e : α ≃ β) :
    st σ (permE (F := F) e) = permEinv (F := F) e := by
  ext j x
  simp only [st_apply, permE, permEinv, Matrix.of_apply]
  by_cases h : e j = x
  · subst h; simp
  · have h' : x ≠ e j := Ne.symm h
    simp [h, h']

theorem st_permEinv (σ : F →+* F) (e : α ≃ β) :
    st σ (permEinv (F := F) e) = permE (F := F) e := by
  ext x j
  simp only [st_apply, permE, permEinv, Matrix.of_apply]
  by_cases h : x = e j
  · subst h; simp
  · have h' : e j ≠ x := Ne.symm h
    simp [h, h']

omit [DecidableEq α] [Fintype β] in
theorem permE_mulVec (e : α ≃ β) (v : α → F) :
    permE (F := F) e *ᵥ v = v ∘ e.symm := by
  ext x
  simp only [Matrix.mulVec, dotProduct, permE, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (e.symm x)]
  · simp
  · intro j _ hj
    have hne : x ≠ e j := fun h => hj (by rw [h, e.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype α] [DecidableEq α] in
theorem permEinv_mulVec (e : α ≃ β) (f : β → F) :
    permEinv (F := F) e *ᵥ f = fun i => f (e i) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, permEinv, Matrix.of_apply]
  rw [Finset.sum_eq_single (e i)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permE_conj_mulVec (e : α ≃ β) (A : Matrix β β F) (v : α → F) :
    (permEinv (F := F) e * A * permE (F := F) e) *ᵥ v =
      fun i => (A *ᵥ (v ∘ e.symm)) (e i) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, permE_mulVec, permEinv_mulVec]

theorem permE_conj_eq_submatrix (e : α ≃ β) (A : Matrix α α F) :
    permE (F := F) e * A * permEinv (F := F) e = A.submatrix e.symm e.symm := by
  ext x y
  simp only [Matrix.mul_apply, permE, permEinv, Matrix.of_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (e.symm y)]
  · rw [show (if e (e.symm y) = y then (1 : F) else 0) = 1 by simp, mul_one]
    rw [Finset.sum_eq_single (e.symm x)]
    · simp
    · intro i _ hi
      have hne : x ≠ e i := fun h => hi (by rw [h, e.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    have hne : e j ≠ y := fun h => hj (by rw [← h, e.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permEinv_conj_eq_submatrix (e : α ≃ β) (B : Matrix β β F) :
    permEinv (F := F) e * B * permE (F := F) e = B.submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, permE, permEinv, Matrix.of_apply, Matrix.submatrix_apply]
  rw [Finset.sum_eq_single (e j)]
  · rw [show (if e j = e j then (1 : F) else 0) = 1 by simp, mul_one]
    rw [Finset.sum_eq_single (e i)]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem det_permE_conj (e : α ≃ β) (A : Matrix α α F) :
    (permE (F := F) e * A * permEinv (F := F) e).det = A.det := by
  rw [permE_conj_eq_submatrix, det_submatrix_equiv_self]

theorem det_permEinv_conj (e : α ≃ β) (B : Matrix β β F) :
    (permEinv (F := F) e * B * permE (F := F) e).det = B.det := by
  rw [permEinv_conj_eq_submatrix, det_submatrix_equiv_self]

end Perm

/-! ## Connecting arbitrary frames of `ker L` to the model pair -/

section FrameModel

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {p : ℕ} [hp : Fact p.Prime] [CharP F p] {m : ℕ}

omit [Fintype F] [DecidableEq F] [CharP F p] in
theorem frameMap_fin0 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (X : Matrix α α F) (φ : Matrix α β F) (r : α) (j : β) :
    WData.frameMap (p := p) X φ r (fin0 p, j) = φ r j := by
  simp [WData.frameMap, fin0]

omit [Fintype F] [DecidableEq F] [CharP F p] in
theorem topLeft_st_frameMap_mul {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ : F →+* F)
    (X H : Matrix α α F) (φ : Matrix α β F) :
    topLeft p (st σ (WData.frameMap (p := p) X φ) * H * WData.frameMap (p := p) X φ) =
      st σ φ * H * φ := by
  ext a b
  simp only [topLeft, Matrix.of_apply, Matrix.mul_apply, st_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [frameMap_fin0]
  · rw [frameMap_fin0]

omit [Fintype F] [DecidableEq F] [CharP F p] in
theorem topLeft_liftHom {β : Type*} [Fintype β] [DecidableEq β] (A : Matrix β β F) :
    topLeft p (liftHom F p β A) = A := by
  ext i j
  simp [topLeft, liftHom_apply]

/-- Given any Weyl pair `(P, Q)` on `Fin (p * m)` and any frame `φ` of
`ker (LP p M P Q)` restricting `(P ^ p, Q ^ p)` to `(C, D)`, the associated
`frameMap` matrix `Φ` is invertible, conjugates `(P, Q)` to `(Pt C D, Qt C D)`,
and agrees with `φ` on block `0`. -/
theorem frame_gives_model (hm : 0 < m) {M : ℕ}
    (hMn : ∀ x : Matrix (Fin (p * m)) (Fin (p * m)) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M)
    {P Q : Matrix (Fin (p * m)) (Fin (p * m)) F} (hPQ : P * Q - Q * P = 1)
    {φ : Matrix (Fin (p * m)) (Fin m) F}
    (hφ : Function.Injective φ.mulVec)
    (hker : ∀ v : Fin (p * m) → F, LP p M P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v)
    {C D : Matrix (Fin m) (Fin m) F}
    (hC : P ^ p * φ = φ * C) (hD : Q ^ p * φ = φ * D) :
    let Φ := WData.frameMap (p := p) (XP p M P) φ
    Commute C D ∧ Function.Bijective Φ.mulVec ∧
    (∃ Φinv : Matrix (Fin p × Fin m) (Fin (p * m)) F,
      Φ * Φinv = 1 ∧ Φinv * Φ = 1) ∧
    P * Φ = Φ * Pt p M C D ∧ Q * Φ = Φ * Qt p M C D ∧
    (∀ w : Fin m → F, Φ *ᵥ ins (fin0 p) w = φ *ᵥ w) := by
  intro Φ
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin (p * m)) := ⟨⟨0, Nat.mul_pos hp.out.pos hm⟩⟩
  have W := wdata_of_weyl hMn hM1 hPQ
  set X := XP p M P
  set Y := XP p M Q
  set t := tP p M (P ^ p) (Q ^ p)
  set G := GP p M (P ^ p) (Q ^ p)
  have hLφ : ∀ w : Fin m → F, (X * Y - t) *ᵥ (φ *ᵥ w) = 0 :=
    fun w => (hker (φ *ᵥ w)).2 ⟨w, rfl⟩
  have hspan : ∀ x : Fin (p * m) → F, (X * Y - t) *ᵥ x = 0 → ∃ w : Fin m → F, φ *ᵥ w = x :=
    fun x hx => (hker x).1 hx
  have hCQ : Commute (P ^ p) Q := commute_pow_char_left P Q hPQ
  have hPD : Commute P (Q ^ p) := commute_pow_char_right P Q hPQ
  have hCD_big : Commute (P ^ p) (Q ^ p) := hCQ.pow_right p
  have hCX : Commute (P ^ p) X :=
    ((Commute.refl P).pow_left p).sub_right (comm_aP (Commute.refl (P ^ p))).symm
  have hDX : Commute (Q ^ p) X := hPD.symm.sub_right (comm_aP hCD_big).symm
  have hCD : Commute C D := by
    apply cancel_left_of_injective hφ
    show φ * (C * D) = φ * (D * C)
    rw [← Matrix.mul_assoc, ← hC, Matrix.mul_assoc, ← hD, ← Matrix.mul_assoc, hCD_big.eq,
      Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hD, Matrix.mul_assoc]
  have hbij : Function.Bijective Φ.mulVec :=
    ⟨W.frameMap_injective hLφ hφ, W.frameMap_surjective hspan⟩
  have hinv : ∃ Φinv : Matrix (Fin p × Fin m) (Fin (p * m)) F,
      Φ * Φinv = 1 ∧ Φinv * Φ = 1 := by
    let e : Fin (p * m) ≃ Fin p × Fin m := finProdFinEquiv.symm
    have hE_inj : Function.Injective (permE (F := F) e).mulVec := by
      intro v w hvw
      have h1 := congrArg (permEinv (F := F) e).mulVec hvw
      simpa only [mulVec_mulVec, permEinv_mul_permE, one_mulVec] using h1
    have hΦE_inj : Function.Injective (Φ * permE (F := F) e).mulVec := by
      intro v w hvw
      rw [← mulVec_mulVec, ← mulVec_mulVec] at hvw
      exact hE_inj (hbij.1 hvw)
    obtain ⟨u, hu⟩ := mulVec_injective_iff_isUnit.1 hΦE_inj
    refine ⟨permE (F := F) e * u⁻¹.val, ?_, ?_⟩
    · rw [← Matrix.mul_assoc, ← hu, Units.mul_inv]
    · calc (permE (F := F) e * u⁻¹.val) * Φ
          = permE (F := F) e * u⁻¹.val *
              (Φ * (permE (F := F) e * permEinv (F := F) e)) := by
            rw [permE_mul_permEinv, Matrix.mul_one]
        _ = permE (F := F) e * (u⁻¹.val * u.val) *
              permEinv (F := F) e := by
            rw [hu]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Units.inv_mul, Matrix.mul_one, permE_mul_permEinv]
  have iC : Intw φ (P ^ p) C := hC
  have iD : Intw φ (Q ^ p) D := hD
  have ia := iC.aP p M
  have ib := iD.aP p M
  have iu := iC.uP p M
  have it := iC.tP p M iD
  have iG := iC.GP p M iD
  unfold Intw at ia ib iu it iG
  have haX : Commute (aP p M (P ^ p)) X := comm_aP hCX
  have hbX : Commute (aP p M (Q ^ p)) X := comm_aP hDX
  have hPX : P = X + aP p M (P ^ p) := (sub_add_cancel P _).symm
  have hQY : Q = Y + aP p M (Q ^ p) := (sub_add_cancel Q _).symm
  have hXp : X ^ p = uP p M (P ^ p) := XP_pow_char hMn hM1
  have hlift : ∀ (A : Matrix (Fin (p * m)) (Fin (p * m)) F) (A' : Matrix (Fin m) (Fin m) F),
      A * φ = φ * A' → ∀ (k : Fin p) w,
      X ^ k.val *ᵥ (A *ᵥ (φ *ᵥ w)) = X ^ k.val *ᵥ (φ *ᵥ (A' *ᵥ w)) := by
    intro A A' hA k w
    rw [mulVec_mulVec (M := A), hA, ← mulVec_mulVec]
  have hcomm : ∀ (A : Matrix (Fin (p * m)) (Fin (p * m)) F), Commute A X → ∀ (k : ℕ) v,
      A *ᵥ (X ^ k *ᵥ v) = X ^ k *ᵥ (A *ᵥ v) := by
    intro A hA k v
    rw [mulVec_mulVec, (hA.pow_right k).eq, ← mulVec_mulVec]
  refine ⟨hCD, hbij, hinv, ?_, ?_, ?_⟩
  · apply ext_ins
    intro k w
    have L1 : (P * Φ) *ᵥ ins k w =
        X ^ (k.val + 1) *ᵥ (φ *ᵥ w) + X ^ k.val *ᵥ (φ *ᵥ (aP p M C *ᵥ w)) := by
      rw [← mulVec_mulVec, WData.frameMap_ins]
      change P *ᵥ (X ^ k.val *ᵥ (φ *ᵥ w)) = _
      rw [hPX, add_mulVec, mulVec_mulVec (M := X), ← pow_succ', hcomm _ haX, hlift _ _ ia]
    have L2 : (Φ * Pt p M C D) *ᵥ ins k w =
        Φ *ᵥ (Xt p (uP p M C) *ᵥ ins k w) + X ^ k.val *ᵥ (φ *ᵥ (aP p M C *ᵥ w)) := by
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
        Y *ᵥ (X ^ k.val *ᵥ (φ *ᵥ w)) + X ^ k.val *ᵥ (φ *ᵥ (aP p M D *ᵥ w)) := by
      rw [← mulVec_mulVec, WData.frameMap_ins, hQY, add_mulVec, hcomm _ hbX, hlift _ _ ib]
    have L2 : (Φ * Qt p M C D) *ᵥ ins k w =
        Φ *ᵥ (Yt p (tP p M C D) (GP p M C D) *ᵥ ins k w) +
          X ^ k.val *ᵥ (φ *ᵥ (aP p M D *ᵥ w)) := by
      rw [← mulVec_mulVec, Qt, add_mulVec, mulVec_add, liftHom_ins, WData.frameMap_ins]
    rw [L1, L2]
    congr 1
    by_cases hk : k.val = 0
    · rw [Yt_ins_zero _ _ hk (k := ⟨p - 1, by have := hp.out.pos; omega⟩)
        (by simp; have := hp.out.pos; omega), WData.frameMap_ins, hk, pow_zero, one_mulVec,
        W.Y_ker (hLφ w), mulVec_mulVec (M := G), iG, ← mulVec_mulVec]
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
        W.Y_ker (hLφ w), mulVec_mulVec (M := X ^ (j + 1)), hXjp, ← mulVec_mulVec (M := X ^ j),
        mulVec_mulVec (M := X ^ p), W.huG, mulVec_mulVec (M := t), it, ← mulVec_mulVec]
      simp only [sub_mulVec, mulVec_sub, smul_mulVec, one_mulVec, mulVec_smul]
      rfl
  · intro w
    rw [WData.frameMap_ins, fin0, pow_zero, one_mulVec]

omit [Fintype F] [DecidableEq F] hp [CharP F p] in
theorem good_iff_congr_frame {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ : F →+* F) (e : α ≃ β)
    {Φ : Matrix α β F} {Φinv : Matrix β α F}
    (h1 : Φ * Φinv = 1) (h2 : Φinv * Φ = 1) (H : Matrix α α F) :
    Good σ H ↔ Good σ (st σ Φ * H * Φ) := by
  constructor
  · rintro ⟨g, rfl⟩
    let g' : GL β F :=
      ⟨permE (F := F) e * g.val * Φ, Φinv * g⁻¹.val * permEinv (F := F) e,
        by
          calc (permE (F := F) e * g.val * Φ) * (Φinv * g⁻¹.val * permEinv (F := F) e)
              = permE (F := F) e * g.val * (Φ * Φinv) * g⁻¹.val * permEinv (F := F) e := by
                  simp only [Matrix.mul_assoc]
            _ = permE (F := F) e * (g.val * g⁻¹.val) * permEinv (F := F) e := by
                  rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, permE_mul_permEinv],
        by
          calc (Φinv * g⁻¹.val * permEinv (F := F) e) * (permE (F := F) e * g.val * Φ)
              = Φinv * g⁻¹.val * (permEinv (F := F) e * permE (F := F) e) * g.val * Φ := by
                  simp only [Matrix.mul_assoc]
            _ = Φinv * (g⁻¹.val * g.val) * Φ := by
                  rw [permEinv_mul_permE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, h2]⟩
    refine ⟨g', ?_⟩
    change st σ (permE (F := F) e * g.val * Φ) * (permE (F := F) e * g.val * Φ) =
      st σ Φ * (st σ g.val * g.val) * Φ
    rw [st_mul, st_mul, st_permE]
    calc st σ Φ * (st σ g.val * permEinv (F := F) e) * (permE (F := F) e * g.val * Φ)
        = st σ Φ * st σ g.val * (permEinv (F := F) e * permE (F := F) e) * g.val * Φ := by
            simp only [Matrix.mul_assoc]
      _ = st σ Φ * (st σ g.val * g.val) * Φ := by
            rw [permEinv_mul_permE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  · rintro ⟨g', hg'⟩
    let g : GL α F :=
      ⟨permEinv (F := F) e * g'.val * Φinv, Φ * g'⁻¹.val * permE (F := F) e,
        by
          calc (permEinv (F := F) e * g'.val * Φinv) * (Φ * g'⁻¹.val * permE (F := F) e)
              = permEinv (F := F) e * g'.val * (Φinv * Φ) * g'⁻¹.val * permE (F := F) e := by
                  simp only [Matrix.mul_assoc]
            _ = permEinv (F := F) e * (g'.val * g'⁻¹.val) * permE (F := F) e := by
                  rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, permEinv_mul_permE],
        by
          calc (Φ * g'⁻¹.val * permE (F := F) e) * (permEinv (F := F) e * g'.val * Φinv)
              = Φ * g'⁻¹.val * (permE (F := F) e * permEinv (F := F) e) * g'.val * Φinv := by
                  simp only [Matrix.mul_assoc]
            _ = Φ * (g'⁻¹.val * g'.val) * Φinv := by
                  rw [permE_mul_permEinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, h1]⟩
    refine ⟨g, ?_⟩
    change st σ (permEinv (F := F) e * g'.val * Φinv) *
      (permEinv (F := F) e * g'.val * Φinv) = H
    rw [st_mul, st_mul, st_permEinv]
    calc st σ Φinv * (st σ g'.val * permE (F := F) e) *
          (permEinv (F := F) e * g'.val * Φinv)
        = st σ Φinv * (st σ g'.val * (permE (F := F) e * permEinv (F := F) e) * g'.val) *
            Φinv := by simp only [Matrix.mul_assoc]
      _ = st σ Φinv * (st σ g'.val * g'.val) * Φinv := by
            rw [permE_mul_permEinv, Matrix.mul_one]
      _ = (st σ Φinv * st σ Φ) * H * (Φ * Φinv) := by
            rw [hg']; simp only [Matrix.mul_assoc]
      _ = st σ (Φ * Φinv) * H * (Φ * Φinv) := by rw [st_mul]
      _ = H := by rw [h1, st_one, Matrix.one_mul, Matrix.mul_one]

omit [Fintype F] [DecidableEq F] hp [CharP F p] in
theorem det_congr_frame_ne_zero {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (σ : F →+* F) (e : α ≃ β)
    {Φ : Matrix α β F} {Φinv : Matrix β α F}
    (h1 : Φ * Φinv = 1) {H : Matrix α α F} (hH : H.det ≠ 0) :
    (st σ Φ * H * Φ).det ≠ 0 := by
  have hΦE_mul : (Φ * permE (F := F) e) * (permEinv (F := F) e * Φinv) = 1 := by
    calc (Φ * permE (F := F) e) * (permEinv (F := F) e * Φinv)
        = Φ * (permE (F := F) e * permEinv (F := F) e) * Φinv := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [permE_mul_permEinv, Matrix.mul_one, h1]
  have hdet_mul := congrArg Matrix.det hΦE_mul
  rw [det_mul, det_one] at hdet_mul
  have hdetΦE : (Φ * permE (F := F) e).det ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hdet_mul
    exact zero_ne_one hdet_mul
  have hrew : st σ Φ * H * Φ =
      permE (F := F) e * (st σ (Φ * permE (F := F) e) * H * (Φ * permE (F := F) e)) *
        permEinv (F := F) e := by
    rw [st_mul, st_permE]
    calc st σ Φ * H * Φ
        = (permE (F := F) e * permEinv (F := F) e) * st σ Φ * H *
            (Φ * (permE (F := F) e * permEinv (F := F) e)) := by
            rw [permE_mul_permEinv, Matrix.one_mul, Matrix.mul_one]
      _ = permE (F := F) e * (permEinv (F := F) e * st σ Φ * H * (Φ * permE (F := F) e)) *
            permEinv (F := F) e := by simp only [Matrix.mul_assoc]
  rw [hrew, det_permE_conj, det_mul, det_mul, det_st]
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero σ).2 hdetΦE) hH) hdetΦE

omit [Fintype F] [DecidableEq F] in
/-- Any `σ`-Hermitian solution of `H_model * Qt C D = (Pt C D)^* * H_model`
factors uniquely as `Jm p (st σ (tP C D)) * liftHom (topLeft p H_model)`. -/
theorem model_form_factor (σ : F →+* F) (hσ : ∀ x, σ (σ x) = x) (hm : 0 < m)
    {M : ℕ} (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M) {C D : Matrix (Fin m) (Fin m) F} (hCD : Commute C D)
    {H_model : Matrix (Fin p × Fin m) (Fin p × Fin m) F}
    (hs : st σ H_model = H_model)
    (hQ : H_model * Qt p M C D = st σ (Pt p M C D) * H_model) :
    H_model = Jm p (st σ (tP p M C D)) * liftHom F p (Fin m) (topLeft p H_model) ∧
    st σ D * topLeft p H_model = topLeft p H_model * C ∧
    st σ C * topLeft p H_model = topLeft p H_model * D := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hJ : IsUnit (Jm p (st σ (tP p M C D))) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Jm, det_bdiag]
    refine prod_ne_zero_iff.2 fun k _ => det_gP_ne_zero (p := p) ?_ k.2
    exact st_isNilpotent σ ⟨_, tP_pow hMb hCD⟩
  set J := Jm p (st σ (tP p M C D))
  have hDC : Commute (st σ D) (st σ C) := st_commute σ hCD.symm
  have hP : st σ (Qt p M C D) * H_model = H_model * Pt p M C D := by
    have h' := congrArg (st σ) hQ
    rw [st_mul, st_mul, st_st σ hσ, hs] at h'
    exact h'
  set u := hJ.unit
  have hu : u.val = J := hJ.unit_spec
  set K := u⁻¹.val * H_model
  have hJK : J * K = H_model := by rw [← hu]; simp [K]
  have hP' : Pt p M (st σ D) (st σ C) * K = K * Pt p M C D := by
    have e : J * Pt p M (st σ D) (st σ C) = st σ (Qt p M C D) * J := J_Pt σ hMb hCD
    rw [← hu] at e
    calc Pt p M (st σ D) (st σ C) * K
        = u⁻¹.val * (u.val * Pt p M (st σ D) (st σ C)) * u⁻¹.val * H_model := by
            simp [K, Matrix.mul_assoc]
      _ = u⁻¹.val * (st σ (Qt p M C D) * H_model) := by rw [e]; simp [Matrix.mul_assoc]
      _ = K * Pt p M C D := by rw [hP]; simp [K, Matrix.mul_assoc]
  have hQ' : Qt p M (st σ D) (st σ C) * K = K * Qt p M C D := by
    have e : J * Qt p M (st σ D) (st σ C) = st σ (Pt p M C D) * J := J_Qt σ hMb hCD
    rw [← hu] at e
    calc Qt p M (st σ D) (st σ C) * K
        = u⁻¹.val * (u.val * Qt p M (st σ D) (st σ C)) * u⁻¹.val * H_model := by
            simp [K, Matrix.mul_assoc]
      _ = u⁻¹.val * (st σ (Pt p M C D) * H_model) := by rw [e]; simp [Matrix.mul_assoc]
      _ = K * Qt p M C D := by rw [← hQ]; simp [K, Matrix.mul_assoc]
  obtain ⟨hK, r1, r2⟩ := model_fiber hMb hM1 hDC hCD K hP' hQ'
  set k := topLeft p K
  have hH_eq : H_model = J * liftHom F p (Fin m) k := by rw [← hK, hJK]
  have hk_eq : topLeft p H_model = k := by
    ext a b
    have h1 := congrFun (congrFun hH_eq (fin0 p, a)) (fin0 p, b)
    rw [J_lift_eq, bdiag_apply_same] at h1
    simpa [topLeft, fin0] using h1
  rw [hk_eq]
  exact ⟨hH_eq, r1, r2⟩

omit [Fintype F] [DecidableEq F] hp [CharP F p] in
theorem liftHom_st_mul_Jm (σ : F →+* F) (M : ℕ)
    {C₁ D₁ C₂ D₂ h : Matrix (Fin m) (Fin m) F}
    (hC : C₂ * h = h * C₁) (hD : D₂ * h = h * D₁) :
    liftHom F p (Fin m) (st σ h) * Jm p (st σ (tP p M C₂ D₂)) =
      Jm p (st σ (tP p M C₁ D₁)) * liftHom F p (Fin m) (st σ h) := by
  have it : tP p M C₂ D₂ * h = h * tP p M C₁ D₁ :=
    Intw.tP p M (hC : Intw h C₂ C₁) (hD : Intw h D₂ D₁)
  have ist : st σ h * st σ (tP p M C₂ D₂) = st σ (tP p M C₁ D₁) * st σ h := by
    rw [← st_mul, ← st_mul, it]
  have hgP : ∀ j : ℕ,
      st σ h * gP (st σ (tP p M C₂ D₂)) j = gP (st σ (tP p M C₁ D₁)) j * st σ h := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      set s₂ := st σ (tP p M C₂ D₂)
      set s₁ := st σ (tP p M C₁ D₁)
      calc st σ h * gP s₂ (j + 1)
          = (st σ h * gP s₂ j) * (s₂ - ((j + 1 : ℕ) : F) • 1) := by
              rw [gP_succ, Matrix.mul_assoc]
        _ = gP s₁ j * (st σ h * s₂ - ((j + 1 : ℕ) : F) • st σ h) := by
              rw [ih, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
        _ = gP s₁ j * ((s₁ - ((j + 1 : ℕ) : F) • 1) * st σ h) := by
              rw [ist, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
        _ = gP s₁ (j + 1) * st σ h := by
              rw [← Matrix.mul_assoc, gP_succ]
  rw [Jm, Jm, liftHom_eq_bdiag, bdiag_mul, bdiag_mul]
  congr 1
  ext1 j
  exact hgP j.val

/-- Full form factorization for an arbitrary frame `φ` of `ker (LP p M P Q)`. -/
theorem frame_form_factor (σ : F →+* F) (hσ : ∀ x, σ (σ x) = x) (hm : 0 < m)
    {M : ℕ}
    (hMn : ∀ x : Matrix (Fin (p * m)) (Fin (p * m)) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M)
    {P Q H : Matrix (Fin (p * m)) (Fin (p * m)) F}
    (hPQ : P * Q - Q * P = 1)
    (hHs : st σ H = H) (hHdet : H.det ≠ 0) (hHQ : H * Q = st σ P * H)
    {φ : Matrix (Fin (p * m)) (Fin m) F}
    (hφ : Function.Injective φ.mulVec)
    (hker : ∀ v : Fin (p * m) → F, LP p M P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v)
    {C D : Matrix (Fin m) (Fin m) F}
    (hC : P ^ p * φ = φ * C) (hD : Q ^ p * φ = φ * D) :
    let Φ := WData.frameMap (p := p) (XP p M P) φ
    let H_W := st σ φ * H * φ
    Commute C D ∧
    st σ Φ * H * Φ = Jm p (st σ (tP p M C D)) * liftHom F p (Fin m) H_W ∧
    st σ H_W = H_W ∧ H_W.det ≠ 0 ∧ H_W * D = st σ C * H_W ∧ st σ D * H_W = H_W * C ∧
    (Good σ H ↔ Good σ (Jm p (st σ (tP p M C D)) * liftHom F p (Fin m) H_W)) := by
  intro Φ H_W
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨hCD, _, ⟨Φinv, hΦ1, hΦ2⟩, hPΦ, hQΦ, _⟩ :=
    frame_gives_model hm hMn hM1 hPQ hφ hker hC hD
  have hHm_st : st σ (st σ Φ * H * Φ) = st σ Φ * H * Φ := by
    rw [st_mul, st_mul, st_st σ hσ, hHs, Matrix.mul_assoc]
  have hHm_Q : (st σ Φ * H * Φ) * Qt p M C D = st σ (Pt p M C D) * (st σ Φ * H * Φ) := by
    calc (st σ Φ * H * Φ) * Qt p M C D
        = st σ Φ * H * (Φ * Qt p M C D) := by simp only [Matrix.mul_assoc]
      _ = st σ Φ * H * (Q * Φ) := by rw [← hQΦ]
      _ = st σ Φ * (H * Q) * Φ := by simp only [Matrix.mul_assoc]
      _ = st σ Φ * (st σ P * H) * Φ := by rw [hHQ]
      _ = (st σ Φ * st σ P) * H * Φ := by simp only [Matrix.mul_assoc]
      _ = st σ (P * Φ) * H * Φ := by rw [← st_mul]
      _ = st σ (Φ * Pt p M C D) * H * Φ := by rw [hPΦ]
      _ = st σ (Pt p M C D) * (st σ Φ * H * Φ) := by rw [st_mul]; simp only [Matrix.mul_assoc]
  obtain ⟨hfac, r1, r2⟩ := model_form_factor σ hσ hm hMb hM1 hCD hHm_st hHm_Q
  rw [topLeft_st_frameMap_mul] at hfac r1 r2
  let e : Fin (p * m) ≃ Fin p × Fin m := finProdFinEquiv.symm
  have hHm_det : (st σ Φ * H * Φ).det ≠ 0 := det_congr_frame_ne_zero σ e hΦ1 hHdet
  rw [hfac] at hHm_st hHm_det
  have hHW_st : st σ H_W = H_W := st_of_st_J_lift σ _ hHm_st
  have hHW_det : H_W.det ≠ 0 :=
    (det_J_lift_ne_zero_iff (isNilpotent_st_tP hMb hCD σ)).1 hHm_det
  have hgood : Good σ H ↔ Good σ (Jm p (st σ (tP p M C D)) * liftHom F p (Fin m) H_W) := by
    rw [← hfac]
    exact good_iff_congr_frame σ e hΦ1 hΦ2 H
  exact ⟨hCD, hfac, hHW_st, hHW_det, r2.symm, r1, hgood⟩

end FrameModel

/-! ## Positive-dimension reduction (`m > 0`) -/

section ReductionPos

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {p : ℕ} [hp : Fact p.Prime] [CharP F p] {m : ℕ}

omit [DecidableEq F] in
theorem ord_exists_frame (hm : 0 < m) {M : ℕ}
    (hMn : ∀ x : Matrix (Fin (p * m)) (Fin (p * m)) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M) {P Q : Matrix (Fin (p * m)) (Fin (p * m)) F} (hPQ : P * Q - Q * P = 1) :
    ∃ (φ : Matrix (Fin (p * m)) (Fin m) F) (C D : Matrix (Fin m) (Fin m) F),
      (Function.Injective φ.mulVec ∧
        ∀ v : Fin (p * m) → F, LP p M P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v) ∧
      C * D = D * C ∧ P ^ p * φ = φ * C ∧ Q ^ p * φ = φ * D := by
  have : Nonempty (Fin (p * m)) := ⟨⟨0, Nat.mul_pos hp.out.pos hm⟩⟩
  have W := wdata_of_weyl hMn hM1 hPQ
  set X := XP p M P
  set Y := XP p M Q
  set t := tP p M (P ^ p) (Q ^ p)
  obtain ⟨d, φ, hLφ, hφ, hspan⟩ := exists_frame (X * Y - t)
  have hd := W.card_eq_of_frame hLφ hφ hspan
  rw [Fintype.card_fin, Fintype.card_fin] at hd
  have hdm : d = m := (Nat.eq_of_mul_eq_mul_left hp.out.pos hd).symm
  subst hdm
  have hCQ : Commute (P ^ p) Q := commute_pow_char_left P Q hPQ
  have hPD : Commute P (Q ^ p) := commute_pow_char_right P Q hPQ
  have hCD : Commute (P ^ p) (Q ^ p) := hCQ.pow_right p
  have hCX : Commute (P ^ p) X :=
    ((Commute.refl P).pow_left p).sub_right (comm_aP (Commute.refl (P ^ p))).symm
  have hCY : Commute (P ^ p) Y := hCQ.sub_right (comm_aP hCD.symm).symm
  have hDX : Commute (Q ^ p) X := hPD.symm.sub_right (comm_aP hCD).symm
  have hDY : Commute (Q ^ p) Y :=
    ((Commute.refl Q).pow_left p).sub_right (comm_aP (Commute.refl (Q ^ p))).symm
  have hCL : Commute (P ^ p) (X * Y - t) :=
    (hCX.mul_right hCY).sub_right (comm_tP (Commute.refl (P ^ p)) hCD.symm).symm
  have hDL : Commute (Q ^ p) (X * Y - t) :=
    (hDX.mul_right hDY).sub_right (comm_tP hCD (Commute.refl (Q ^ p))).symm
  obtain ⟨C, hC⟩ := exists_intw hCL hLφ hspan
  obtain ⟨D, hD⟩ := exists_intw hDL hLφ hspan
  have hCD' : C * D = D * C := by
    apply cancel_left_of_injective hφ
    rw [← Matrix.mul_assoc, ← hC, Matrix.mul_assoc, ← hD, ← Matrix.mul_assoc, hCD.eq,
      Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hD, Matrix.mul_assoc]
  refine ⟨φ, C, D, ⟨hφ, fun v => ⟨hspan v, ?_⟩⟩, hCD', hC, hD⟩
  rintro ⟨w, rfl⟩
  exact hLφ w

theorem ord_iso_iff (hm : 0 < m) {M : ℕ}
    (hMn : ∀ x : Matrix (Fin (p * m)) (Fin (p * m)) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M)
    {P₁ Q₁ P₂ Q₂ : Matrix (Fin (p * m)) (Fin (p * m)) F}
    {φ₁ φ₂ : Matrix (Fin (p * m)) (Fin m) F}
    {C₁ D₁ C₂ D₂ : Matrix (Fin m) (Fin m) F}
    (hPQ₁ : P₁ * Q₁ - Q₁ * P₁ = 1) (hPQ₂ : P₂ * Q₂ - Q₂ * P₂ = 1)
    (hφ₁ : Function.Injective φ₁.mulVec)
    (hker₁ : ∀ v, LP p M P₁ Q₁ *ᵥ v = 0 ↔ ∃ w, φ₁ *ᵥ w = v)
    (hφ₂ : Function.Injective φ₂.mulVec)
    (hker₂ : ∀ v, LP p M P₂ Q₂ *ᵥ v = 0 ↔ ∃ w, φ₂ *ᵥ w = v)
    (hC₁ : P₁ ^ p * φ₁ = φ₁ * C₁) (hD₁ : Q₁ ^ p * φ₁ = φ₁ * D₁)
    (hC₂ : P₂ ^ p * φ₂ = φ₂ * C₂) (hD₂ : Q₂ ^ p * φ₂ = φ₂ * D₂) :
    (∃ g : GL (Fin (p * m)) F, P₂ * g.val = g.val * P₁ ∧ Q₂ * g.val = g.val * Q₁) ↔
      (∃ h : GL (Fin m) F, C₂ * h.val = h.val * C₁ ∧ D₂ * h.val = h.val * D₁) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set Φ₁ := WData.frameMap (p := p) (XP p M P₁) φ₁
  set Φ₂ := WData.frameMap (p := p) (XP p M P₂) φ₂
  obtain ⟨hCD₁, _, ⟨Φ₁inv, hΦ₁1, hΦ₁2⟩, hP₁Φ, hQ₁Φ, _⟩ :=
    frame_gives_model hm hMn hM1 hPQ₁ hφ₁ hker₁ hC₁ hD₁
  obtain ⟨hCD₂, _, ⟨Φ₂inv, hΦ₂1, hΦ₂2⟩, hP₂Φ, hQ₂Φ, _⟩ :=
    frame_gives_model hm hMn hM1 hPQ₂ hφ₂ hker₂ hC₂ hD₂
  have hPt₁ : Φ₁inv * P₁ * Φ₁ = Pt p M C₁ D₁ := by
    rw [Matrix.mul_assoc, hP₁Φ, ← Matrix.mul_assoc, hΦ₁2, Matrix.one_mul]
  have hQt₁ : Φ₁inv * Q₁ * Φ₁ = Qt p M C₁ D₁ := by
    rw [Matrix.mul_assoc, hQ₁Φ, ← Matrix.mul_assoc, hΦ₁2, Matrix.one_mul]
  have hPt₂ : Φ₂inv * P₂ * Φ₂ = Pt p M C₂ D₂ := by
    rw [Matrix.mul_assoc, hP₂Φ, ← Matrix.mul_assoc, hΦ₂2, Matrix.one_mul]
  have hQt₂ : Φ₂inv * Q₂ * Φ₂ = Qt p M C₂ D₂ := by
    rw [Matrix.mul_assoc, hQ₂Φ, ← Matrix.mul_assoc, hΦ₂2, Matrix.one_mul]
  constructor
  · rintro ⟨g, hPg, hQg⟩
    have hPinv : P₁ * g⁻¹.val = g⁻¹.val * P₂ := intw_units_inv hPg
    have hQinv : Q₁ * g⁻¹.val = g⁻¹.val * Q₂ := intw_units_inv hQg
    set K := Φ₂inv * g.val * Φ₁
    set K' := Φ₁inv * g⁻¹.val * Φ₂
    have hKP : Pt p M C₂ D₂ * K = K * Pt p M C₁ D₁ := by
      calc Pt p M C₂ D₂ * K = (Φ₂inv * P₂ * Φ₂) * (Φ₂inv * g.val * Φ₁) := by rw [hPt₂]
        _ = Φ₂inv * P₂ * (Φ₂ * Φ₂inv) * g.val * Φ₁ := by simp only [Matrix.mul_assoc]
        _ = Φ₂inv * (P₂ * g.val) * Φ₁ := by
            rw [hΦ₂1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Φ₂inv * g.val * (P₁ * Φ₁) := by rw [hPg]; simp only [Matrix.mul_assoc]
        _ = K * Pt p M C₁ D₁ := by rw [hP₁Φ]; simp only [K, Φ₁, Matrix.mul_assoc]
    have hKQ : Qt p M C₂ D₂ * K = K * Qt p M C₁ D₁ := by
      calc Qt p M C₂ D₂ * K = (Φ₂inv * Q₂ * Φ₂) * (Φ₂inv * g.val * Φ₁) := by rw [hQt₂]
        _ = Φ₂inv * Q₂ * (Φ₂ * Φ₂inv) * g.val * Φ₁ := by simp only [Matrix.mul_assoc]
        _ = Φ₂inv * (Q₂ * g.val) * Φ₁ := by
            rw [hΦ₂1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Φ₂inv * g.val * (Q₁ * Φ₁) := by rw [hQg]; simp only [Matrix.mul_assoc]
        _ = K * Qt p M C₁ D₁ := by rw [hQ₁Φ]; simp only [K, Φ₁, Matrix.mul_assoc]
    have hK'P : Pt p M C₁ D₁ * K' = K' * Pt p M C₂ D₂ := by
      calc Pt p M C₁ D₁ * K' = (Φ₁inv * P₁ * Φ₁) * (Φ₁inv * g⁻¹.val * Φ₂) := by rw [hPt₁]
        _ = Φ₁inv * P₁ * (Φ₁ * Φ₁inv) * g⁻¹.val * Φ₂ := by simp only [Matrix.mul_assoc]
        _ = Φ₁inv * (P₁ * g⁻¹.val) * Φ₂ := by
            rw [hΦ₁1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Φ₁inv * g⁻¹.val * (P₂ * Φ₂) := by rw [hPinv]; simp only [Matrix.mul_assoc]
        _ = K' * Pt p M C₂ D₂ := by rw [hP₂Φ]; simp only [K', Φ₂, Matrix.mul_assoc]
    have hK'Q : Qt p M C₁ D₁ * K' = K' * Qt p M C₂ D₂ := by
      calc Qt p M C₁ D₁ * K' = (Φ₁inv * Q₁ * Φ₁) * (Φ₁inv * g⁻¹.val * Φ₂) := by rw [hQt₁]
        _ = Φ₁inv * Q₁ * (Φ₁ * Φ₁inv) * g⁻¹.val * Φ₂ := by simp only [Matrix.mul_assoc]
        _ = Φ₁inv * (Q₁ * g⁻¹.val) * Φ₂ := by
            rw [hΦ₁1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Φ₁inv * g⁻¹.val * (Q₂ * Φ₂) := by rw [hQinv]; simp only [Matrix.mul_assoc]
        _ = K' * Qt p M C₂ D₂ := by rw [hQ₂Φ]; simp only [K', Φ₂, Matrix.mul_assoc]
    obtain ⟨hK, hC, hD⟩ := model_fiber hMb hM1 hCD₂ hCD₁ K hKP hKQ
    obtain ⟨hK', -, -⟩ := model_fiber hMb hM1 hCD₁ hCD₂ K' hK'P hK'Q
    have hKK' : K * K' = 1 := by
      calc (Φ₂inv * g.val * Φ₁) * (Φ₁inv * g⁻¹.val * Φ₂)
          = Φ₂inv * g.val * (Φ₁ * Φ₁inv) * g⁻¹.val * Φ₂ := by simp only [Matrix.mul_assoc]
        _ = Φ₂inv * (g.val * g⁻¹.val) * Φ₂ := by
            rw [hΦ₁1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, hΦ₂2]
    have hK'K : K' * K = 1 := by
      calc (Φ₁inv * g⁻¹.val * Φ₂) * (Φ₂inv * g.val * Φ₁)
          = Φ₁inv * g⁻¹.val * (Φ₂ * Φ₂inv) * g.val * Φ₁ := by simp only [Matrix.mul_assoc]
        _ = Φ₁inv * (g⁻¹.val * g.val) * Φ₁ := by
            rw [hΦ₂1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, hΦ₁2]
    have hh' : topLeft p K * topLeft p K' = 1 := liftHom_injective (F := F) (p := p)
      (by rw [map_mul, map_one, ← hK, ← hK', hKK'])
    have h'h : topLeft p K' * topLeft p K = 1 := liftHom_injective (F := F) (p := p)
      (by rw [map_mul, map_one, ← hK, ← hK', hK'K])
    exact ⟨⟨topLeft p K, topLeft p K', hh', h'h⟩, hC, hD⟩
  · rintro ⟨h, hCh, hDh⟩
    obtain ⟨hPt, hQt⟩ := model_intw (p := p) (M := M) hCh hDh
    let g : GL (Fin (p * m)) F :=
      ⟨Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv, Φ₁ * liftHom F p (Fin m) h⁻¹.val * Φ₂inv,
        by
          calc (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) *
                (Φ₁ * liftHom F p (Fin m) h⁻¹.val * Φ₂inv)
              = Φ₂ * liftHom F p (Fin m) h.val * (Φ₁inv * Φ₁) *
                  liftHom F p (Fin m) h⁻¹.val * Φ₂inv := by simp only [Matrix.mul_assoc]
            _ = Φ₂ * liftHom F p (Fin m) (h.val * h⁻¹.val) * Φ₂inv := by
                  rw [hΦ₁2, Matrix.mul_one, map_mul]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.mul_inv, map_one, Matrix.mul_one, hΦ₂1],
        by
          calc (Φ₁ * liftHom F p (Fin m) h⁻¹.val * Φ₂inv) *
                (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv)
              = Φ₁ * liftHom F p (Fin m) h⁻¹.val * (Φ₂inv * Φ₂) *
                  liftHom F p (Fin m) h.val * Φ₁inv := by simp only [Matrix.mul_assoc]
            _ = Φ₁ * liftHom F p (Fin m) (h⁻¹.val * h.val) * Φ₁inv := by
                  rw [hΦ₂2, Matrix.mul_one, map_mul]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.inv_mul, map_one, Matrix.mul_one, hΦ₁1]⟩
    refine ⟨g, ?_, ?_⟩
    · change P₂ * (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) =
        (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) * P₁
      calc P₂ * (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv)
          = (P₂ * Φ₂) * liftHom F p (Fin m) h.val * Φ₁inv := by simp only [Matrix.mul_assoc]
        _ = Φ₂ * (Pt p M C₂ D₂ * liftHom F p (Fin m) h.val) * Φ₁inv := by
              rw [hP₂Φ]; simp only [Φ₂, Matrix.mul_assoc]
        _ = Φ₂ * liftHom F p (Fin m) h.val * (Pt p M C₁ D₁ * Φ₁inv) := by
              rw [hPt]; simp only [Matrix.mul_assoc]
        _ = Φ₂ * liftHom F p (Fin m) h.val * (Φ₁inv * (Φ₁ * Pt p M C₁ D₁) * Φ₁inv) := by
              rw [← Matrix.mul_assoc Φ₁inv Φ₁, hΦ₁2, Matrix.one_mul]
        _ = (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) * P₁ := by
              rw [← hP₁Φ]; simp only [Matrix.mul_assoc, hΦ₁1, Matrix.mul_one]
    · change Q₂ * (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) =
        (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) * Q₁
      calc Q₂ * (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv)
          = (Q₂ * Φ₂) * liftHom F p (Fin m) h.val * Φ₁inv := by simp only [Matrix.mul_assoc]
        _ = Φ₂ * (Qt p M C₂ D₂ * liftHom F p (Fin m) h.val) * Φ₁inv := by
              rw [hQ₂Φ]; simp only [Φ₂, Matrix.mul_assoc]
        _ = Φ₂ * liftHom F p (Fin m) h.val * (Qt p M C₁ D₁ * Φ₁inv) := by
              rw [hQt]; simp only [Matrix.mul_assoc]
        _ = Φ₂ * liftHom F p (Fin m) h.val * (Φ₁inv * (Φ₁ * Qt p M C₁ D₁) * Φ₁inv) := by
              rw [← Matrix.mul_assoc Φ₁inv Φ₁, hΦ₁2, Matrix.one_mul]
        _ = (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) * Q₁ := by
              rw [← hQ₁Φ]; simp only [Matrix.mul_assoc, hΦ₁1, Matrix.mul_one]

theorem ord_aut_equiv (hm : 0 < m) {M : ℕ}
    (hMn : ∀ x : Matrix (Fin (p * m)) (Fin (p * m)) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M)
    {P Q : Matrix (Fin (p * m)) (Fin (p * m)) F}
    {φ : Matrix (Fin (p * m)) (Fin m) F}
    {C D : Matrix (Fin m) (Fin m) F}
    (hPQ : P * Q - Q * P = 1)
    (hφ : Function.Injective φ.mulVec)
    (hker : ∀ v, LP p M P Q *ᵥ v = 0 ↔ ∃ w, φ *ᵥ w = v)
    (hC : P ^ p * φ = φ * C) (hD : Q ^ p * φ = φ * D) :
    ∃ res : {g : GL (Fin (p * m)) F // P * g.val = g.val * P ∧ Q * g.val = g.val * Q} ≃
        {h : GL (Fin m) F // C * h.val = h.val * C ∧ D * h.val = h.val * D},
      (∀ g, g.1.val * φ = φ * (res g).1.val) ∧
      (∀ g₁ g₂ g₃, g₁.1 * g₂.1 = g₃.1 → (res g₁).1 * (res g₂).1 = (res g₃).1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set Φ := WData.frameMap (p := p) (XP p M P) φ
  obtain ⟨hCD, _, ⟨Φinv, hΦ1, hΦ2⟩, hPΦ, hQΦ, hΦins⟩ :=
    frame_gives_model hm hMn hM1 hPQ hφ hker hC hD
  have hPt : Φinv * P * Φ = Pt p M C D := by
    rw [Matrix.mul_assoc, hPΦ, ← Matrix.mul_assoc, hΦ2, Matrix.one_mul]
  have hQt : Φinv * Q * Φ = Qt p M C D := by
    rw [Matrix.mul_assoc, hQΦ, ← Matrix.mul_assoc, hΦ2, Matrix.one_mul]
  have hK_eq : ∀ g : {g : GL (Fin (p * m)) F // P * g.val = g.val * P ∧ Q * g.val = g.val * Q},
      Φinv * g.1.val * Φ = liftHom F p (Fin m) (topLeft p (Φinv * g.1.val * Φ)) ∧
      C * topLeft p (Φinv * g.1.val * Φ) = topLeft p (Φinv * g.1.val * Φ) * C ∧
      D * topLeft p (Φinv * g.1.val * Φ) = topLeft p (Φinv * g.1.val * Φ) * D := by
    intro g
    have hKP : Pt p M C D * (Φinv * g.1.val * Φ) = (Φinv * g.1.val * Φ) * Pt p M C D := by
      calc Pt p M C D * (Φinv * g.1.val * Φ)
          = (Φinv * P * Φ) * (Φinv * g.1.val * Φ) := by rw [hPt]
        _ = Φinv * P * (Φ * Φinv) * g.1.val * Φ := by simp only [Matrix.mul_assoc]
        _ = Φinv * (P * g.1.val) * Φ := by rw [hΦ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Φinv * g.1.val * (P * Φ) := by rw [g.2.1]; simp only [Matrix.mul_assoc]
        _ = (Φinv * g.1.val * Φ) * Pt p M C D := by rw [hPΦ]; simp only [Φ, Matrix.mul_assoc]
    have hKQ : Qt p M C D * (Φinv * g.1.val * Φ) = (Φinv * g.1.val * Φ) * Qt p M C D := by
      calc Qt p M C D * (Φinv * g.1.val * Φ)
          = (Φinv * Q * Φ) * (Φinv * g.1.val * Φ) := by rw [hQt]
        _ = Φinv * Q * (Φ * Φinv) * g.1.val * Φ := by simp only [Matrix.mul_assoc]
        _ = Φinv * (Q * g.1.val) * Φ := by rw [hΦ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Φinv * g.1.val * (Q * Φ) := by rw [g.2.2]; simp only [Matrix.mul_assoc]
        _ = (Φinv * g.1.val * Φ) * Qt p M C D := by rw [hQΦ]; simp only [Φ, Matrix.mul_assoc]
    exact model_fiber hMb hM1 hCD hCD _ hKP hKQ
  have hinv_aut :
      ∀ g : {g : GL (Fin (p * m)) F // P * g.val = g.val * P ∧ Q * g.val = g.val * Q},
      P * g.1⁻¹.val = g.1⁻¹.val * P ∧ Q * g.1⁻¹.val = g.1⁻¹.val * Q :=
    fun g => ⟨intw_units_inv g.2.1, intw_units_inv g.2.2⟩
  let res : {g : GL (Fin (p * m)) F // P * g.val = g.val * P ∧ Q * g.val = g.val * Q} ≃
      {h : GL (Fin m) F // C * h.val = h.val * C ∧ D * h.val = h.val * D} :=
    { toFun := fun g =>
        let ginv : {g : GL (Fin (p * m)) F // P * g.val = g.val * P ∧ Q * g.val = g.val * Q} :=
          ⟨g.1⁻¹, hinv_aut g⟩
        have h1 := (hK_eq g).1
        have h2 := (hK_eq ginv).1
        have hmul1 : (Φinv * g.1.val * Φ) * (Φinv * g.1⁻¹.val * Φ) = 1 := by
          calc (Φinv * g.1.val * Φ) * (Φinv * g.1⁻¹.val * Φ)
              = Φinv * g.1.val * (Φ * Φinv) * g.1⁻¹.val * Φ := by simp only [Matrix.mul_assoc]
            _ = Φinv * (g.1.val * g.1⁻¹.val) * Φ := by
                  rw [hΦ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, hΦ2]
        have hmul2 : (Φinv * g.1⁻¹.val * Φ) * (Φinv * g.1.val * Φ) = 1 := by
          calc (Φinv * g.1⁻¹.val * Φ) * (Φinv * g.1.val * Φ)
              = Φinv * g.1⁻¹.val * (Φ * Φinv) * g.1.val * Φ := by simp only [Matrix.mul_assoc]
            _ = Φinv * (g.1⁻¹.val * g.1.val) * Φ := by
                  rw [hΦ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, hΦ2]
        ⟨⟨topLeft p (Φinv * g.1.val * Φ), topLeft p (Φinv * g.1⁻¹.val * Φ),
          liftHom_injective (F := F) (p := p) (by rw [map_mul, map_one, ← h1, ← h2, hmul1]),
          liftHom_injective (F := F) (p := p) (by rw [map_mul, map_one, ← h1, ← h2, hmul2])⟩,
          (hK_eq g).2.1, (hK_eq g).2.2⟩
      invFun := fun u =>
        ⟨⟨Φ * liftHom F p (Fin m) u.1.val * Φinv, Φ * liftHom F p (Fin m) u.1⁻¹.val * Φinv,
          by
            calc (Φ * liftHom F p (Fin m) u.1.val * Φinv) *
                  (Φ * liftHom F p (Fin m) u.1⁻¹.val * Φinv)
                = Φ * liftHom F p (Fin m) u.1.val * (Φinv * Φ) *
                    liftHom F p (Fin m) u.1⁻¹.val * Φinv := by simp only [Matrix.mul_assoc]
              _ = Φ * liftHom F p (Fin m) (u.1.val * u.1⁻¹.val) * Φinv := by
                    rw [hΦ2, Matrix.mul_one, map_mul]; simp only [Matrix.mul_assoc]
              _ = 1 := by rw [Units.mul_inv, map_one, Matrix.mul_one, hΦ1],
          by
            calc (Φ * liftHom F p (Fin m) u.1⁻¹.val * Φinv) *
                  (Φ * liftHom F p (Fin m) u.1.val * Φinv)
                = Φ * liftHom F p (Fin m) u.1⁻¹.val * (Φinv * Φ) *
                    liftHom F p (Fin m) u.1.val * Φinv := by simp only [Matrix.mul_assoc]
              _ = Φ * liftHom F p (Fin m) (u.1⁻¹.val * u.1.val) * Φinv := by
                    rw [hΦ2, Matrix.mul_one, map_mul]; simp only [Matrix.mul_assoc]
              _ = 1 := by rw [Units.inv_mul, map_one, Matrix.mul_one, hΦ1]⟩,
          by
            obtain ⟨hP', _⟩ := model_intw (p := p) (M := M) u.2.1 u.2.2
            calc P * (Φ * liftHom F p (Fin m) u.1.val * Φinv)
                = (P * Φ) * liftHom F p (Fin m) u.1.val * Φinv := by simp only [Matrix.mul_assoc]
              _ = Φ * (Pt p M C D * liftHom F p (Fin m) u.1.val) * Φinv := by
                    rw [hPΦ]; simp only [Φ, Matrix.mul_assoc]
              _ = Φ * liftHom F p (Fin m) u.1.val * (Φinv * (Φ * Pt p M C D) * Φinv) := by
                    rw [hP', ← Matrix.mul_assoc Φinv Φ, hΦ2, Matrix.one_mul]
                    simp only [Matrix.mul_assoc]
              _ = (Φ * liftHom F p (Fin m) u.1.val * Φinv) * P := by
                    rw [← hPΦ]; simp only [Matrix.mul_assoc, hΦ1, Matrix.mul_one],
          by
            obtain ⟨_, hQ'⟩ := model_intw (p := p) (M := M) u.2.1 u.2.2
            calc Q * (Φ * liftHom F p (Fin m) u.1.val * Φinv)
                = (Q * Φ) * liftHom F p (Fin m) u.1.val * Φinv := by simp only [Matrix.mul_assoc]
              _ = Φ * (Qt p M C D * liftHom F p (Fin m) u.1.val) * Φinv := by
                    rw [hQΦ]; simp only [Φ, Matrix.mul_assoc]
              _ = Φ * liftHom F p (Fin m) u.1.val * (Φinv * (Φ * Qt p M C D) * Φinv) := by
                    rw [hQ', ← Matrix.mul_assoc Φinv Φ, hΦ2, Matrix.one_mul]
                    simp only [Matrix.mul_assoc]
              _ = (Φ * liftHom F p (Fin m) u.1.val * Φinv) * Q := by
                    rw [← hQΦ]; simp only [Matrix.mul_assoc, hΦ1, Matrix.mul_one]⟩
      left_inv := fun g => by
        apply Subtype.ext
        apply Units.ext
        change Φ * liftHom F p (Fin m) (topLeft p (Φinv * g.1.val * Φ)) * Φinv = g.1.val
        rw [← (hK_eq g).1]
        calc Φ * (Φinv * g.1.val * Φ) * Φinv
            = (Φ * Φinv) * g.1.val * (Φ * Φinv) := by simp only [Matrix.mul_assoc]
          _ = g.1.val := by rw [hΦ1, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun u => by
        apply Subtype.ext
        apply Units.ext
        change topLeft p (Φinv * (Φ * liftHom F p (Fin m) u.1.val * Φinv) * Φ) = u.1.val
        have h1 : Φinv * (Φ * liftHom F p (Fin m) u.1.val * Φinv) * Φ =
            liftHom F p (Fin m) u.1.val := by
          calc Φinv * (Φ * liftHom F p (Fin m) u.1.val * Φinv) * Φ
              = (Φinv * Φ) * liftHom F p (Fin m) u.1.val * (Φinv * Φ) := by
                  simp only [Matrix.mul_assoc]
            _ = liftHom F p (Fin m) u.1.val := by rw [hΦ2, Matrix.one_mul, Matrix.mul_one]
        rw [h1, topLeft_liftHom] }
  have hres : ∀ g, g.1.val * φ = φ * (res g).1.val := by
    intro g
    have hgΦ : g.1.val * Φ = Φ * liftHom F p (Fin m) (res g).1.val := by
      have h1 := (hK_eq g).1
      calc g.1.val * Φ = (Φ * Φinv) * g.1.val * Φ := by rw [hΦ1, Matrix.one_mul]
        _ = Φ * (Φinv * g.1.val * Φ) := by simp only [Matrix.mul_assoc]
        _ = Φ * liftHom F p (Fin m) (res g).1.val := by rw [h1]; rfl
    apply matrix_eq_of_mulVec
    intro w
    calc (g.1.val * φ) *ᵥ w = g.1.val *ᵥ (Φ *ᵥ ins (fin0 p) w) := by
          rw [← mulVec_mulVec, hΦins]
      _ = (Φ * liftHom F p (Fin m) (res g).1.val) *ᵥ ins (fin0 p) w := by
          rw [mulVec_mulVec, hgΦ]
      _ = (φ * (res g).1.val) *ᵥ w := by
          rw [← mulVec_mulVec, liftHom_ins, hΦins, mulVec_mulVec]
  refine ⟨res, hres, fun g₁ g₂ g₃ hg => ?_⟩
  apply Units.ext
  apply cancel_left_of_injective hφ
  change φ * ((res g₁).1.val * (res g₂).1.val) = φ * (res g₃).1.val
  rw [← Matrix.mul_assoc, ← hres g₁, Matrix.mul_assoc, ← hres g₂,
    ← Matrix.mul_assoc, ← Units.val_mul, hg, hres g₃]

omit [Fintype F] [DecidableEq F] in
theorem model_surj_core (hm : 0 < m) {M : ℕ}
    (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M) {C D : Matrix (Fin m) (Fin m) F} (hCD : C * D = D * C) :
    let e : Fin (p * m) ≃ Fin p × Fin m := finProdFinEquiv.symm
    let P := permEinv (F := F) e * Pt p M C D * permE (F := F) e
    let Q := permEinv (F := F) e * Qt p M C D * permE (F := F) e
    let φ₀ : Matrix (Fin (p * m)) (Fin m) F :=
      Matrix.of fun i j => if e i = (fin0 p, j) then 1 else 0
    P * Q - Q * P = 1 ∧
    (Function.Injective φ₀.mulVec ∧
      ∀ v : Fin (p * m) → F, LP p M P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ₀ *ᵥ w = v) ∧
    P ^ p * φ₀ = φ₀ * C ∧ Q ^ p * φ₀ = φ₀ * D ∧
    (∀ w : Fin m → F, φ₀ *ᵥ w = fun i => ins (fin0 p) w (e i)) := by
  intro e P Q φ₀
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hCD' : Commute C D := hCD
  have hφ₀_mulVec : ∀ w : Fin m → F, φ₀ *ᵥ w = fun i => ins (fin0 p) w (e i) := by
    intro w
    ext i
    simp only [Matrix.mulVec, dotProduct, φ₀, Matrix.of_apply, ins]
    cases h : e i with
    | mk k b =>
      by_cases hk : k = fin0 p
      · subst hk
        rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [Ne.symm hjb]
        · intro hmem; exact absurd (Finset.mem_univ b) hmem
      · simp [hk]
  have hφ₀_inj : Function.Injective φ₀.mulVec := by
    intro w w' h
    apply ins_injective (F := F) (β := Fin m) (fin0 p)
    ext x
    have hx := congrFun h (e.symm x)
    simpa only [hφ₀_mulVec, e.apply_symm_apply] using hx
  have hP_intw : Intw (permEinv (F := F) e) P (Pt p M C D) := by
    show (permEinv (F := F) e * Pt p M C D * permE (F := F) e) * permEinv (F := F) e =
      permEinv (F := F) e * Pt p M C D
    rw [Matrix.mul_assoc, permE_mul_permEinv, Matrix.mul_one]
  have hQ_intw : Intw (permEinv (F := F) e) Q (Qt p M C D) := by
    show (permEinv (F := F) e * Qt p M C D * permE (F := F) e) * permEinv (F := F) e =
      permEinv (F := F) e * Qt p M C D
    rw [Matrix.mul_assoc, permE_mul_permEinv, Matrix.mul_one]
  have hPQ : P * Q - Q * P = 1 := by
    have hmul : ∀ A B : Matrix (Fin p × Fin m) (Fin p × Fin m) F,
        (permEinv (F := F) e * A * permE (F := F) e) *
          (permEinv (F := F) e * B * permE (F := F) e) =
        permEinv (F := F) e * (A * B) * permE (F := F) e := by
      intro A B
      calc (permEinv (F := F) e * A * permE (F := F) e) *
            (permEinv (F := F) e * B * permE (F := F) e)
          = permEinv (F := F) e * A * (permE (F := F) e * permEinv (F := F) e) * B *
              permE (F := F) e := by simp only [Matrix.mul_assoc]
        _ = permEinv (F := F) e * (A * B) * permE (F := F) e := by
              rw [permE_mul_permEinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    show P * Q - Q * P = 1
    rw [show P * Q = permEinv (F := F) e * (Pt p M C D * Qt p M C D) * permE (F := F) e
          from hmul _ _,
      show Q * P = permEinv (F := F) e * (Qt p M C D * Pt p M C D) * permE (F := F) e
          from hmul _ _,
      ← Matrix.sub_mul, ← Matrix.mul_sub, Pt_Qt_comm hMb hCD', Matrix.mul_one,
      permEinv_mul_permE]
  have hLP : LP p M P Q = permEinv (F := F) e * diagonal (diagNeg (F := F) p (Fin m)) *
      permE (F := F) e := by
    have h1 := Intw.LP p M hP_intw hQ_intw
    unfold Intw at h1
    rw [LP_model hMb hM1 hCD'] at h1
    calc LP p M P Q = (LP p M P Q * permEinv (F := F) e) * permE (F := F) e := by
          rw [Matrix.mul_assoc, permEinv_mul_permE, Matrix.mul_one]
      _ = permEinv (F := F) e * diagonal (diagNeg (F := F) p (Fin m)) * permE (F := F) e := by
          rw [h1]
  have hker : ∀ v : Fin (p * m) → F, LP p M P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ₀ *ᵥ w = v := by
    intro v
    rw [hLP, permE_conj_mulVec]
    constructor
    · intro hv
      have h0 : diagonal (diagNeg (F := F) p (Fin m)) *ᵥ (v ∘ e.symm) = 0 := by
        ext x
        have hx := congrFun hv (e.symm x)
        simpa only [e.apply_symm_apply, Pi.zero_apply] using hx
      have hkd := ker_diagNeg (v ∘ e.symm) h0
      refine ⟨blk (v ∘ e.symm) (fin0 p), ?_⟩
      ext i
      rw [hφ₀_mulVec, ← hkd]
      simp
    · rintro ⟨w, rfl⟩
      have hcomp : (φ₀ *ᵥ w) ∘ e.symm = ins (fin0 p) w := by
        ext x
        simp only [Function.comp_apply, hφ₀_mulVec, e.apply_symm_apply]
      rw [hcomp, diagonal_ins]
      have hz : ((fun j => diagNeg (F := F) p (Fin m) (fin0 p, j)) * w) = 0 := by
        ext j; simp [diagNeg, fin0]
      rw [hz, ins_zero]
      rfl
  have hPp : P ^ p = permEinv (F := F) e * liftHom F p (Fin m) C * permE (F := F) e := by
    have h1 := hP_intw.pow p
    unfold Intw at h1
    rw [Pt_pow hMb hM1 hCD'] at h1
    calc P ^ p = (P ^ p * permEinv (F := F) e) * permE (F := F) e := by
          rw [Matrix.mul_assoc, permEinv_mul_permE, Matrix.mul_one]
      _ = permEinv (F := F) e * liftHom F p (Fin m) C * permE (F := F) e := by rw [h1]
  have hQp : Q ^ p = permEinv (F := F) e * liftHom F p (Fin m) D * permE (F := F) e := by
    have h1 := hQ_intw.pow p
    unfold Intw at h1
    rw [Qt_pow hMb hM1 hCD'] at h1
    calc Q ^ p = (Q ^ p * permEinv (F := F) e) * permE (F := F) e := by
          rw [Matrix.mul_assoc, permEinv_mul_permE, Matrix.mul_one]
      _ = permEinv (F := F) e * liftHom F p (Fin m) D * permE (F := F) e := by rw [h1]
  have hPC : P ^ p * φ₀ = φ₀ * C := by
    apply matrix_eq_of_mulVec
    intro w
    rw [← mulVec_mulVec, ← mulVec_mulVec, hPp, permE_conj_mulVec]
    have hcomp : (φ₀ *ᵥ w) ∘ e.symm = ins (fin0 p) w := by
      ext x; simp only [Function.comp_apply, hφ₀_mulVec, e.apply_symm_apply]
    rw [hcomp, liftHom_ins, hφ₀_mulVec]
  have hQD : Q ^ p * φ₀ = φ₀ * D := by
    apply matrix_eq_of_mulVec
    intro w
    rw [← mulVec_mulVec, ← mulVec_mulVec, hQp, permE_conj_mulVec]
    have hcomp : (φ₀ *ᵥ w) ∘ e.symm = ins (fin0 p) w := by
      ext x; simp only [Function.comp_apply, hφ₀_mulVec, e.apply_symm_apply]
    rw [hcomp, liftHom_ins, hφ₀_mulVec]
  exact ⟨hPQ, ⟨hφ₀_inj, hker⟩, hPC, hQD, hφ₀_mulVec⟩

theorem form_iso_iff (σ : F →+* F) (hσ : ∀ x, σ (σ x) = x) (hm : 0 < m) {M : ℕ}
    (hMn : ∀ x : Matrix (Fin (p * m)) (Fin (p * m)) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M)
    {P₁ Q₁ H₁ P₂ Q₂ H₂ : Matrix (Fin (p * m)) (Fin (p * m)) F}
    {φ₁ φ₂ : Matrix (Fin (p * m)) (Fin m) F}
    {C₁ D₁ C₂ D₂ : Matrix (Fin m) (Fin m) F}
    (hPQ₁ : P₁ * Q₁ - Q₁ * P₁ = 1)
    (hHs₁ : st σ H₁ = H₁) (hHdet₁ : H₁.det ≠ 0) (hHQ₁ : H₁ * Q₁ = st σ P₁ * H₁)
    (hPQ₂ : P₂ * Q₂ - Q₂ * P₂ = 1)
    (hHs₂ : st σ H₂ = H₂) (hHdet₂ : H₂.det ≠ 0) (hHQ₂ : H₂ * Q₂ = st σ P₂ * H₂)
    (hφ₁ : Function.Injective φ₁.mulVec)
    (hker₁ : ∀ v, LP p M P₁ Q₁ *ᵥ v = 0 ↔ ∃ w, φ₁ *ᵥ w = v)
    (hφ₂ : Function.Injective φ₂.mulVec)
    (hker₂ : ∀ v, LP p M P₂ Q₂ *ᵥ v = 0 ↔ ∃ w, φ₂ *ᵥ w = v)
    (hC₁ : P₁ ^ p * φ₁ = φ₁ * C₁) (hD₁ : Q₁ ^ p * φ₁ = φ₁ * D₁)
    (hC₂ : P₂ ^ p * φ₂ = φ₂ * C₂) (hD₂ : Q₂ ^ p * φ₂ = φ₂ * D₂) :
    (∃ g : GL (Fin (p * m)) F,
      P₂ * g.val = g.val * P₁ ∧ Q₂ * g.val = g.val * Q₁ ∧
      st σ g.val * H₂ * g.val = H₁) ↔
    (∃ h : GL (Fin m) F,
      C₂ * h.val = h.val * C₁ ∧ D₂ * h.val = h.val * D₁ ∧
      st σ h.val * (st σ φ₂ * H₂ * φ₂) * h.val = st σ φ₁ * H₁ * φ₁) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set Φ₁ := WData.frameMap (p := p) (XP p M P₁) φ₁
  set Φ₂ := WData.frameMap (p := p) (XP p M P₂) φ₂
  obtain ⟨hCD₁, _, ⟨Φ₁inv, hΦ₁1, hΦ₁2⟩, hP₁Φ, hQ₁Φ, hΦ₁ins⟩ :=
    frame_gives_model hm hMn hM1 hPQ₁ hφ₁ hker₁ hC₁ hD₁
  obtain ⟨hCD₂, _, ⟨Φ₂inv, hΦ₂1, hΦ₂2⟩, hP₂Φ, hQ₂Φ, hΦ₂ins⟩ :=
    frame_gives_model hm hMn hM1 hPQ₂ hφ₂ hker₂ hC₂ hD₂
  obtain ⟨_, hfac₁, _, _, _, _, _⟩ :=
    frame_form_factor σ hσ hm hMn hMb hM1 hPQ₁ hHs₁ hHdet₁ hHQ₁ hφ₁ hker₁ hC₁ hD₁
  obtain ⟨_, hfac₂, _, _, _, _, _⟩ :=
    frame_form_factor σ hσ hm hMn hMb hM1 hPQ₂ hHs₂ hHdet₂ hHQ₂ hφ₂ hker₂ hC₂ hD₂
  have hPt₁ : Φ₁inv * P₁ * Φ₁ = Pt p M C₁ D₁ := by
    rw [Matrix.mul_assoc, hP₁Φ, ← Matrix.mul_assoc, hΦ₁2, Matrix.one_mul]
  have hQt₁ : Φ₁inv * Q₁ * Φ₁ = Qt p M C₁ D₁ := by
    rw [Matrix.mul_assoc, hQ₁Φ, ← Matrix.mul_assoc, hΦ₁2, Matrix.one_mul]
  have hPt₂ : Φ₂inv * P₂ * Φ₂ = Pt p M C₂ D₂ := by
    rw [Matrix.mul_assoc, hP₂Φ, ← Matrix.mul_assoc, hΦ₂2, Matrix.one_mul]
  have hQt₂ : Φ₂inv * Q₂ * Φ₂ = Qt p M C₂ D₂ := by
    rw [Matrix.mul_assoc, hQ₂Φ, ← Matrix.mul_assoc, hΦ₂2, Matrix.one_mul]
  constructor
  · rintro ⟨g, hPg, hQg, hHg⟩
    have hPinv : P₁ * g⁻¹.val = g⁻¹.val * P₂ := intw_units_inv hPg
    have hQinv : Q₁ * g⁻¹.val = g⁻¹.val * Q₂ := intw_units_inv hQg
    set K := Φ₂inv * g.val * Φ₁
    set K' := Φ₁inv * g⁻¹.val * Φ₂
    have hKP : Pt p M C₂ D₂ * K = K * Pt p M C₁ D₁ := by
      calc Pt p M C₂ D₂ * K = (Φ₂inv * P₂ * Φ₂) * (Φ₂inv * g.val * Φ₁) := by rw [hPt₂]
        _ = Φ₂inv * P₂ * (Φ₂ * Φ₂inv) * g.val * Φ₁ := by simp only [Matrix.mul_assoc]
        _ = Φ₂inv * (P₂ * g.val) * Φ₁ := by
            rw [hΦ₂1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Φ₂inv * g.val * (P₁ * Φ₁) := by rw [hPg]; simp only [Matrix.mul_assoc]
        _ = K * Pt p M C₁ D₁ := by rw [hP₁Φ]; simp only [K, Φ₁, Matrix.mul_assoc]
    have hKQ : Qt p M C₂ D₂ * K = K * Qt p M C₁ D₁ := by
      calc Qt p M C₂ D₂ * K = (Φ₂inv * Q₂ * Φ₂) * (Φ₂inv * g.val * Φ₁) := by rw [hQt₂]
        _ = Φ₂inv * Q₂ * (Φ₂ * Φ₂inv) * g.val * Φ₁ := by simp only [Matrix.mul_assoc]
        _ = Φ₂inv * (Q₂ * g.val) * Φ₁ := by
            rw [hΦ₂1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Φ₂inv * g.val * (Q₁ * Φ₁) := by rw [hQg]; simp only [Matrix.mul_assoc]
        _ = K * Qt p M C₁ D₁ := by rw [hQ₁Φ]; simp only [K, Φ₁, Matrix.mul_assoc]
    have hK'P : Pt p M C₁ D₁ * K' = K' * Pt p M C₂ D₂ := by
      calc Pt p M C₁ D₁ * K' = (Φ₁inv * P₁ * Φ₁) * (Φ₁inv * g⁻¹.val * Φ₂) := by rw [hPt₁]
        _ = Φ₁inv * P₁ * (Φ₁ * Φ₁inv) * g⁻¹.val * Φ₂ := by simp only [Matrix.mul_assoc]
        _ = Φ₁inv * (P₁ * g⁻¹.val) * Φ₂ := by
            rw [hΦ₁1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Φ₁inv * g⁻¹.val * (P₂ * Φ₂) := by rw [hPinv]; simp only [Matrix.mul_assoc]
        _ = K' * Pt p M C₂ D₂ := by rw [hP₂Φ]; simp only [K', Φ₂, Matrix.mul_assoc]
    have hK'Q : Qt p M C₁ D₁ * K' = K' * Qt p M C₂ D₂ := by
      calc Qt p M C₁ D₁ * K' = (Φ₁inv * Q₁ * Φ₁) * (Φ₁inv * g⁻¹.val * Φ₂) := by rw [hQt₁]
        _ = Φ₁inv * Q₁ * (Φ₁ * Φ₁inv) * g⁻¹.val * Φ₂ := by simp only [Matrix.mul_assoc]
        _ = Φ₁inv * (Q₁ * g⁻¹.val) * Φ₂ := by
            rw [hΦ₁1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Φ₁inv * g⁻¹.val * (Q₂ * Φ₂) := by rw [hQinv]; simp only [Matrix.mul_assoc]
        _ = K' * Qt p M C₂ D₂ := by rw [hQ₂Φ]; simp only [K', Φ₂, Matrix.mul_assoc]
    obtain ⟨hK, hC, hD⟩ := model_fiber hMb hM1 hCD₂ hCD₁ K hKP hKQ
    obtain ⟨hK', -, -⟩ := model_fiber hMb hM1 hCD₁ hCD₂ K' hK'P hK'Q
    have hKK' : K * K' = 1 := by
      calc (Φ₂inv * g.val * Φ₁) * (Φ₁inv * g⁻¹.val * Φ₂)
          = Φ₂inv * g.val * (Φ₁ * Φ₁inv) * g⁻¹.val * Φ₂ := by simp only [Matrix.mul_assoc]
        _ = Φ₂inv * (g.val * g⁻¹.val) * Φ₂ := by
            rw [hΦ₁1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, hΦ₂2]
    have hK'K : K' * K = 1 := by
      calc (Φ₁inv * g⁻¹.val * Φ₂) * (Φ₂inv * g.val * Φ₁)
          = Φ₁inv * g⁻¹.val * (Φ₂ * Φ₂inv) * g.val * Φ₁ := by simp only [Matrix.mul_assoc]
        _ = Φ₁inv * (g⁻¹.val * g.val) * Φ₁ := by
            rw [hΦ₂1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Units.inv_mul, Matrix.mul_one, hΦ₁2]
    set h := topLeft p K
    have hh' : h * topLeft p K' = 1 := liftHom_injective (F := F) (p := p)
      (by rw [map_mul, map_one, ← hK, ← hK', hKK'])
    have h'h : topLeft p K' * h = 1 := liftHom_injective (F := F) (p := p)
      (by rw [map_mul, map_one, ← hK, ← hK', hK'K])
    have hgφ : g.val * φ₁ = φ₂ * h := by
      have hgΦ : g.val * Φ₁ = Φ₂ * liftHom F p (Fin m) h := by
        calc g.val * Φ₁ = (Φ₂ * Φ₂inv) * g.val * Φ₁ := by rw [hΦ₂1, Matrix.one_mul]
          _ = Φ₂ * K := by simp only [K, Matrix.mul_assoc]
          _ = Φ₂ * liftHom F p (Fin m) h := by rw [hK]
      apply matrix_eq_of_mulVec
      intro w
      calc (g.val * φ₁) *ᵥ w = g.val *ᵥ (Φ₁ *ᵥ ins (fin0 p) w) := by
            rw [← mulVec_mulVec, hΦ₁ins]
        _ = (Φ₂ * liftHom F p (Fin m) h) *ᵥ ins (fin0 p) w := by rw [mulVec_mulVec, hgΦ]
        _ = (φ₂ * h) *ᵥ w := by rw [← mulVec_mulVec, liftHom_ins, hΦ₂ins, mulVec_mulVec]
    refine ⟨⟨h, topLeft p K', hh', h'h⟩, hC, hD, ?_⟩
    change st σ h * (st σ φ₂ * H₂ * φ₂) * h = st σ φ₁ * H₁ * φ₁
    calc st σ h * (st σ φ₂ * H₂ * φ₂) * h
        = st σ (φ₂ * h) * H₂ * (φ₂ * h) := by rw [st_mul]; simp only [Matrix.mul_assoc]
      _ = st σ (g.val * φ₁) * H₂ * (g.val * φ₁) := by rw [← hgφ]
      _ = st σ φ₁ * (st σ g.val * H₂ * g.val) * φ₁ := by rw [st_mul]; simp only [Matrix.mul_assoc]
      _ = st σ φ₁ * H₁ * φ₁ := by rw [hHg]
  · rintro ⟨h, hCh, hDh, hHh⟩
    obtain ⟨hPt, hQt⟩ := model_intw (p := p) (M := M) hCh hDh
    let g : GL (Fin (p * m)) F :=
      ⟨Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv, Φ₁ * liftHom F p (Fin m) h⁻¹.val * Φ₂inv,
        by
          calc (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) *
                (Φ₁ * liftHom F p (Fin m) h⁻¹.val * Φ₂inv)
              = Φ₂ * liftHom F p (Fin m) h.val * (Φ₁inv * Φ₁) *
                  liftHom F p (Fin m) h⁻¹.val * Φ₂inv := by simp only [Matrix.mul_assoc]
            _ = Φ₂ * liftHom F p (Fin m) (h.val * h⁻¹.val) * Φ₂inv := by
                  rw [hΦ₁2, Matrix.mul_one, map_mul]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.mul_inv, map_one, Matrix.mul_one, hΦ₂1],
        by
          calc (Φ₁ * liftHom F p (Fin m) h⁻¹.val * Φ₂inv) *
                (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv)
              = Φ₁ * liftHom F p (Fin m) h⁻¹.val * (Φ₂inv * Φ₂) *
                  liftHom F p (Fin m) h.val * Φ₁inv := by simp only [Matrix.mul_assoc]
            _ = Φ₁ * liftHom F p (Fin m) (h⁻¹.val * h.val) * Φ₁inv := by
                  rw [hΦ₂2, Matrix.mul_one, map_mul]; simp only [Matrix.mul_assoc]
            _ = 1 := by rw [Units.inv_mul, map_one, Matrix.mul_one, hΦ₁1]⟩
    refine ⟨g, ?_, ?_, ?_⟩
    · change P₂ * (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) =
        (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) * P₁
      calc P₂ * (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv)
          = (P₂ * Φ₂) * liftHom F p (Fin m) h.val * Φ₁inv := by simp only [Matrix.mul_assoc]
        _ = Φ₂ * (Pt p M C₂ D₂ * liftHom F p (Fin m) h.val) * Φ₁inv := by
              rw [hP₂Φ]; simp only [Φ₂, Matrix.mul_assoc]
        _ = Φ₂ * liftHom F p (Fin m) h.val * (Φ₁inv * (Φ₁ * Pt p M C₁ D₁) * Φ₁inv) := by
              rw [hPt, ← Matrix.mul_assoc Φ₁inv Φ₁, hΦ₁2, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
        _ = (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) * P₁ := by
              rw [← hP₁Φ]; simp only [Matrix.mul_assoc, hΦ₁1, Matrix.mul_one]
    · change Q₂ * (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) =
        (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) * Q₁
      calc Q₂ * (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv)
          = (Q₂ * Φ₂) * liftHom F p (Fin m) h.val * Φ₁inv := by simp only [Matrix.mul_assoc]
        _ = Φ₂ * (Qt p M C₂ D₂ * liftHom F p (Fin m) h.val) * Φ₁inv := by
              rw [hQ₂Φ]; simp only [Φ₂, Matrix.mul_assoc]
        _ = Φ₂ * liftHom F p (Fin m) h.val * (Φ₁inv * (Φ₁ * Qt p M C₁ D₁) * Φ₁inv) := by
              rw [hQt, ← Matrix.mul_assoc Φ₁inv Φ₁, hΦ₁2, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
        _ = (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) * Q₁ := by
              rw [← hQ₁Φ]; simp only [Matrix.mul_assoc, hΦ₁1, Matrix.mul_one]
    · have hgΦ : g.val * Φ₁ = Φ₂ * liftHom F p (Fin m) h.val := by
        change (Φ₂ * liftHom F p (Fin m) h.val * Φ₁inv) * Φ₁ = _
        rw [Matrix.mul_assoc, hΦ₁2, Matrix.mul_one]
      have hmid : st σ Φ₁ * (st σ g.val * H₂ * g.val) * Φ₁ = st σ Φ₁ * H₁ * Φ₁ := by
        calc st σ Φ₁ * (st σ g.val * H₂ * g.val) * Φ₁
            = st σ (g.val * Φ₁) * H₂ * (g.val * Φ₁) := by
                rw [st_mul σ g.val Φ₁]; simp only [Matrix.mul_assoc]
          _ = st σ (liftHom F p (Fin m) h.val) * (st σ Φ₂ * H₂ * Φ₂) *
                liftHom F p (Fin m) h.val := by
                rw [hgΦ, st_mul]; simp only [Matrix.mul_assoc]
          _ = (liftHom F p (Fin m) (st σ h.val) * Jm p (st σ (tP p M C₂ D₂))) *
                liftHom F p (Fin m) (st σ φ₂ * H₂ * φ₂) * liftHom F p (Fin m) h.val := by
                rw [st_liftHom, hfac₂]; simp only [Matrix.mul_assoc]
          _ = Jm p (st σ (tP p M C₁ D₁)) *
                liftHom F p (Fin m) (st σ h.val * (st σ φ₂ * H₂ * φ₂) * h.val) := by
                rw [liftHom_st_mul_Jm σ M hCh hDh, map_mul, map_mul]
                simp only [Matrix.mul_assoc]
          _ = st σ Φ₁ * H₁ * Φ₁ := by rw [hHh, ← hfac₁]
      calc st σ g.val * H₂ * g.val
          = st σ (Φ₁ * Φ₁inv) * (st σ g.val * H₂ * g.val) * (Φ₁ * Φ₁inv) := by
              rw [hΦ₁1, st_one, Matrix.one_mul, Matrix.mul_one]
        _ = st σ Φ₁inv * (st σ Φ₁ * (st σ g.val * H₂ * g.val) * Φ₁) * Φ₁inv := by
              rw [st_mul]; simp only [Matrix.mul_assoc]
        _ = st σ Φ₁inv * (st σ Φ₁ * H₁ * Φ₁) * Φ₁inv := by rw [hmid]
        _ = st σ (Φ₁ * Φ₁inv) * H₁ * (Φ₁ * Φ₁inv) := by
              rw [st_mul]; simp only [Matrix.mul_assoc]
        _ = H₁ := by rw [hΦ₁1, st_one, Matrix.one_mul, Matrix.mul_one]

theorem form_aut_equiv (σ : F →+* F) (hσ : ∀ x, σ (σ x) = x) (hm : 0 < m) {M : ℕ}
    (hMn : ∀ x : Matrix (Fin (p * m)) (Fin (p * m)) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M)
    {P Q H : Matrix (Fin (p * m)) (Fin (p * m)) F}
    {φ : Matrix (Fin (p * m)) (Fin m) F}
    {C D : Matrix (Fin m) (Fin m) F}
    (hPQ : P * Q - Q * P = 1)
    (hHs : st σ H = H) (hHdet : H.det ≠ 0) (hHQ : H * Q = st σ P * H)
    (hφ : Function.Injective φ.mulVec)
    (hker : ∀ v, LP p M P Q *ᵥ v = 0 ↔ ∃ w, φ *ᵥ w = v)
    (hC : P ^ p * φ = φ * C) (hD : Q ^ p * φ = φ * D) :
    ∃ res : {g : GL (Fin (p * m)) F //
        P * g.val = g.val * P ∧ Q * g.val = g.val * Q ∧ st σ g.val * H * g.val = H} ≃
      {h : GL (Fin m) F //
        C * h.val = h.val * C ∧ D * h.val = h.val * D ∧
        st σ h.val * (st σ φ * H * φ) * h.val = st σ φ * H * φ},
      (∀ g, g.1.val * φ = φ * (res g).1.val) ∧
      (∀ g₁ g₂ g₃, g₁.1 * g₂.1 = g₃.1 → (res g₁).1 * (res g₂).1 = (res g₃).1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set Φ := WData.frameMap (p := p) (XP p M P) φ
  obtain ⟨_, _, ⟨Φinv, hΦ1, hΦ2⟩, _, _, _⟩ :=
    frame_gives_model hm hMn hM1 hPQ hφ hker hC hD
  obtain ⟨_, hfac, _, _, _, _, _⟩ :=
    frame_form_factor σ hσ hm hMn hMb hM1 hPQ hHs hHdet hHQ hφ hker hC hD
  obtain ⟨resOrd, hresOrd, hmulOrd⟩ :=
    ord_aut_equiv hm hMn hMb hM1 hPQ hφ hker hC hD
  have hto : ∀ g : {g : GL (Fin (p * m)) F // P * g.val = g.val * P ∧ Q * g.val = g.val * Q},
      st σ g.1.val * H * g.1.val = H ↔
      st σ (resOrd g).1.val * (st σ φ * H * φ) * (resOrd g).1.val = st σ φ * H * φ := by
    intro g
    set u := resOrd g
    have hgφ : g.1.val * φ = φ * u.1.val := hresOrd g
    constructor
    · intro hHg
      calc st σ u.1.val * (st σ φ * H * φ) * u.1.val
          = st σ (φ * u.1.val) * H * (φ * u.1.val) := by
              rw [st_mul]; simp only [Matrix.mul_assoc]
        _ = st σ (g.1.val * φ) * H * (g.1.val * φ) := by rw [← hgφ]
        _ = st σ φ * (st σ g.1.val * H * g.1.val) * φ := by
              rw [st_mul]; simp only [Matrix.mul_assoc]
        _ = st σ φ * H * φ := by rw [hHg]
    · intro hHu
      have hgΦ : g.1.val * Φ = Φ * liftHom F p (Fin m) u.1.val := by
        have h1 : ∀ k : Fin p, ∀ w : Fin m → F,
            (g.1.val * Φ) *ᵥ ins k w = (Φ * liftHom F p (Fin m) u.1.val) *ᵥ ins k w := by
          intro k w
          have hXg : XP p M P * g.1.val = g.1.val * XP p M P :=
            Intw.XP p M (g.2.1 : Intw g.1.val P P)
          have hXkg : XP p M P ^ k.val * g.1.val = g.1.val * XP p M P ^ k.val :=
            Intw.pow (φ := g.1.val) hXg k.val
          rw [← mulVec_mulVec, ← mulVec_mulVec, liftHom_ins, WData.frameMap_ins,
            WData.frameMap_ins, mulVec_mulVec (M := g.1.val), ← hXkg, ← mulVec_mulVec,
            mulVec_mulVec (M := g.1.val), hgφ, ← mulVec_mulVec]
        exact ext_ins h1
      have hmid : st σ Φ * (st σ g.1.val * H * g.1.val) * Φ = st σ Φ * H * Φ := by
        calc st σ Φ * (st σ g.1.val * H * g.1.val) * Φ
            = st σ (g.1.val * Φ) * H * (g.1.val * Φ) := by
                rw [st_mul]; simp only [Matrix.mul_assoc]
          _ = st σ (liftHom F p (Fin m) u.1.val) * (st σ Φ * H * Φ) *
                liftHom F p (Fin m) u.1.val := by
                rw [hgΦ, st_mul]; simp only [Matrix.mul_assoc]
          _ = (liftHom F p (Fin m) (st σ u.1.val) * Jm p (st σ (tP p M C D))) *
                liftHom F p (Fin m) (st σ φ * H * φ) * liftHom F p (Fin m) u.1.val := by
                rw [st_liftHom, hfac]; simp only [Matrix.mul_assoc]
          _ = Jm p (st σ (tP p M C D)) *
                liftHom F p (Fin m) (st σ u.1.val * (st σ φ * H * φ) * u.1.val) := by
                rw [liftHom_st_mul_Jm σ M u.2.1 u.2.2, map_mul, map_mul]
                simp only [Matrix.mul_assoc]
          _ = st σ Φ * H * Φ := by rw [hHu, ← hfac]
      calc st σ g.1.val * H * g.1.val
          = st σ (Φ * Φinv) * (st σ g.1.val * H * g.1.val) * (Φ * Φinv) := by
              rw [hΦ1, st_one, Matrix.one_mul, Matrix.mul_one]
        _ = st σ Φinv * (st σ Φ * (st σ g.1.val * H * g.1.val) * Φ) * Φinv := by
              rw [st_mul]; simp only [Matrix.mul_assoc]
        _ = st σ Φinv * (st σ Φ * H * Φ) * Φinv := by rw [hmid]
        _ = st σ (Φ * Φinv) * H * (Φ * Φinv) := by
              rw [st_mul]; simp only [Matrix.mul_assoc]
        _ = H := by rw [hΦ1, st_one, Matrix.one_mul, Matrix.mul_one]
  let res : {g : GL (Fin (p * m)) F //
        P * g.val = g.val * P ∧ Q * g.val = g.val * Q ∧ st σ g.val * H * g.val = H} ≃
      {h : GL (Fin m) F //
        C * h.val = h.val * C ∧ D * h.val = h.val * D ∧
        st σ h.val * (st σ φ * H * φ) * h.val = st σ φ * H * φ} :=
    { toFun := fun g =>
        let u := resOrd ⟨g.1, g.2.1, g.2.2.1⟩
        ⟨u.1, u.2.1, u.2.2, (hto ⟨g.1, g.2.1, g.2.2.1⟩).1 g.2.2.2⟩
      invFun := fun u =>
        let g := resOrd.symm ⟨u.1, u.2.1, u.2.2.1⟩
        ⟨g.1, g.2.1, g.2.2, (hto g).2 (by
          have heq : resOrd g = ⟨u.1, u.2.1, u.2.2.1⟩ := resOrd.apply_symm_apply _
          rw [heq]; exact u.2.2.2)⟩
      left_inv := fun g => by
        apply Subtype.ext
        change (resOrd.symm (resOrd ⟨g.1, g.2.1, g.2.2.1⟩)).1 = g.1
        rw [resOrd.symm_apply_apply]
      right_inv := fun u => by
        apply Subtype.ext
        change (resOrd (resOrd.symm ⟨u.1, u.2.1, u.2.2.1⟩)).1 = u.1
        rw [resOrd.apply_symm_apply] }
  refine ⟨res, fun g => hresOrd ⟨g.1, g.2.1, g.2.2.1⟩, fun g₁ g₂ g₃ hg =>
    hmulOrd ⟨g₁.1, g₁.2.1, g₁.2.2.1⟩ ⟨g₂.1, g₂.2.1, g₂.2.2.1⟩ ⟨g₃.1, g₃.2.1, g₃.2.2.1⟩ hg⟩

theorem form_surj (σ : F →+* F) (hσ : ∀ x, σ (σ x) = x) (hm : 0 < m) {M : ℕ}
    (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M) {C D H_W : Matrix (Fin m) (Fin m) F}
    (hCD : C * D = D * C)
    (hHWs : st σ H_W = H_W) (hHWdet : H_W.det ≠ 0) (hHWD : H_W * D = st σ C * H_W) :
    ∃ (P Q H : Matrix (Fin (p * m)) (Fin (p * m)) F) (φ : Matrix (Fin (p * m)) (Fin m) F),
      P * Q - Q * P = 1 ∧
      (st σ H = H ∧ H.det ≠ 0 ∧ H * Q = st σ P * H) ∧
      (Function.Injective φ.mulVec ∧
        ∀ v : Fin (p * m) → F, LP p M P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v) ∧
      P ^ p * φ = φ * C ∧ Q ^ p * φ = φ * D ∧
      st σ φ * H * φ = H_W := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hCD' : Commute C D := hCD
  let e : Fin (p * m) ≃ Fin p × Fin m := finProdFinEquiv.symm
  let P := permEinv (F := F) e * Pt p M C D * permE (F := F) e
  let Q := permEinv (F := F) e * Qt p M C D * permE (F := F) e
  let φ₀ : Matrix (Fin (p * m)) (Fin m) F :=
    Matrix.of fun i j => if e i = (fin0 p, j) then 1 else 0
  obtain ⟨hPQ, hker, hPC, hQD, hφ₀_mulVec⟩ := model_surj_core hm hMb hM1 hCD
  have hφ₀_mv : ∀ w : Fin m → F, φ₀ *ᵥ w = fun i => ins (fin0 p) w (e i) := hφ₀_mulVec
  have r2 : st σ C * H_W = H_W * D := hHWD.symm
  have r1 : st σ D * H_W = H_W * C := by
    have h' := congrArg (st σ) hHWD
    rw [st_mul, st_mul, st_st σ hσ, hHWs] at h'
    exact h'
  set J := Jm p (st σ (tP p M C D))
  set H_model := J * liftHom F p (Fin m) H_W
  let H : Matrix (Fin (p * m)) (Fin (p * m)) F :=
    permEinv (F := F) e * H_model * permE (F := F) e
  have hHs : st σ H = H := by
    have h1 : st σ H_model = H_model := st_J_lift σ hσ r1 r2 hHWs
    show st σ (permEinv (F := F) e * H_model * permE (F := F) e) =
      permEinv (F := F) e * H_model * permE (F := F) e
    rw [st_mul, st_mul, st_permE, st_permEinv, h1, ← Matrix.mul_assoc]
  have hHdet : H.det ≠ 0 := by
    show (permEinv (F := F) e * H_model * permE (F := F) e).det ≠ 0
    rw [det_permEinv_conj]
    exact (det_J_lift_ne_zero_iff (isNilpotent_st_tP hMb hCD' σ)).2 hHWdet
  have hHQ : H * Q = st σ P * H := by
    have hmodel : H_model * Qt p M C D = st σ (Pt p M C D) * H_model := by
      obtain ⟨-, i2⟩ := model_intw (p := p) (M := M) r1 r2
      show (J * liftHom F p (Fin m) H_W) * Qt p M C D =
        st σ (Pt p M C D) * (J * liftHom F p (Fin m) H_W)
      rw [Matrix.mul_assoc, ← i2, ← Matrix.mul_assoc, J_Qt σ hMb hCD', Matrix.mul_assoc]
    have hstP : st σ P = permEinv (F := F) e * st σ (Pt p M C D) * permE (F := F) e := by
      show st σ (permEinv (F := F) e * Pt p M C D * permE (F := F) e) = _
      rw [st_mul, st_mul, st_permE, st_permEinv, Matrix.mul_assoc]
    rw [hstP]
    calc (permEinv (F := F) e * H_model * permE (F := F) e) *
          (permEinv (F := F) e * Qt p M C D * permE (F := F) e)
        = permEinv (F := F) e * H_model * (permE (F := F) e * permEinv (F := F) e) *
            Qt p M C D * permE (F := F) e := by simp only [Matrix.mul_assoc]
      _ = permEinv (F := F) e * (H_model * Qt p M C D) * permE (F := F) e := by
            rw [permE_mul_permEinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = permEinv (F := F) e * (st σ (Pt p M C D) * H_model) * permE (F := F) e := by
            rw [hmodel]
      _ = permEinv (F := F) e * st σ (Pt p M C D) *
            (permE (F := F) e * permEinv (F := F) e) * H_model * permE (F := F) e := by
            rw [permE_mul_permEinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (permEinv (F := F) e * st σ (Pt p M C D) * permE (F := F) e) *
            (permEinv (F := F) e * H_model * permE (F := F) e) := by
            simp only [Matrix.mul_assoc]
  have hHφ : H * φ₀ = φ₀ * H_W := by
    apply matrix_eq_of_mulVec
    intro w
    rw [← mulVec_mulVec w H φ₀, ← mulVec_mulVec w φ₀ H_W]
    change (permEinv (F := F) e * H_model * permE (F := F) e) *ᵥ (φ₀ *ᵥ w) = φ₀ *ᵥ (H_W *ᵥ w)
    rw [permE_conj_mulVec]
    have hcomp : (φ₀ *ᵥ w) ∘ e.symm = ins (fin0 p) w := by
      ext x; simp only [Function.comp_apply, hφ₀_mv, e.apply_symm_apply]
    rw [hcomp, show H_model = bdiag (fun j : Fin p => gP (st σ (tP p M C D)) j.val * H_W)
          from J_lift_eq (st σ (tP p M C D)), bdiag_ins]
    rw [show (fin0 p).val = 0 from rfl, gP_zero, Matrix.one_mul, hφ₀_mv]
  have hφ_orth : st σ φ₀ * φ₀ = 1 := by
    ext a b
    simp only [Matrix.mul_apply, st_apply, φ₀, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm (fin0 p, a))]
    · rw [show (if e (e.symm (fin0 p, a)) = (fin0 p, a) then (1 : F) else 0) = 1 by simp,
        map_one, one_mul]
      simp
    · intro i _ hi
      have hne : e i ≠ (fin0 p, a) := fun h => hi (by rw [← h, e.symm_apply_apply])
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hHW_eq : st σ φ₀ * H * φ₀ = H_W := by
    rw [Matrix.mul_assoc, hHφ, ← Matrix.mul_assoc, hφ_orth, Matrix.one_mul]
  exact ⟨P, Q, H, φ₀, hPQ, ⟨hHs, hHdet, hHQ⟩, hker, hPC, hQD, hHW_eq⟩

theorem sym_two_alt_iff (hm : 0 < m) (hp2 : ringChar F = 2) {M : ℕ}
    (hMn : ∀ x : Matrix (Fin (p * m)) (Fin (p * m)) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M)
    {P Q H : Matrix (Fin (p * m)) (Fin (p * m)) F}
    {φ : Matrix (Fin (p * m)) (Fin m) F}
    {C D : Matrix (Fin m) (Fin m) F}
    (hPQ : P * Q - Q * P = 1)
    (hHs : (H.map (RingHom.id F))ᵀ = H) (hHdet : H.det ≠ 0)
    (hHQ : H * Q = (P.map (RingHom.id F))ᵀ * H)
    (hφ : Function.Injective φ.mulVec)
    (hker : ∀ v, LP p M P Q *ᵥ v = 0 ↔ ∃ w, φ *ᵥ w = v)
    (hC : P ^ p * φ = φ * C) (hD : Q ^ p * φ = φ * D) :
    ((∃ g : GL (Fin (p * m)) F, g.valᵀ * g.val = H) ↔
      (∃ h : GL (Fin m) F, h.valᵀ * h.val = φᵀ * H * φ)) ∧
    ((∀ x : Fin (p * m) → F, x ⬝ᵥ (H *ᵥ x) = 0) ↔
      (∀ y : Fin m → F, y ⬝ᵥ ((φᵀ * H * φ) *ᵥ y) = 0)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin (p * m)) := ⟨⟨0, Nat.mul_pos hp.out.pos hm⟩⟩
  obtain ⟨hCD, _, hHW_st, hHW_det, r2, r1, hgood⟩ :=
    frame_form_factor (RingHom.id F) (fun _ => rfl) hm hMn hMb hM1
      hPQ hHs hHdet hHQ hφ hker hC hD
  have hcls := cls_two hMb hCD hp2 (st (RingHom.id F) φ * H * φ) r1 r2.symm
  rw [one_smul] at hcls
  have hG_iff : Good (RingHom.id F) H ↔ Good (RingHom.id F) (φᵀ * H * φ) := by
    rw [hgood, hcls, st_id_rect]
  have h1 : (∃ g : GL (Fin (p * m)) F, g.valᵀ * g.val = H) ↔
      (∃ h : GL (Fin m) F, h.valᵀ * h.val = φᵀ * H * φ) := by
    simpa only [Good, st_id_rect] using hG_iff
  refine ⟨h1, ?_⟩
  have hHs' : Hᵀ = H := by rw [← st_id_rect]; exact hHs
  rw [st_id_rect] at hHW_st hHW_det
  have hne_iff : (∃ x : Fin (p * m) → F, x ⬝ᵥ (H *ᵥ x) ≠ 0) ↔
      (∃ y : Fin m → F, y ⬝ᵥ ((φᵀ * H * φ) *ᵥ y) ≠ 0) := by
    have ha := good_id_two_iff hp2 H
    have hb := good_id_two_iff hp2 (φᵀ * H * φ)
    constructor
    · intro hx
      exact (hb.1 (hG_iff.1 (ha.2 ⟨hHs', hHdet, hx⟩))).2.2
    · intro hy
      exact (ha.1 (hG_iff.2 (hb.2 ⟨hHW_st, hHW_det, hy⟩))).2.2
  constructor
  · intro hx y
    by_contra hy
    obtain ⟨x, hxn⟩ := hne_iff.2 ⟨y, hy⟩
    exact hxn (hx x)
  · intro hy x
    by_contra hx
    obtain ⟨y, hyn⟩ := hne_iff.1 ⟨x, hx⟩
    exact hyn (hy y)

end ReductionPos

/-! ## Complete statement of Proposition 21 (all `m ≥ 0`, all three settings) -/

/-- Matrix-level Proposition 21 over any finite field `F` of characteristic
`p = ringChar F`, for all `m : ℕ` (including `m = 0`) and all three settings
(`ord`, `sym` odd `p` and `p = 2`, `herm`); the compared signature proves
existence of a `GL`-equivariant operator `L` with `L^p = L` and the stated
kernel-reduction properties, instantiated in the proof for `m > 0` by `LP p M`. -/
theorem weyl_canonical_reduction (F : Type) [Field F] [Fintype F]
    [DecidableEq F] :
    (∀ (n : ℕ) (P Q : Matrix (Fin n) (Fin n) F),
      P * Q - Q * P = 1 → ringChar F ∣ n) ∧
    (∀ m : ℕ,
      ∃ L : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F →
          Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F →
          Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F,
        (∀ (P Q P' Q' : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F)
            (g : GL (Fin (ringChar F * m)) F),
          P' * g.val = g.val * P → Q' * g.val = g.val * Q →
          L P' Q' * g.val = g.val * L P Q) ∧
        (∀ P Q, P * Q - Q * P = 1 → L P Q ^ ringChar F = L P Q) ∧
        (∀ P Q, P * Q - Q * P = 1 →
          ∃ (φ : Matrix (Fin (ringChar F * m)) (Fin m) F)
            (C D : Matrix (Fin m) (Fin m) F),
            (Function.Injective φ.mulVec ∧
              ∀ v : Fin (ringChar F * m) → F, L P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v) ∧
            C * D = D * C ∧
            P ^ ringChar F * φ = φ * C ∧ Q ^ ringChar F * φ = φ * D) ∧
        (∀ (P₁ Q₁ P₂ Q₂ : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F)
            (φ₁ φ₂ : Matrix (Fin (ringChar F * m)) (Fin m) F)
            (C₁ D₁ C₂ D₂ : Matrix (Fin m) (Fin m) F),
          P₁ * Q₁ - Q₁ * P₁ = 1 → P₂ * Q₂ - Q₂ * P₂ = 1 →
          (Function.Injective φ₁.mulVec ∧
            ∀ v : Fin (ringChar F * m) → F, L P₁ Q₁ *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ₁ *ᵥ w = v) →
          (Function.Injective φ₂.mulVec ∧
            ∀ v : Fin (ringChar F * m) → F, L P₂ Q₂ *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ₂ *ᵥ w = v) →
          P₁ ^ ringChar F * φ₁ = φ₁ * C₁ → Q₁ ^ ringChar F * φ₁ = φ₁ * D₁ →
          P₂ ^ ringChar F * φ₂ = φ₂ * C₂ → Q₂ ^ ringChar F * φ₂ = φ₂ * D₂ →
          ((∃ g : GL (Fin (ringChar F * m)) F,
              P₂ * g.val = g.val * P₁ ∧ Q₂ * g.val = g.val * Q₁) ↔
            (∃ h : GL (Fin m) F,
              C₂ * h.val = h.val * C₁ ∧ D₂ * h.val = h.val * D₁))) ∧
        (∀ C D : Matrix (Fin m) (Fin m) F, C * D = D * C →
          ∃ (P Q : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F)
            (φ : Matrix (Fin (ringChar F * m)) (Fin m) F),
            P * Q - Q * P = 1 ∧
            (Function.Injective φ.mulVec ∧
              ∀ v : Fin (ringChar F * m) → F, L P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v) ∧
            P ^ ringChar F * φ = φ * C ∧ Q ^ ringChar F * φ = φ * D) ∧
        (∀ (P Q : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F)
            (φ : Matrix (Fin (ringChar F * m)) (Fin m) F)
            (C D : Matrix (Fin m) (Fin m) F),
          P * Q - Q * P = 1 →
          (Function.Injective φ.mulVec ∧
            ∀ v : Fin (ringChar F * m) → F, L P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v) →
          P ^ ringChar F * φ = φ * C → Q ^ ringChar F * φ = φ * D →
          ∃ res : {g : GL (Fin (ringChar F * m)) F //
              P * g.val = g.val * P ∧ Q * g.val = g.val * Q} ≃
            {h : GL (Fin m) F // C * h.val = h.val * C ∧ D * h.val = h.val * D},
            (∀ g, g.1.val * φ = φ * (res g).1.val) ∧
            (∀ g₁ g₂ g₃, g₁.1 * g₂.1 = g₃.1 → (res g₁).1 * (res g₂).1 = (res g₃).1)) ∧
        (∀ (σ : F →+* F), (∀ x, σ (σ x) = x) →
          (∀ P Q H, P * Q - Q * P = 1 →
            ((H.map σ)ᵀ = H ∧ H.det ≠ 0 ∧ H * Q = (P.map σ)ᵀ * H) →
            ∃ (φ : Matrix (Fin (ringChar F * m)) (Fin m) F)
              (C D : Matrix (Fin m) (Fin m) F),
              (Function.Injective φ.mulVec ∧
                ∀ v : Fin (ringChar F * m) → F, L P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v) ∧
              C * D = D * C ∧
              P ^ ringChar F * φ = φ * C ∧ Q ^ ringChar F * φ = φ * D ∧
              ((((φ.map σ)ᵀ * H * φ).map σ)ᵀ = (φ.map σ)ᵀ * H * φ ∧
                ((φ.map σ)ᵀ * H * φ).det ≠ 0 ∧
                ((φ.map σ)ᵀ * H * φ) * D = (C.map σ)ᵀ * ((φ.map σ)ᵀ * H * φ))) ∧
          (∀ (P₁ Q₁ H₁ P₂ Q₂ H₂ : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F)
              (φ₁ φ₂ : Matrix (Fin (ringChar F * m)) (Fin m) F)
              (C₁ D₁ C₂ D₂ : Matrix (Fin m) (Fin m) F),
            P₁ * Q₁ - Q₁ * P₁ = 1 →
            ((H₁.map σ)ᵀ = H₁ ∧ H₁.det ≠ 0 ∧ H₁ * Q₁ = (P₁.map σ)ᵀ * H₁) →
            P₂ * Q₂ - Q₂ * P₂ = 1 →
            ((H₂.map σ)ᵀ = H₂ ∧ H₂.det ≠ 0 ∧ H₂ * Q₂ = (P₂.map σ)ᵀ * H₂) →
            (Function.Injective φ₁.mulVec ∧
              ∀ v : Fin (ringChar F * m) → F,
                L P₁ Q₁ *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ₁ *ᵥ w = v) →
            (Function.Injective φ₂.mulVec ∧
              ∀ v : Fin (ringChar F * m) → F,
                L P₂ Q₂ *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ₂ *ᵥ w = v) →
            P₁ ^ ringChar F * φ₁ = φ₁ * C₁ → Q₁ ^ ringChar F * φ₁ = φ₁ * D₁ →
            P₂ ^ ringChar F * φ₂ = φ₂ * C₂ → Q₂ ^ ringChar F * φ₂ = φ₂ * D₂ →
            ((∃ g : GL (Fin (ringChar F * m)) F,
                P₂ * g.val = g.val * P₁ ∧ Q₂ * g.val = g.val * Q₁ ∧
                (g.val.map σ)ᵀ * H₂ * g.val = H₁) ↔
              (∃ h : GL (Fin m) F,
                C₂ * h.val = h.val * C₁ ∧ D₂ * h.val = h.val * D₁ ∧
                (h.val.map σ)ᵀ * ((φ₂.map σ)ᵀ * H₂ * φ₂) * h.val =
                  (φ₁.map σ)ᵀ * H₁ * φ₁))) ∧
          (∀ (C D H_W : Matrix (Fin m) (Fin m) F),
            C * D = D * C →
            ((H_W.map σ)ᵀ = H_W ∧ H_W.det ≠ 0 ∧ H_W * D = (C.map σ)ᵀ * H_W) →
            ∃ (P Q H : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F)
              (φ : Matrix (Fin (ringChar F * m)) (Fin m) F),
              P * Q - Q * P = 1 ∧
              ((H.map σ)ᵀ = H ∧ H.det ≠ 0 ∧ H * Q = (P.map σ)ᵀ * H) ∧
              (Function.Injective φ.mulVec ∧
                ∀ v : Fin (ringChar F * m) → F,
                  L P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v) ∧
              P ^ ringChar F * φ = φ * C ∧ Q ^ ringChar F * φ = φ * D ∧
              (φ.map σ)ᵀ * H * φ = H_W) ∧
          (∀ (P Q H : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F)
              (φ : Matrix (Fin (ringChar F * m)) (Fin m) F)
              (C D : Matrix (Fin m) (Fin m) F),
            P * Q - Q * P = 1 →
            ((H.map σ)ᵀ = H ∧ H.det ≠ 0 ∧ H * Q = (P.map σ)ᵀ * H) →
            (Function.Injective φ.mulVec ∧
              ∀ v : Fin (ringChar F * m) → F, L P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v) →
            P ^ ringChar F * φ = φ * C → Q ^ ringChar F * φ = φ * D →
            ∃ res : {g : GL (Fin (ringChar F * m)) F //
                P * g.val = g.val * P ∧ Q * g.val = g.val * Q ∧
                (g.val.map σ)ᵀ * H * g.val = H} ≃
              {h : GL (Fin m) F //
                C * h.val = h.val * C ∧ D * h.val = h.val * D ∧
                (h.val.map σ)ᵀ * ((φ.map σ)ᵀ * H * φ) * h.val =
                  (φ.map σ)ᵀ * H * φ},
              (∀ g, g.1.val * φ = φ * (res g).1.val) ∧
              (∀ g₁ g₂ g₃, g₁.1 * g₂.1 = g₃.1 →
                (res g₁).1 * (res g₂).1 = (res g₃).1))) ∧
        (∀ q : ℕ, Fintype.card F = q ^ 2 →
          (∃ σ : F →+* F, (∀ x, σ x = x ^ q) ∧ (∀ x, σ (σ x) = x)) ∧
          (∀ (r : ℕ) (H : Matrix (Fin r) (Fin r) F),
            (H.map (fun x => x ^ q))ᵀ = H → H.det ≠ 0 →
            ∃ g : GL (Fin r) F, (g.val.map (fun x => x ^ q))ᵀ * g.val = H)) ∧
        (ringChar F ≠ 2 →
          (∏ i ∈ Finset.range (ringChar F), (-1 : F) ^ i * (Nat.factorial i : F)) ≠ 0 ∧
          ∀ (P Q H : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F)
            (φ : Matrix (Fin (ringChar F * m)) (Fin m) F)
            (C D : Matrix (Fin m) (Fin m) F),
          P * Q - Q * P = 1 →
          ((H.map (RingHom.id F))ᵀ = H ∧ H.det ≠ 0 ∧ H * Q = (P.map (RingHom.id F))ᵀ * H) →
          (Function.Injective φ.mulVec ∧
            ∀ v : Fin (ringChar F * m) → F, L P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v) →
          P ^ ringChar F * φ = φ * C → Q ^ ringChar F * φ = φ * D →
          ((∃ g : GL (Fin (ringChar F * m)) F, g.valᵀ * g.val = H) ↔
            (∃ h : GL (Fin m) F,
              h.valᵀ * ((∏ i ∈ Finset.range (ringChar F), (-1 : F) ^ i * (Nat.factorial i : F)) •
                (1 : Matrix (Fin m) (Fin m) F)) * h.val = φᵀ * H * φ))) ∧
        (ringChar F = 2 →
          ∀ (P Q H : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F)
            (φ : Matrix (Fin (ringChar F * m)) (Fin m) F)
            (C D : Matrix (Fin m) (Fin m) F),
          P * Q - Q * P = 1 →
          ((H.map (RingHom.id F))ᵀ = H ∧ H.det ≠ 0 ∧ H * Q = (P.map (RingHom.id F))ᵀ * H) →
          (Function.Injective φ.mulVec ∧
            ∀ v : Fin (ringChar F * m) → F, L P Q *ᵥ v = 0 ↔ ∃ w : Fin m → F, φ *ᵥ w = v) →
          P ^ ringChar F * φ = φ * C → Q ^ ringChar F * φ = φ * D →
          (((∃ g : GL (Fin (ringChar F * m)) F, g.valᵀ * g.val = H) ↔
              (∃ h : GL (Fin m) F, h.valᵀ * h.val = φᵀ * H * φ)) ∧
            ((∀ x : Fin (ringChar F * m) → F, x ⬝ᵥ (H *ᵥ x) = 0) ↔
              (∀ y : Fin m → F, y ⬝ᵥ ((φᵀ * H * φ) *ᵥ y) = 0))))) := by
  have hchar : CharP F (ringChar F) := ringChar.charP F
  have hp : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have hδ_eq : (∏ i ∈ Finset.range (ringChar F), (-1 : F) ^ i * (Nat.factorial i : F)) =
      deltaT F (ringChar F) :=
    prod_neg_one_pow_factorial_eq_deltaT F (ringChar F)
  have hδ_ne : (∏ i ∈ Finset.range (ringChar F), (-1 : F) ^ i * (Nat.factorial i : F)) ≠ 0 := by
    rw [hδ_eq]; exact deltaT_ne_zero (F := F) (p := ringChar F)
  have hherm : ∀ q : ℕ, Fintype.card F = q ^ 2 →
      (∃ σ : F →+* F, (∀ x, σ x = x ^ q) ∧ (∀ x, σ (σ x) = x)) ∧
      (∀ (r : ℕ) (H : Matrix (Fin r) (Fin r) F),
        (H.map (fun x => x ^ q))ᵀ = H → H.det ≠ 0 →
        ∃ g : GL (Fin r) F, (g.val.map (fun x => x ^ q))ᵀ * g.val = H) := by
    intro q hq
    refine ⟨⟨Forms.conj hq, fun _ => rfl, Forms.conj_conj hq⟩, fun r H hH hdet => ?_⟩
    exact (good_herm_iff hq H).2 ⟨hH, hdet⟩
  refine ⟨fun n P Q h => ringChar_dvd_of_commutator_eq_one P Q h, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- Degenerate dimension `m = 0`: every `0 × 0` matrix and `GL 0` is a subsingleton.
    have : Subsingleton (Fin (ringChar F * 0) → F) :=
      ⟨fun _ _ => funext fun i => absurd i.2 (by simp)⟩
    have : Subsingleton (Matrix (Fin (ringChar F * 0)) (Fin (ringChar F * 0)) F) :=
      ⟨fun _ _ => Matrix.ext fun i _ => absurd i.2 (by simp)⟩
    have : Subsingleton (Matrix (Fin (ringChar F * 0)) (Fin 0) F) :=
      ⟨fun _ _ => Matrix.ext fun i _ => absurd i.2 (by simp)⟩
    have hdet0 : ∀ A : Matrix (Fin (ringChar F * 0)) (Fin (ringChar F * 0)) F, A.det ≠ 0 := by
      intro A
      rw [Subsingleton.elim A 1, Matrix.det_one]
      exact one_ne_zero
    have hdet0' : ∀ A : Matrix (Fin 0) (Fin 0) F, A.det ≠ 0 := by
      intro A
      rw [Subsingleton.elim A 1, Matrix.det_one]
      exact one_ne_zero
    refine ⟨fun _ _ => 0,
      fun _ _ _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ => ⟨0, 0, 0,
        ⟨fun _ _ _ => Subsingleton.elim _ _,
          fun v => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩⟩,
        Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ⟨fun _ => ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
          fun _ => ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩,
      fun _ _ _ => ⟨0, 0, 0, Subsingleton.elim _ _,
        ⟨fun _ _ _ => Subsingleton.elim _ _,
          fun v => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩⟩,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun _ _ _ _ _ _ _ _ _ =>
        ⟨{ toFun := fun _ => ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
           invFun := fun _ => ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
           left_inv := fun _ => Subtype.ext (Units.ext (Subsingleton.elim _ _))
           right_inv := fun _ => Subtype.ext (Units.ext (Subsingleton.elim _ _)) },
          fun _ => Subsingleton.elim _ _, fun _ _ _ _ => Units.ext (Subsingleton.elim _ _)⟩,
      fun σ _ =>
        ⟨fun _ _ H _ _ => ⟨0, 0, 0,
            ⟨fun _ _ _ => Subsingleton.elim _ _,
              fun v => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩⟩,
            Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
            Subsingleton.elim _ _, hdet0' _, Subsingleton.elim _ _⟩,
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            ⟨fun _ => ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
              fun _ => ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩,
          fun _ _ _ _ _ => ⟨0, 0, 1, 0, Subsingleton.elim _ _,
            ⟨Subsingleton.elim _ _, hdet0 _, Subsingleton.elim _ _⟩,
            ⟨fun _ _ _ => Subsingleton.elim _ _,
              fun v => ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩⟩,
            Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
          fun _ _ _ _ _ _ _ _ _ _ _ =>
            ⟨{ toFun := fun _ => ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _,
                  Subsingleton.elim _ _⟩
               invFun := fun _ => ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _,
                  Subsingleton.elim _ _⟩
               left_inv := fun _ => Subtype.ext (Units.ext (Subsingleton.elim _ _))
               right_inv := fun _ => Subtype.ext (Units.ext (Subsingleton.elim _ _)) },
              fun _ => Subsingleton.elim _ _, fun _ _ _ _ => Units.ext (Subsingleton.elim _ _)⟩⟩,
      hherm,
      fun _ => ⟨hδ_ne, fun _ _ _ _ _ _ _ _ _ _ _ =>
        ⟨fun _ => ⟨1, Subsingleton.elim _ _⟩, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ _ =>
        ⟨⟨fun _ => ⟨1, Subsingleton.elim _ _⟩, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩,
          ⟨fun _ y => by rw [Subsingleton.elim y 0]; simp,
            fun _ x => by rw [Subsingleton.elim x 0]; simp⟩⟩⟩
  · -- Positive dimension `m > 0`: canonical `L = LP p M` with pigeonhole exponent `M = N!`.
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have : Nonempty (Fin (ringChar F * m)) := ⟨⟨0, Nat.mul_pos hp.out.pos hm⟩⟩
    set N := Fintype.card (Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F) +
      Fintype.card (Matrix (Fin (ringChar F) × Fin m) (Fin (ringChar F) × Fin m) F) +
      Fintype.card (Matrix (Fin m) (Fin m) F)
    set M := N.factorial
    have hM1 : 1 ≤ M := Nat.factorial_pos N
    have hMn : ∀ x : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F,
        x ^ ringChar F ^ (2 * M) = x ^ ringChar F ^ M :=
      pow_pow_two_factorial (ringChar F) (by omega)
    have hMb : ∀ x : Matrix (Fin m) (Fin m) F,
        x ^ ringChar F ^ (2 * M) = x ^ ringChar F ^ M :=
      pow_pow_two_factorial (ringChar F) (by omega)
    refine ⟨fun P Q => LP (ringChar F) M P Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hherm, ?_, ?_⟩
    · intro P Q P' Q' g hP hQ
      exact Intw.LP (ringChar F) M (hP : Intw g.val P' P) (hQ : Intw g.val Q' Q)
    · intro P Q hPQ
      exact (wdata_of_weyl hMn hM1 hPQ).L_pow_eq
    · intro P Q hPQ
      exact ord_exists_frame hm hMn hM1 hPQ
    · intro P₁ Q₁ P₂ Q₂ φ₁ φ₂ C₁ D₁ C₂ D₂ hPQ₁ hPQ₂ hφ₁ hφ₂ hC₁ hD₁ hC₂ hD₂
      exact ord_iso_iff hm hMn hMb hM1 hPQ₁ hPQ₂ hφ₁.1 hφ₁.2 hφ₂.1 hφ₂.2 hC₁ hD₁ hC₂ hD₂
    · intro C D hCD
      obtain ⟨hPQ, hker, hPC, hQD, _⟩ := model_surj_core (p := ringChar F) hm hMb hM1 hCD
      exact ⟨_, _, _, hPQ, hker, hPC, hQD⟩
    · intro P Q φ C D hPQ hφ hC hD
      exact ord_aut_equiv hm hMn hMb hM1 hPQ hφ.1 hφ.2 hC hD
    · intro σ hσ
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro P Q H hPQ ⟨hHs, hHdet, hHQ⟩
        obtain ⟨φ, C, D, hker, hCD, hC, hD⟩ := ord_exists_frame hm hMn hM1 hPQ
        obtain ⟨_, _, hHW_st, hHW_det, hHWD, _, _⟩ :=
          frame_form_factor σ hσ hm hMn hMb hM1 hPQ hHs hHdet hHQ hker.1 hker.2 hC hD
        exact ⟨φ, C, D, hker, hCD, hC, hD, hHW_st, hHW_det, hHWD⟩
      · intro P₁ Q₁ H₁ P₂ Q₂ H₂ φ₁ φ₂ C₁ D₁ C₂ D₂ hPQ₁ hF₁ hPQ₂ hF₂ hφ₁ hφ₂ hC₁ hD₁ hC₂ hD₂
        exact form_iso_iff σ hσ hm hMn hMb hM1 hPQ₁ hF₁.1 hF₁.2.1 hF₁.2.2
          hPQ₂ hF₂.1 hF₂.2.1 hF₂.2.2 hφ₁.1 hφ₁.2 hφ₂.1 hφ₂.2 hC₁ hD₁ hC₂ hD₂
      · intro C D H_W hCD ⟨hHWs, hHWdet, hHWD⟩
        exact form_surj σ hσ hm hMb hM1 hCD hHWs hHWdet hHWD
      · intro P Q H φ C D hPQ ⟨hHs, hHdet, hHQ⟩ hφ hC hD
        exact form_aut_equiv σ hσ hm hMn hMb hM1 hPQ hHs hHdet hHQ hφ.1 hφ.2 hC hD
    · intro hp2
      refine ⟨hδ_ne, fun P Q H φ C D hPQ ⟨hHs, hHdet, hHQ⟩ hφ hC hD => ?_⟩
      obtain ⟨hCD, _, _, _, r2, r1, hgood⟩ :=
        frame_form_factor (RingHom.id F) (fun _ => rfl) hm hMn hMb hM1
          hPQ hHs hHdet hHQ hφ.1 hφ.2 hC hD
      have hcls := cls_odd hMb hCD hp2 (st (RingHom.id F) φ * H * φ) r1 r2.symm
      rw [hδ_eq]
      have hG : Good (RingHom.id F) H ↔
          Good (RingHom.id F) (deltaT F (ringChar F) • (φᵀ * H * φ)) := by
        rw [hgood, hcls, st_id_rect]
      rw [good_id_delta_iff (deltaT_ne_zero (F := F) (p := ringChar F))] at hG
      simpa only [Good, st_id_rect] using hG
    · intro hp2 P Q H φ C D hPQ ⟨hHs, hHdet, hHQ⟩ hφ hC hD
      exact sym_two_alt_iff hm hp2 hMn hMb hM1 hPQ hHs hHdet hHQ hφ.1 hφ.2 hC hD

end WeylTransferFiniteFields.Proofs
