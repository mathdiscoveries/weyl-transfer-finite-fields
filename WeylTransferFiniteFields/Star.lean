/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Structure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

/-!
# The σ-adjoint and the intertwiner `J`

For a ring endomorphism `σ` of `F` put `st σ A = (A.map σ)ᵀ`; it reverses
products. For a commuting pair `(C,D)` on nonempty finite `β` over a field of prime
characteristic `p`, take `M` satisfying `x ^ p ^ (2*M) = x ^ p ^ M` for all square matrices on `β`.
For the resulting model pair with `t = tP p M C D`, the block-diagonal matrix
`J = bdiag (k ↦ ∏_{j=1}^{k} (t* - j))` satisfies
* `J * Pt(D*, C*) = (Qt C D)* * J` and
* `J * Qt(D*, C*) = (Pt C D)* * J` (`J_Pt`, `J_Qt`).

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix Finset Polynomial

section St

variable {F : Type*} [Field F] (σ : F →+* F) {α β γ : Type*} [Fintype α] [Fintype β]
  [Fintype γ]

/-- The σ-adjoint `(A.map σ)ᵀ`. -/
def st (A : Matrix α β F) : Matrix β α F := (A.map σ)ᵀ

omit [Fintype α] [Fintype β] in
@[simp] theorem st_apply (A : Matrix α β F) (i : β) (j : α) : st σ A i j = σ (A j i) := rfl

omit [Fintype α] [Fintype γ] in
theorem st_mul (A : Matrix α β F) (B : Matrix β γ F) : st σ (A * B) = st σ B * st σ A := by
  simp only [st, Matrix.map_mul, transpose_mul]

omit [Fintype α] [Fintype β] in
theorem st_add (A B : Matrix α β F) : st σ (A + B) = st σ A + st σ B := by
  ext i j; simp

omit [Fintype α] [Fintype β] in
theorem st_sub (A B : Matrix α β F) : st σ (A - B) = st σ A - st σ B := by
  ext i j; simp

omit [Fintype α] [Fintype β] in
theorem st_neg (A : Matrix α β F) : st σ (-A) = -st σ A := by
  ext i j; simp

omit [Fintype α] [Fintype β] in
@[simp] theorem st_zero : st σ (0 : Matrix α β F) = 0 := by
  ext i j; simp

omit [Fintype α] [Fintype β] in
theorem st_smul (c : F) (A : Matrix α β F) : st σ (c • A) = σ c • st σ A := by
  ext i j; simp

omit [Fintype α] [Fintype β] in
theorem st_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix α β F) :
    st σ (∑ i ∈ s, f i) = ∑ i ∈ s, st σ (f i) := by
  ext i j; simp [Matrix.sum_apply, map_sum]

omit [Fintype α] [Fintype β] in
theorem st_st (hσ : ∀ x, σ (σ x) = x) (A : Matrix α β F) : st σ (st σ A) = A := by
  ext i j; simp [hσ]

variable [DecidableEq α]

omit [Fintype α] in
@[simp] theorem st_one : st σ (1 : Matrix α α F) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [one_apply, h, Ne.symm h]

omit [DecidableEq α] in
theorem st_natCast_smul (n : ℕ) (A : Matrix α α F) :
    st σ ((n : F) • A) = (n : F) • st σ A := by
  rw [st_smul, map_natCast]

theorem st_pow (A : Matrix α α F) (n : ℕ) : st σ (A ^ n) = st σ A ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, st_mul, ih, ← pow_succ']

theorem det_st (A : Matrix α α F) : (st σ A).det = σ A.det := by
  rw [st, det_transpose, RingHom.map_det]; rfl

omit [DecidableEq α] in
theorem st_commute {A B : Matrix α α F} (h : Commute A B) : Commute (st σ A) (st σ B) := by
  unfold Commute SemiconjBy
  rw [← st_mul, ← st_mul, h.eq]

theorem st_isNilpotent {A : Matrix α α F} (h : IsNilpotent A) : IsNilpotent (st σ A) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [← st_pow, hn, st_zero]⟩

variable (p M : ℕ)

theorem st_aP (c : Matrix α α F) : st σ (aP p M c) = aP p M (st σ c) := st_pow _ _ _

theorem st_uP (c : Matrix α α F) : st σ (uP p M c) = uP p M (st σ c) := by
  rw [uP, uP, st_sub, st_pow]

theorem st_tP (c d : Matrix α α F) : st σ (tP p M c d) = tP p M (st σ d) (st σ c) := by
  simp only [tP, st_neg, st_sum, st_pow, st_mul, st_uP]

end St

/-! ## Block-diagonal matrices with varying blocks -/

section Bdiag

variable {F : Type*} [Field F] {p : ℕ} {β : Type*} [Fintype β] [DecidableEq β]

/-- The block-diagonal matrix with block `k` equal to `B k`. -/
def bdiag (B : Fin p → Matrix β β F) : Matrix (Fin p × β) (Fin p × β) F :=
  Matrix.of fun x y => if x.1 = y.1 then B x.1 x.2 y.2 else 0

theorem bdiag_ins (B : Fin p → Matrix β β F) (k : Fin p) (w : β → F) :
    bdiag B *ᵥ ins k w = ins k (B k *ᵥ w) := by
  rw [mulVec_ins]
  ext ⟨l, i⟩
  simp only [mulVec, dotProduct, of_apply, bdiag, ins]
  split_ifs with h <;> simp [h]

theorem liftHom_eq_bdiag (c : Matrix β β F) : liftHom F p β c = bdiag (fun _ => c) := by
  ext x y
  rw [liftHom_apply]
  rfl

theorem bdiag_mul (B B' : Fin p → Matrix β β F) :
    bdiag B * bdiag B' = bdiag (fun k => B k * B' k) := by
  apply ext_ins
  intro k w
  rw [← mulVec_mulVec, bdiag_ins, bdiag_ins, bdiag_ins, mulVec_mulVec]

omit [Fintype β] [DecidableEq β] in
theorem st_bdiag (σ : F →+* F) (B : Fin p → Matrix β β F) :
    st σ (bdiag B) = bdiag (fun k => st σ (B k)) := by
  ext ⟨k, i⟩ ⟨l, j⟩
  by_cases h : k = l
  · subst h; simp [bdiag]
  · simp [bdiag, h, Ne.symm h]

theorem st_liftHom (σ : F →+* F) (c : Matrix β β F) :
    st σ (liftHom F p β c) = liftHom F p β (st σ c) := by
  rw [liftHom_eq_bdiag, liftHom_eq_bdiag, st_bdiag]

theorem det_bdiag (B : Fin p → Matrix β β F) : (bdiag B).det = ∏ k, (B k).det := by
  have h : bdiag B = (blockDiagonal B).submatrix (Equiv.prodComm (Fin p) β)
      (Equiv.prodComm (Fin p) β) := by
    ext ⟨k, i⟩ ⟨l, j⟩
    simp [bdiag, blockDiagonal_apply]
  rw [h, det_submatrix_equiv_self, det_blockDiagonal]

end Bdiag

/-! ## The polynomials `∏_{j=1}^{k} (s - j)` -/

section GP

variable {F : Type*} [Field F] {β : Type*} [Fintype β] [DecidableEq β]

/-- `∏_{j=1}^{k} (s - j)`. -/
noncomputable def gP (s : Matrix β β F) (k : ℕ) : Matrix β β F :=
  aeval s (∏ j ∈ range k, (X - C ((j + 1 : ℕ) : F)))

@[simp] theorem gP_zero (s : Matrix β β F) : gP s 0 = 1 := by simp [gP]

theorem gP_succ (s : Matrix β β F) (k : ℕ) :
    gP s (k + 1) = gP s k * (s - ((k + 1 : ℕ) : F) • 1) := by
  rw [gP, prod_range_succ, map_mul, ← gP]
  congr 1
  rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

theorem gP_comm {s a : Matrix β β F} (h : Commute s a) (k : ℕ) : Commute (gP s k) a :=
  comm_aeval h _

theorem gP_succ' (s : Matrix β β F) (k : ℕ) :
    gP s (k + 1) = (s - ((k + 1 : ℕ) : F) • 1) * gP s k := by
  rw [gP_succ]
  exact (gP_comm ((Commute.refl s).sub_right (Commute.smul_right (Commute.one_right s) _))
    k).eq

theorem gP_pred {p : ℕ} [Fact p.Prime] [CharP F p] (s : Matrix β β F) :
    gP s (p - 1) = s ^ (p - 1) - 1 := by
  rw [gP, prod_X_sub_succ p]
  simp

theorem st_gP (σ : F →+* F) (s : Matrix β β F) (k : ℕ) :
    st σ (gP s k) = gP (st σ s) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gP_succ, st_mul, ih, st_sub, st_natCast_smul, st_one, gP_succ']

theorem det_smul_one_add {N : Matrix β β F} (hN : IsNilpotent N) (c : F) :
    (c • (1 : Matrix β β F) + N).det = c ^ Fintype.card β := by
  have h := (isNilpotent_charpoly_sub_pow_of_isNilpotent hN.neg).eq_zero
  rw [sub_eq_zero] at h
  have e := eval_charpoly (-N) c
  rw [h, eval_pow, eval_X] at e
  rw [e, scalar_apply, sub_neg_eq_add, smul_one_eq_diagonal]

theorem det_sub_smul_one {N : Matrix β β F} (hN : IsNilpotent N) (c : F) :
    (N - c • (1 : Matrix β β F)).det = (-c) ^ Fintype.card β := by
  rw [← det_smul_one_add hN (-c)]
  congr 1
  rw [neg_smul]; abel

theorem det_gP {s : Matrix β β F} (hs : IsNilpotent s) (k : ℕ) :
    (gP s k).det = ∏ j ∈ range k, (-((j + 1 : ℕ) : F)) ^ Fintype.card β := by
  induction k with
  | zero => simp
  | succ k ih => rw [gP_succ, det_mul, ih, det_sub_smul_one hs, prod_range_succ]

theorem det_gP_ne_zero {p : ℕ} [Fact p.Prime] [CharP F p] {s : Matrix β β F}
    (hs : IsNilpotent s) {k : ℕ} (hk : k < p) : (gP s k).det ≠ 0 := by
  rw [det_gP hs]
  refine prod_ne_zero_iff.2 fun j hj => pow_ne_zero _ (neg_ne_zero.2 ?_)
  have := mem_range.1 hj
  exact natCast_ne_zero_of_lt p (by omega) (by omega)

end GP

/-! ## The adjoints of `Xt` and `Yt` on block vectors -/

section Adjoint

variable {F : Type*} [Field F] {p : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
  (σ : F →+* F)

theorem st_Yt_ins_succ (t G : Matrix β β F) {k l : Fin p} (h : k.val = l.val + 1)
    (w : β → F) :
    st σ (Yt p t G) *ᵥ ins l w = ins k (st σ (t - (k.val : F) • 1) *ᵥ w) := by
  rw [mulVec_ins]
  ext ⟨k', i⟩
  simp only [mulVec, dotProduct, of_apply, st_apply, Yt, ins]
  by_cases hk : k' = k
  · subst hk
    have h0 : k'.val ≠ 0 := by omega
    have h1 : l.val + 1 = k'.val := h.symm
    simp [h0, h1]
  · have : l.val + 1 ≠ k'.val := fun h' => hk (Fin.ext (by omega))
    have hp : ¬ (k'.val = 0 ∧ l.val + 1 = p) := by
      rintro ⟨h0, h1⟩; have := k.2; omega
    by_cases h0 : k'.val = 0
    · have h1 : l.val + 1 ≠ p := fun h1 => hp ⟨h0, h1⟩
      simp [h0, h1, hk]
    · simp [h0, this, hk]

theorem st_Yt_ins_last (t G : Matrix β β F) {k l : Fin p} (hl : l.val + 1 = p)
    (hk : k.val = 0) (w : β → F) :
    st σ (Yt p t G) *ᵥ ins l w = ins k (st σ G *ᵥ w) := by
  rw [mulVec_ins]
  ext ⟨k', i⟩
  simp only [mulVec, dotProduct, of_apply, st_apply, Yt, ins]
  by_cases hk' : k' = k
  · subst hk'
    simp [hk, hl]
  · have h0 : k'.val ≠ 0 := fun h' => hk' (Fin.ext (h'.trans hk.symm))
    have h1 : l.val + 1 ≠ k'.val := by have := k'.2; omega
    simp [h0, h1, hk']

theorem st_Xt_ins_pred (u : Matrix β β F) {k l : Fin p} (h : k.val + 1 = l.val)
    (w : β → F) : st σ (Xt p u) *ᵥ ins l w = ins k w := by
  rw [mulVec_ins]
  ext ⟨k', i⟩
  simp only [mulVec, dotProduct, of_apply, st_apply, Xt, ins]
  have hl0 : l.val ≠ 0 := by omega
  by_cases hk' : k' = k
  · subst hk'
    have h3 : l.val ≠ p := by have := l.2; omega
    simp [h, h3, one_apply, apply_ite σ]
  · have h1 : l.val ≠ k'.val + 1 := fun h' => hk' (Fin.ext (by omega))
    by_cases h2 : k'.val + 1 = p
    · simp [h2, hl0, hk']
    · simp [h2, h1, hk']

theorem st_Xt_ins_zero (u : Matrix β β F) {k l : Fin p} (hl : l.val = 0)
    (hk : k.val + 1 = p) (w : β → F) :
    st σ (Xt p u) *ᵥ ins l w = ins k (st σ u *ᵥ w) := by
  rw [mulVec_ins]
  ext ⟨k', i⟩
  simp only [mulVec, dotProduct, of_apply, st_apply, Xt, ins]
  by_cases hk' : k' = k
  · subst hk'
    simp [hk, hl]
  · have h1 : k'.val + 1 ≠ p := fun h' => hk' (Fin.ext (by omega))
    have h2 : l.val ≠ k'.val + 1 := by omega
    simp [h1, h2, hk']

end Adjoint

/-! ## The intertwiner `J` -/

section J

variable {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p] {β : Type*}
  [Fintype β] [DecidableEq β] (σ : F →+* F)

/-- `J = bdiag (k ↦ gP s k)`. -/
noncomputable def Jm (p : ℕ) (s : Matrix β β F) : Matrix (Fin p × β) (Fin p × β) F :=
  bdiag (fun k : Fin p => gP s k.val)

omit hp [CharP F p] in
theorem Jm_ins (s : Matrix β β F) (k : Fin p) (w : β → F) :
    Jm p s *ᵥ ins k w = ins k (gP s k.val *ᵥ w) := bdiag_ins _ _ _

omit hp [CharP F p] in
theorem Jm_lift_comm {s a : Matrix β β F} (h : Commute s a) :
    Jm p s * liftHom F p β a = liftHom F p β a * Jm p s := by
  rw [Jm, liftHom_eq_bdiag, bdiag_mul, bdiag_mul]
  congr 1
  ext1 k
  exact (gP_comm h k.val).eq

theorem Jm_Xt (t G u : Matrix β β F) (hu : st σ G * gP (st σ t) (p - 1) = u) :
    Jm p (st σ t) * Xt p u = st σ (Yt p t G) * Jm p (st σ t) := by
  apply ext_ins
  intro l w
  rw [← mulVec_mulVec, ← mulVec_mulVec, Jm_ins]
  by_cases hl : l.val + 1 = p
  · rw [Xt_ins_last u hl (k := fin0 p) rfl, Jm_ins, st_Yt_ins_last σ t G hl (k := fin0 p) rfl,
      mulVec_mulVec, mulVec_mulVec]
    have : l.val = p - 1 := by omega
    rw [this, hu]
    simp [fin0]
  · have hk : l.val + 1 < p := by have := l.2; omega
    rw [Xt_ins_succ u (k := ⟨l.val + 1, hk⟩) rfl, Jm_ins,
      st_Yt_ins_succ σ t G (k := ⟨l.val + 1, hk⟩) rfl, mulVec_mulVec, gP_succ', st_sub,
      st_natCast_smul, st_one]

theorem Jm_Yt (s G u : Matrix β β F) (hu : gP s (p - 1) * G = st σ u) :
    Jm p s * Yt p s G = st σ (Xt p u) * Jm p s := by
  apply ext_ins
  intro l w
  rw [← mulVec_mulVec, ← mulVec_mulVec, Jm_ins]
  by_cases hl : l.val = 0
  · have hk : p - 1 < p := by have := hp.out.pos; omega
    rw [Yt_ins_zero s G hl (k := ⟨p - 1, hk⟩) (by simp; have := hp.out.pos; omega), Jm_ins,
      hl, gP_zero, one_mulVec, st_Xt_ins_zero σ u hl (k := ⟨p - 1, hk⟩)
        (by simp; have := hp.out.pos; omega), mulVec_mulVec, hu]
  · obtain ⟨j, hj⟩ : ∃ j, l.val = j + 1 := ⟨l.val - 1, by omega⟩
    have hjp : j < p := by have := l.2; omega
    rw [Yt_ins_pred s G (k := ⟨j, hjp⟩) (by simp; omega), Jm_ins,
      st_Xt_ins_pred σ u (k := ⟨j, hjp⟩) (by simp; omega), mulVec_mulVec, hj, gP_succ]

variable [Nonempty β] {M : ℕ} (hM : ∀ x : Matrix β β F, x ^ p ^ (2 * M) = x ^ p ^ M)
  {C D : Matrix β β F} (hCD : Commute C D)

include hM hCD

/-- `J * Pt(D*, C*) = (Qt C D)* * J`. -/
theorem J_Pt : Jm p (st σ (tP p M C D)) * Pt p M (st σ D) (st σ C) =
    st σ (Qt p M C D) * Jm p (st σ (tP p M C D)) := by
  have hG := GP_mul hM hCD
  have hu : st σ (GP p M C D) * gP (st σ (tP p M C D)) (p - 1) = uP p M (st σ D) := by
    rw [gP_pred, ← st_uP, ← hG, st_mul, st_sub, st_pow, st_one]
  have hc : Commute (st σ (tP p M C D)) (aP p M (st σ D)) := by
    rw [← st_aP]
    exact st_commute σ (comm_aP (comm_tP hCD (Commute.refl D)).symm).symm
  rw [Pt, Qt, st_add, mul_add, add_mul, st_liftHom, st_aP, Jm_Xt σ _ _ _ hu,
    Jm_lift_comm hc]

/-- `J * Qt(D*, C*) = (Pt C D)* * J`. -/
theorem J_Qt : Jm p (st σ (tP p M C D)) * Qt p M (st σ D) (st σ C) =
    st σ (Pt p M C D) * Jm p (st σ (tP p M C D)) := by
  have hDC : Commute (st σ D) (st σ C) := st_commute σ hCD.symm
  have hG := GP_mul (p := p) hM hDC
  rw [← st_tP] at hG
  have hu : gP (st σ (tP p M C D)) (p - 1) * GP p M (st σ D) (st σ C) =
      st σ (uP p M C) := by
    rw [gP_pred, hG, st_uP]
  have hc : Commute (st σ (tP p M C D)) (aP p M (st σ C)) := by
    rw [← st_aP]
    exact st_commute σ (comm_aP (comm_tP (Commute.refl C) hCD.symm).symm).symm
  rw [Pt, Qt, st_add, mul_add, add_mul, st_liftHom, st_aP, ← st_tP, Jm_Yt σ _ _ _ hu,
    Jm_lift_comm hc]

end J

end WeylTransferFiniteFields.Proofs
