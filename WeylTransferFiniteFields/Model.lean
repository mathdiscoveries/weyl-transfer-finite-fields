/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Blocks

@[expose] public section

/-!
# The model Weyl pair attached to a commuting pair

For `u, t, G : Matrix β β F` let `Xt u` and `Yt t G` act on `p` blocks by
* `Xt u (ins k w) = ins (k + 1) w` for `k < p - 1` and
  `Xt u (ins (p - 1) w) = ins 0 (u w)`;
* `Yt (ins k w) = ins (k - 1) ((t - k) w)` for `k ≥ 1` and
  `Yt (ins 0 w) = ins (p - 1) (G w)`.

For a commuting pair `(C, D)` on nonempty finite `β` over a field of prime
characteristic `p`, take `M ≥ 1` satisfying `x ^ p ^ (2*M) = x ^ p ^ M` for all square matrices
on `β`. The model pair is
`Pt C D = Xt u + lift a`, `Qt C D = Yt t G + lift b` with the central data
`u = uP C`, `a = aP C`, `b = aP D`, `t = tP C D`, `G = GP C D`. We show that
it is a Weyl pair, that `Pt ^ p = lift C`, `Qt ^ p = lift D`, that its
canonical operator `L` is `diag(-k)` on block `k`, and the fibre lemma: an
intertwiner of two model pairs is block-diagonal.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix Finset Polynomial

variable {F : Type*} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
  {β : Type*} [Fintype β] [DecidableEq β]

/-- Block `0`. -/
def fin0 (p : ℕ) [hp : Fact p.Prime] : Fin p := ⟨0, hp.out.pos⟩

/-- The shift with corner `u`. -/
def Xt (p : ℕ) (u : Matrix β β F) : Matrix (Fin p × β) (Fin p × β) F :=
  Matrix.of fun x y =>
    if y.1.val + 1 = p then (if x.1.val = 0 then u x.2 y.2 else 0)
    else (if x.1.val = y.1.val + 1 then (1 : Matrix β β F) x.2 y.2 else 0)

/-- The weighted back-shift with corner `G`. -/
def Yt (p : ℕ) (t G : Matrix β β F) : Matrix (Fin p × β) (Fin p × β) F :=
  Matrix.of fun x y =>
    if y.1.val = 0 then (if x.1.val + 1 = p then G x.2 y.2 else 0)
    else (if x.1.val + 1 = y.1.val then (t - (y.1.val : F) • 1) x.2 y.2 else 0)

section Basic

omit hp [CharP F p] in
theorem Xt_ins_succ (u : Matrix β β F) {k l : Fin p} (h : k.val = l.val + 1)
    (w : β → F) : Xt p u *ᵥ ins l w = ins k w := by
  rw [mulVec_ins]
  ext ⟨k', i⟩
  have hl : l.val + 1 ≠ p := by have := k.2; omega
  simp only [mulVec, dotProduct, of_apply, Xt, ins, hl, ite_false]
  by_cases hk : k' = k
  · subst hk
    simp [h, Matrix.one_apply]
  · have : k'.val ≠ l.val + 1 := fun h' => hk (Fin.ext (h'.trans h.symm))
    simp [this, hk]

omit hp [CharP F p] in
theorem Xt_ins_last (u : Matrix β β F) {k l : Fin p} (hl : l.val + 1 = p)
    (hk : k.val = 0) (w : β → F) : Xt p u *ᵥ ins l w = ins k (u *ᵥ w) := by
  rw [mulVec_ins]
  ext ⟨k', i⟩
  simp only [mulVec, dotProduct, of_apply, Xt, ins, hl, ite_true]
  by_cases hk' : k' = k
  · subst hk'
    simp [hk]
  · have : k'.val ≠ 0 := fun h' => hk' (Fin.ext (h'.trans hk.symm))
    simp [this, hk']

omit hp [CharP F p] in
theorem Yt_ins_pred (t G : Matrix β β F) {k l : Fin p} (h : k.val + 1 = l.val)
    (w : β → F) : Yt p t G *ᵥ ins l w = ins k ((t - (l.val : F) • 1) *ᵥ w) := by
  rw [mulVec_ins]
  ext ⟨k', i⟩
  have hl : l.val ≠ 0 := by omega
  simp only [mulVec, dotProduct, of_apply, Yt, ins, hl, ite_false]
  by_cases hk : k' = k
  · subst hk
    simp [h]
  · have : k'.val + 1 ≠ l.val := fun h' => hk (Fin.ext (by omega))
    simp [this, hk]

omit hp [CharP F p] in
theorem Yt_ins_zero (t G : Matrix β β F) {k l : Fin p} (hl : l.val = 0)
    (hk : k.val + 1 = p) (w : β → F) : Yt p t G *ᵥ ins l w = ins k (G *ᵥ w) := by
  rw [mulVec_ins]
  ext ⟨k', i⟩
  simp only [mulVec, dotProduct, of_apply, Yt, ins, hl, ite_true]
  by_cases hk' : k' = k
  · subst hk'
    simp [hk]
  · have : k'.val + 1 ≠ p := fun h' => hk' (Fin.ext (by omega))
    simp [this, hk']

omit [CharP F p] in
theorem Xt_pow_ins (u : Matrix β β F) (n : ℕ) (hn : n < p) (w : β → F) :
    Xt p u ^ n *ᵥ ins (fin0 p) w = ins ⟨n, hn⟩ w := by
  induction n with
  | zero => simp [fin0]
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (by omega)]
    exact Xt_ins_succ u (by simp) w

omit [CharP F p] in
theorem Xt_pow_char (u : Matrix β β F) : Xt p u ^ p = liftHom F p β u := by
  apply ext_ins
  intro k w
  have hk := Xt_pow_ins u k.val k.2 w
  have hlast := Xt_pow_ins (p := p) u (p - 1) (by have := hp.out.pos; omega) w
  have h0 : Xt p u ^ p *ᵥ ins (fin0 p) w = ins (fin0 p) (u *ᵥ w) := by
    have e : Xt p u ^ p = Xt p u * Xt p u ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.out.pos]
    rw [e, ← mulVec_mulVec, hlast]
    exact Xt_ins_last u (by simp; have := hp.out.pos; omega) rfl w
  rw [liftHom_ins, ← hk, mulVec_mulVec, ← pow_add, add_comm, pow_add, ← mulVec_mulVec,
    h0, Xt_pow_ins u k.val k.2]

omit [CharP F p] in
/-- `Xt * Yt` acts on block `l` by `t - l`. -/
theorem XtYt_ins (u t G : Matrix β β F) (huG : u * G = t) (l : Fin p) (w : β → F) :
    (Xt p u * Yt p t G) *ᵥ ins l w = ins l ((t - (l.val : F) • 1) *ᵥ w) := by
  rw [← mulVec_mulVec]
  by_cases hl : l.val = 0
  · have hp1 : p - 1 + 1 = p := by have := hp.out.pos; omega
    rw [Yt_ins_zero t G (k := ⟨p - 1, by omega⟩) hl hp1,
      Xt_ins_last u (k := l) hp1 hl, mulVec_mulVec, huG, hl]
    simp
  · rw [Yt_ins_pred t G (k := ⟨l.val - 1, by omega⟩) (by simp; omega),
      Xt_ins_succ u (k := l) (by simp; omega)]

/-- `Yt * Xt` acts on block `l` by `t - (l + 1)`. -/
theorem YtXt_ins (u t G : Matrix β β F) (hGu : G * u = t) (l : Fin p) (w : β → F) :
    (Yt p t G * Xt p u) *ᵥ ins l w =
      ins l ((t - ((l.val + 1 : ℕ) : F) • 1) *ᵥ w) := by
  rw [← mulVec_mulVec]
  by_cases hl : l.val + 1 = p
  · rw [Xt_ins_last u (k := fin0 p) hl rfl, Yt_ins_zero t G (k := l) rfl hl,
      mulVec_mulVec, hGu, hl, CharP.cast_eq_zero]
    simp
  · rw [Xt_ins_succ u (k := ⟨l.val + 1, by have := l.2; omega⟩) rfl,
      Yt_ins_pred t G (k := l) rfl]

theorem Xt_Yt_comm (u t G : Matrix β β F) (huG : u * G = t) (hGu : G * u = t) :
    Xt p u * Yt p t G - Yt p t G * Xt p u = 1 := by
  apply ext_ins
  intro l w
  rw [sub_mulVec, XtYt_ins u t G huG, YtXt_ins u t G hGu, one_mulVec, ← ins_sub,
    ← sub_mulVec]
  congr 1
  have : (t - (l.val : F) • 1) - (t - ((l.val + 1 : ℕ) : F) • 1) = 1 := by
    push_cast; rw [add_smul, one_smul]; abel
  rw [this, one_mulVec]


/-- `Yt ^ (n + 1)` on block `0`. -/
theorem Yt_pow_ins (t G : Matrix β β F) (n : ℕ) (hn : n < p) (w : β → F) :
    Yt p t G ^ (n + 1) *ᵥ ins (fin0 p) w =
      ins ⟨p - 1 - n, by omega⟩
        ((aeval t (∏ j ∈ range n, (X + C ((j + 1 : ℕ) : F))) * G) *ᵥ w) := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, range_zero, prod_empty, map_one, one_mul]
    exact Yt_ins_zero t G rfl (by simp; have := hp.out.pos; omega) w
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (by omega),
      Yt_ins_pred t G (k := ⟨p - 1 - (n + 1), by omega⟩) (by simp; omega), mulVec_mulVec]
    congr 2
    have e : (t - (((⟨p - 1 - n, by omega⟩ : Fin p).val : ℕ) : F) • 1) =
        aeval t (X + C ((n + 1 : ℕ) : F)) := by
      have hc : (((p - 1 - n : ℕ)) : F) = -((n + 1 : ℕ) : F) := by
        rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add,
          show p - 1 - n + (n + 1) = p by omega, CharP.cast_eq_zero]
      simp only [hc, map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, neg_smul,
        sub_neg_eq_add]
    rw [e, ← mul_assoc, ← map_mul, prod_range_succ, mul_comm (X + _)]

theorem Yt_pow_char [Nonempty β] (u t G : Matrix β β F) (huG : u * G = t)
    (hGu : G * u = t) : Yt p t G ^ p = liftHom F p β ((t ^ (p - 1) - 1) * G) := by
  have hcomm : Commute (Xt p u) (Yt p t G ^ p) :=
    commute_pow_char_right _ _ (Xt_Yt_comm u t G huG hGu)
  have h0 : ∀ w, Yt p t G ^ p *ᵥ ins (fin0 p) w =
      ins (fin0 p) (((t ^ (p - 1) - 1) * G) *ᵥ w) := by
    intro w
    have h := Yt_pow_ins (p := p) t G (p - 1) (by have := hp.out.pos; omega) w
    rw [Nat.sub_add_cancel hp.out.pos, prod_X_add_succ p] at h
    rw [h]
    congr 1
    · exact Fin.ext (by simp [fin0])
    · simp
  apply ext_ins
  intro k w
  rw [liftHom_ins, ← Xt_pow_ins u k.val k.2, mulVec_mulVec, ← (hcomm.pow_left _).eq,
    ← mulVec_mulVec, h0, Xt_pow_ins u k.val k.2]

omit hp [CharP F p] in
theorem lift_Xt_comm (c u : Matrix β β F) (h : Commute c u) :
    Commute (liftHom F p β c) (Xt p u) := by
  apply ext_ins
  intro l w
  rw [← mulVec_mulVec, ← mulVec_mulVec, liftHom_ins]
  by_cases hl : l.val + 1 = p
  · have hk : (⟨0, by omega⟩ : Fin p).val = 0 := rfl
    rw [Xt_ins_last u hl hk, Xt_ins_last u hl hk, liftHom_ins, mulVec_mulVec,
      mulVec_mulVec, h.eq]
  · have hk : (⟨l.val + 1, by have := l.2; omega⟩ : Fin p).val = l.val + 1 := rfl
    rw [Xt_ins_succ u hk, Xt_ins_succ u hk, liftHom_ins]

omit hp [CharP F p] in
theorem lift_Yt_comm (c t G : Matrix β β F) (ht : Commute c t) (hG : Commute c G) :
    Commute (liftHom F p β c) (Yt p t G) := by
  apply ext_ins
  intro l w
  rw [← mulVec_mulVec, ← mulVec_mulVec, liftHom_ins]
  by_cases hl : l.val = 0
  · have hk : (⟨p - 1, by have := l.2; omega⟩ : Fin p).val + 1 = p := by
      simp; have := l.2; omega
    rw [Yt_ins_zero t G hl hk, Yt_ins_zero t G hl hk, liftHom_ins, mulVec_mulVec,
      mulVec_mulVec, hG.eq]
  · have hk : (⟨l.val - 1, by have := l.2; omega⟩ : Fin p).val + 1 = l.val := by
      simp; omega
    rw [Yt_ins_pred t G hk, Yt_ins_pred t G hk, liftHom_ins, mulVec_mulVec,
      mulVec_mulVec, (ht.sub_right ((Commute.one_right c).smul_right _)).eq]

omit hp [CharP F p] in
theorem Xt_intw (h u u' : Matrix β β F) (hu : u * h = h * u') :
    Xt p u * liftHom F p β h = liftHom F p β h * Xt p u' := by
  apply ext_ins
  intro l w
  rw [← mulVec_mulVec, ← mulVec_mulVec, liftHom_ins]
  by_cases hl : l.val + 1 = p
  · have hk : (⟨0, by omega⟩ : Fin p).val = 0 := rfl
    rw [Xt_ins_last u hl hk, Xt_ins_last u' hl hk, liftHom_ins, mulVec_mulVec,
      mulVec_mulVec, hu]
  · have hk : (⟨l.val + 1, by have := l.2; omega⟩ : Fin p).val = l.val + 1 := rfl
    rw [Xt_ins_succ u hk, Xt_ins_succ u' hk, liftHom_ins]

omit hp [CharP F p] in
theorem Yt_intw (h t t' G G' : Matrix β β F) (ht : t * h = h * t')
    (hG : G * h = h * G') :
    Yt p t G * liftHom F p β h = liftHom F p β h * Yt p t' G' := by
  apply ext_ins
  intro l w
  rw [← mulVec_mulVec, ← mulVec_mulVec, liftHom_ins]
  by_cases hl : l.val = 0
  · have hk : (⟨p - 1, by have := l.2; omega⟩ : Fin p).val + 1 = p := by
      simp; have := l.2; omega
    rw [Yt_ins_zero t G hl hk, Yt_ins_zero t' G' hl hk, liftHom_ins, mulVec_mulVec,
      mulVec_mulVec, hG]
  · have hk : (⟨l.val - 1, by have := l.2; omega⟩ : Fin p).val + 1 = l.val := by
      simp; omega
    rw [Yt_ins_pred t G hk, Yt_ins_pred t' G' hk, liftHom_ins, mulVec_mulVec,
      mulVec_mulVec]
    congr 2
    rw [sub_mul, mul_sub, ht, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

end Basic


/-! ## The model pair -/

/-- `Pt C D = Xt (uP C) + lift (aP C)`. -/
def Pt (p M : ℕ) (C D : Matrix β β F) : Matrix (Fin p × β) (Fin p × β) F :=
  Xt p (uP p M C) + liftHom F p β (aP p M C)

/-- `Qt C D = Yt (tP C D) (GP C D) + lift (aP D)`. -/
def Qt (p M : ℕ) (C D : Matrix β β F) : Matrix (Fin p × β) (Fin p × β) F :=
  Yt p (tP p M C D) (GP p M C D) + liftHom F p β (aP p M D)

section ModelPair

variable [Nonempty β] {M : ℕ} (hM : ∀ x : Matrix β β F, x ^ p ^ (2 * M) = x ^ p ^ M)
  (hM1 : 1 ≤ M) {C D : Matrix β β F} (hCD : Commute C D)

include hM hCD

theorem model_huG : uP p M C * GP p M C D = tP p M C D := uP_mul_GP hM hCD

theorem model_hGu : GP p M C D * uP p M C = tP p M C D := by
  have h : Commute (GP p M C D) (uP p M C) :=
    comm_GP (comm_uP (Commute.refl C)).symm (comm_uP hCD).symm
  rw [h.eq]; exact uP_mul_GP hM hCD

theorem Pt_Qt_comm : Pt p M C D * Qt p M C D - Qt p M C D * Pt p M C D = 1 := by
  set A := liftHom F p β (aP p M C)
  set B := liftHom F p β (aP p M D)
  have hXB : Commute (Xt p (uP p M C)) B :=
    (lift_Xt_comm _ _ (comm_aP (comm_uP hCD).symm)).symm
  have hAY : Commute A (Yt p (tP p M C D) (GP p M C D)) :=
    lift_Yt_comm _ _ _ (comm_aP (comm_tP (Commute.refl C) hCD.symm).symm)
      (comm_aP (comm_GP (Commute.refl C) hCD.symm).symm)
  have hAB : Commute A B := by
    simp only [A, B]
    exact (Commute.map (comm_aP (comm_aP hCD.symm).symm) (liftHom F p β))
  have e : Pt p M C D * Qt p M C D - Qt p M C D * Pt p M C D =
      (Xt p (uP p M C) * Yt p (tP p M C D) (GP p M C D) -
        Yt p (tP p M C D) (GP p M C D) * Xt p (uP p M C)) +
      (Xt p (uP p M C) * B - B * Xt p (uP p M C)) +
      (A * Yt p (tP p M C D) (GP p M C D) - Yt p (tP p M C D) (GP p M C D) * A) +
      (A * B - B * A) := by
    simp only [Pt, Qt]; noncomm_ring
  rw [e, Xt_Yt_comm _ _ _ (model_huG hM hCD) (model_hGu hM hCD), hXB.eq, hAY.eq, hAB.eq]
  simp

include hM1 in
theorem Pt_pow : Pt p M C D ^ p = liftHom F p β C := by
  unfold Pt
  rw [add_pow_char_of_commute p (lift_Xt_comm _ _ (comm_aP (comm_uP (Commute.refl C)).symm)).symm,
    Xt_pow_char, ← map_pow, ← map_add, aP_pow hM hM1, uP, sub_add_cancel]

include hM1 in
theorem Qt_pow : Qt p M C D ^ p = liftHom F p β D := by
  unfold Qt
  have hc : Commute (Yt p (tP p M C D) (GP p M C D)) (liftHom F p β (aP p M D)) :=
    (lift_Yt_comm _ _ _ (comm_aP (comm_tP hCD (Commute.refl D)).symm)
      (comm_aP (comm_GP hCD (Commute.refl D)).symm)).symm
  rw [add_pow_char_of_commute p hc,
    Yt_pow_char (uP p M C) _ _ (model_huG hM hCD) (model_hGu hM hCD),
    GP_mul hM hCD, ← map_pow, ← map_add, aP_pow hM hM1, uP, sub_add_cancel]

include hM1 in
theorem XP_Pt : XP p M (Pt p M C D) = Xt p (uP p M C) := by
  rw [XP, Pt_pow hM hM1 hCD, ← map_aP, Pt, add_sub_cancel_right]

include hM1 in
theorem XP_Qt : XP p M (Qt p M C D) = Yt p (tP p M C D) (GP p M C D) := by
  rw [XP, Qt_pow hM hM1 hCD, ← map_aP, Qt, add_sub_cancel_right]

/-- The canonical `L` of the model is `-k` on block `k`. -/
def diagNeg (p : ℕ) (β : Type*) : Fin p × β → F := fun x => -(x.1.val : F)

include hM1 in
theorem LP_model :
    LP p M (Pt p M C D) (Qt p M C D) = diagonal (diagNeg (F := F) p β) := by
  rw [LP, XP_Pt hM hM1 hCD, XP_Qt hM hM1 hCD, Pt_pow hM hM1 hCD, Qt_pow hM hM1 hCD,
    ← map_tP]
  apply ext_ins
  intro l w
  rw [sub_mulVec, XtYt_ins _ _ _ (model_huG hM hCD), liftHom_ins, ← ins_sub, ← sub_mulVec,
    diagonal_ins]
  congr 1
  rw [show (tP p M C D - (l.val : F) • 1) - tP p M C D = (-(l.val : F)) • (1 : Matrix β β F) by
    rw [neg_smul]; abel, smul_mulVec, one_mulVec]
  ext i
  simp [diagNeg]

end ModelPair

/-- The top-left block of a matrix. -/
def topLeft (p : ℕ) [Fact p.Prime] (K : Matrix (Fin p × β) (Fin p × β) F) :
    Matrix β β F :=
  Matrix.of fun i j => K (fin0 p, i) (fin0 p, j)

theorem ker_diagNeg (f : Fin p × β → F) (hf : diagonal (diagNeg (F := F) p β) *ᵥ f = 0) :
    f = ins (fin0 p) (blk f (fin0 p)) := by
  ext ⟨l, j⟩
  have h := congrFun hf (l, j)
  simp only [mulVec_diagonal, diagNeg, Pi.zero_apply] at h
  by_cases hl : l = fin0 p
  · subst hl; simp [ins, blk]
  · have hl0 : 0 < l.val := by
      rcases Nat.eq_zero_or_pos l.val with h0 | h0
      · exact absurd (Fin.ext h0) hl
      · exact h0
    have hne : (l.val : F) ≠ 0 := natCast_ne_zero_of_lt p hl0 l.2
    have : f (l, j) = 0 := by
      rcases mul_eq_zero.1 h with h1 | h1
      · exact absurd (neg_eq_zero.1 h1) hne
      · exact h1
    simp [ins, hl, this]

omit [CharP F p] in
theorem blk_mulVec_ins_zero (K : Matrix (Fin p × β) (Fin p × β) F) (w : β → F) :
    blk (K *ᵥ ins (fin0 p) w) (fin0 p) = topLeft p K *ᵥ w := by
  rw [mulVec_ins]
  ext i
  simp [blk, topLeft, mulVec, dotProduct]

/-- The fibre lemma: an intertwiner of model pairs is block-diagonal. -/
theorem model_fiber [Nonempty β] {M : ℕ}
    (hM : ∀ x : Matrix β β F, x ^ p ^ (2 * M) = x ^ p ^ M) (hM1 : 1 ≤ M)
    {C D C' D' : Matrix β β F} (hCD : Commute C D) (hCD' : Commute C' D')
    (K : Matrix (Fin p × β) (Fin p × β) F)
    (hP : Pt p M C D * K = K * Pt p M C' D') (hQ : Qt p M C D * K = K * Qt p M C' D') :
    K = liftHom F p β (topLeft p K) ∧ C * topLeft p K = topLeft p K * C' ∧
      D * topLeft p K = topLeft p K * D' := by
  have hL := Intw.LP p M (φ := K) hP hQ
  unfold Intw at hL
  rw [LP_model hM hM1 hCD, LP_model hM hM1 hCD'] at hL
  have hX := Intw.XP p M (φ := K) hP
  unfold Intw at hX
  rw [XP_Pt hM hM1 hCD, XP_Pt hM hM1 hCD'] at hX
  set h := topLeft p K
  have h0 : ∀ w, K *ᵥ ins (fin0 p) w = ins (fin0 p) (h *ᵥ w) := by
    intro w
    have hk : diagonal (diagNeg (F := F) p β) *ᵥ (K *ᵥ ins (fin0 p) w) = 0 := by
      rw [mulVec_mulVec, hL, ← mulVec_mulVec, diagonal_ins]
      have : ((fun j => diagNeg (F := F) p β (fin0 p, j)) * w) = 0 := by
        ext j; simp [diagNeg, fin0]
      rw [this, ins_zero, mulVec_zero]
    rw [ker_diagNeg _ hk, blk_mulVec_ins_zero]
  have hK : K = liftHom F p β h := by
    apply ext_ins
    intro l w
    have hXn := (Intw.pow (φ := K) hX l.val)
    unfold Intw at hXn
    rw [liftHom_ins, ← Xt_pow_ins (uP p M C') l.val l.2, mulVec_mulVec, ← hXn,
      ← mulVec_mulVec, h0, Xt_pow_ins]
  refine ⟨hK, ?_, ?_⟩
  · have hp' := Intw.pow (φ := K) hP p
    unfold Intw at hp'
    rw [Pt_pow hM hM1 hCD, Pt_pow hM hM1 hCD', hK, ← map_mul, ← map_mul] at hp'
    exact liftHom_injective hp'
  · have hq' := Intw.pow (φ := K) hQ p
    unfold Intw at hq'
    rw [Qt_pow hM hM1 hCD, Qt_pow hM hM1 hCD', hK, ← map_mul, ← map_mul] at hq'
    exact liftHom_injective hq'

omit hp [CharP F p] in
/-- Naturality of the model under `lift h`. -/
theorem model_intw {M : ℕ} {C D C' D' h : Matrix β β F}
    (hC : C * h = h * C') (hD : D * h = h * D') :
    Pt p M C D * liftHom F p β h = liftHom F p β h * Pt p M C' D' ∧
      Qt p M C D * liftHom F p β h = liftHom F p β h * Qt p M C' D' := by
  have iC : Intw h C C' := hC
  have iD : Intw h D D' := hD
  constructor
  · rw [Pt, Pt, add_mul, mul_add, Xt_intw h _ _ (iC.uP p M), ← map_mul, ← map_mul,
      (iC.aP p M : _ = _)]
  · rw [Qt, Qt, add_mul, mul_add, Yt_intw h _ _ _ _ (iC.tP p M iD) (iC.GP p M iD),
      ← map_mul, ← map_mul, (iD.aP p M : _ = _)]

end WeylTransferFiniteFields.Proofs
