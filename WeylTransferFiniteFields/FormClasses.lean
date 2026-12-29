/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.SigmaTransfer
public import WeylTransferFiniteFields.Forms

@[expose] public section

/-!
# Which matrices are `g^* g`, and the class hypothesis

* Hermitian (`|F| = q²`, `x ↦ x ^ q`): `H` is good iff `H^* = H` and `det H ≠ 0`.
* Symmetric, odd characteristic: iff `Hᵀ = H`, `det H ≠ 0` and `det H` is a
  square.
* Symmetric, characteristic `2`, positive dimension: iff `Hᵀ = H`, `det H ≠ 0` and
  `x ⬝ᵥ H x ≠ 0` for some `x`.

Let `F` be a finite field of characteristic `p`, with involution `σ` and adjoint `*`.
Take commuting `m × m` matrices `C,D` with `m > 0` and choose `M` satisfying
`x ^ p ^ (2*M) = x ^ p ^ M` for all matrices of this size. Put `t = tP p M C D`
and `s = t^*`. If `D^* k = k C` and `C^* k = k D`, then `J lift k` is block
diagonal with blocks `gP s j * k = k * gP t j`. It is self-adjoint iff `k` is.
Its determinant is `(deltaT F p) ^ m * det k ^ p`, where
`deltaT F p = ∏_{j < p} ∏_{i < j} (-(i + 1))`. When `σ = id` and `p = 2`,
it is alternating iff `k` is. The scalar comparing form classes in
`sigma_transfer` is `1` for the Hermitian case (`|F| = q²`, `σ x = x ^ q`)
and for symmetric forms in characteristic two. For symmetric forms in odd
characteristic it is `deltaT F p`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix Finset

section Good

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (σ : F →+* F)
  {α : Type} [Fintype α] [DecidableEq α]

theorem good_of_congr {H S : Matrix α α F} (hS : IsUnit S.det) (h : st σ S * H * S = 1) :
    Good σ H := by
  have hSu : IsUnit S := (isUnit_iff_isUnit_det S).2 hS
  refine ⟨hSu.unit⁻¹, ?_⟩
  have hs : (stU σ hSu.unit).val * H * hSu.unit.val = 1 := by
    rw [stU_val, IsUnit.unit_spec]; exact h
  calc st σ (hSu.unit⁻¹).val * (hSu.unit⁻¹).val
      = (stU σ hSu.unit)⁻¹.val * ((stU σ hSu.unit).val * H * hSu.unit.val) *
          (hSu.unit⁻¹).val := by
        rw [hs, Matrix.mul_one]; rfl
    _ = H := by
        rw [← Matrix.mul_assoc (stU σ hSu.unit)⁻¹.val, ← Matrix.mul_assoc (stU σ hSu.unit)⁻¹.val,
          Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

omit [Fintype F] [DecidableEq F] in
theorem det_ne_zero_of_good {H : Matrix α α F} (hH : Good σ H) : H.det ≠ 0 := by
  obtain ⟨g, rfl⟩ := hH
  rw [det_mul, det_st]
  have hg : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  exact mul_ne_zero ((map_ne_zero σ).2 hg) hg

omit [Fintype F] [DecidableEq F] [Fintype α] [DecidableEq α] in
theorem st_id (A : Matrix α α F) : st (RingHom.id F) A = Aᵀ := by
  ext i j; rfl

theorem good_herm_iff {q : ℕ} (hq : Fintype.card F = q ^ 2) (H : Matrix α α F) :
    Good (Forms.conj hq) H ↔ st (Forms.conj hq) H = H ∧ H.det ≠ 0 := by
  constructor
  · intro h
    exact ⟨good_st _ (Forms.conj_conj hq) h, det_ne_zero_of_good _ h⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨S, hS, h⟩ := exists_herm_congr_one q hq H h1 h2
    exact good_of_congr _ hS h

theorem good_id_odd_iff (hp : ringChar F ≠ 2) (H : Matrix α α F) :
    Good (RingHom.id F) H ↔ Hᵀ = H ∧ H.det ≠ 0 ∧ IsSquare H.det := by
  constructor
  · intro h
    refine ⟨?_, det_ne_zero_of_good _ h, ?_⟩
    · rw [← st_id]; exact good_st _ (fun _ => rfl) h
    · obtain ⟨g, rfl⟩ := h
      rw [st_id, det_mul, det_transpose]; exact ⟨_, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨S, hS, h⟩ := exists_congr_one_of_isSquare_det hp H h1 h2 h3
    exact good_of_congr _ hS (by rw [st_id]; exact h)

theorem good_id_two_iff [Nonempty α] (hp : ringChar F = 2) (H : Matrix α α F) :
    Good (RingHom.id F) H ↔ Hᵀ = H ∧ H.det ≠ 0 ∧ ∃ x : α → F, x ⬝ᵥ (H *ᵥ x) ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, det_ne_zero_of_good _ h, ?_⟩
    · rw [← st_id]; exact good_st _ (fun _ => rfl) h
    · obtain ⟨g, rfl⟩ := h
      obtain ⟨i⟩ := ‹Nonempty α›
      refine ⟨g⁻¹.val *ᵥ Pi.single i 1, ?_⟩
      rw [st_id, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
        Units.mul_inv, one_mulVec]
      simp
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨S, hS, h⟩ := exists_congr_one_of_ringChar_eq_two hp H h1 h2 h3
    exact good_of_congr _ hS (by rw [st_id]; exact h)

end Good

section Blocks

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (σ : F →+* F)
  {p : ℕ} [hp : Fact p.Prime] [CharP F p] {m : ℕ} {M : ℕ}
  {C D : Matrix (Fin m) (Fin m) F} {k : Matrix (Fin m) (Fin m) F}

omit [Fintype F] [DecidableEq F] hp [CharP F p] in
theorem bdiag_apply_same (B : Fin p → Matrix (Fin m) (Fin m) F) (j : Fin p) (a b : Fin m) :
    bdiag B (j, a) (j, b) = B j a b := by
  simp [bdiag]

omit [Fintype F] [DecidableEq F] hp [CharP F p] in
theorem J_lift_eq (s : Matrix (Fin m) (Fin m) F) :
    Jm p s * liftHom F p (Fin m) k = bdiag (fun j : Fin p => gP s j.val * k) := by
  rw [Jm, liftHom_eq_bdiag, bdiag_mul]

omit [Fintype F] [DecidableEq F] in
omit hp [CharP F p] in
theorem gP_intw (r1 : st σ D * k = k * C) (r2 : st σ C * k = k * D) (j : ℕ) :
    gP (st σ (tP p M C D)) j * k = k * gP (tP p M C D) j := by
  have it : Intw k (tP p M (st σ D) (st σ C)) (tP p M C D) :=
    Intw.tP p M (r1 : Intw k _ _) (r2 : Intw k _ _)
  unfold Intw at it
  rw [st_tP]
  induction j with
  | zero => simp
  | succ j ih =>
    set s := tP p M (st σ D) (st σ C)
    set t := tP p M C D
    calc gP s (j + 1) * k = gP s j * (s * k - ((j + 1 : ℕ) : F) • k) := by
          rw [gP_succ, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = gP s j * k * (t - ((j + 1 : ℕ) : F) • 1) := by
          rw [it]; simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
      _ = k * gP t (j + 1) := by rw [ih, gP_succ, Matrix.mul_assoc]

theorem st_J_lift (hσ : ∀ x, σ (σ x) = x) (r1 : st σ D * k = k * C)
    (r2 : st σ C * k = k * D) (hk : st σ k = k) :
    st σ (Jm p (st σ (tP p M C D)) * liftHom F p (Fin m) k) =
      Jm p (st σ (tP p M C D)) * liftHom F p (Fin m) k := by
  rw [J_lift_eq, st_bdiag]
  congr 1
  ext1 j
  rw [st_mul, st_gP, st_st σ hσ, hk, gP_intw σ r1 r2]

theorem st_of_st_J_lift (s : Matrix (Fin m) (Fin m) F)
    (h : st σ (Jm p s * liftHom F p (Fin m) k) = Jm p s * liftHom F p (Fin m) k) :
    st σ k = k := by
  rw [J_lift_eq, st_bdiag] at h
  ext a b
  have := congrFun (congrFun h (fin0 p, a)) (fin0 p, b)
  rw [bdiag_apply_same, bdiag_apply_same] at this
  simpa [fin0] using this

theorem det_J_lift (s : Matrix (Fin m) (Fin m) F) :
    (Jm p s * liftHom F p (Fin m) k).det = (∏ j : Fin p, (gP s j.val).det) * k.det ^ p := by
  rw [J_lift_eq, det_bdiag]
  simp only [det_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

omit [Fintype F] [DecidableEq F] hp [CharP F p] in
theorem prod_det_gP {s : Matrix (Fin m) (Fin m) F} (hs : IsNilpotent s) :
    ∏ j : Fin p, (gP s j.val).det =
      (∏ j : Fin p, ∏ i ∈ range j.val, (-((i + 1 : ℕ) : F))) ^ m := by
  rw [← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  rw [det_gP hs, prod_pow, Fintype.card_fin]

omit [Fintype F] [DecidableEq F] in
theorem prod_det_gP_ne_zero {s : Matrix (Fin m) (Fin m) F} (hs : IsNilpotent s) :
    ∏ j : Fin p, (gP s j.val).det ≠ 0 :=
  prod_ne_zero_iff.2 fun j _ => det_gP_ne_zero (p := p) hs j.2

theorem det_J_lift_ne_zero_iff {s : Matrix (Fin m) (Fin m) F} (hs : IsNilpotent s) :
    (Jm p s * liftHom F p (Fin m) k).det ≠ 0 ↔ k.det ≠ 0 := by
  rw [det_J_lift, mul_ne_zero_iff, pow_ne_zero_iff hp.out.ne_zero]
  exact and_iff_right (prod_det_gP_ne_zero hs)

end Blocks

section Classes

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} [hp : Fact p.Prime]
  [CharP F p] {m : ℕ} [Nonempty (Fin m)] {M : ℕ}
  (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
  {C D : Matrix (Fin m) (Fin m) F} (hCD : Commute C D)

include hMb hCD in
omit [Fintype F] [DecidableEq F] in
theorem isNilpotent_st_tP (σ : F →+* F) : IsNilpotent (st σ (tP p M C D)) :=
  st_isNilpotent σ ⟨_, tP_pow hMb hCD⟩

include hMb hCD in
/-- The class hypothesis, Hermitian case (`δ = 1`). -/
theorem cls_herm {q : ℕ} (hq : Fintype.card F = q ^ 2) (k : Matrix (Fin m) (Fin m) F)
    (r1 : st (Forms.conj hq) D * k = k * C) (r2 : st (Forms.conj hq) C * k = k * D) :
    Good (Forms.conj hq) (Jm p (st (Forms.conj hq) (tP p M C D)) * liftHom F p (Fin m) k) ↔
      Good (Forms.conj hq) ((1 : F) • k) := by
  rw [one_smul, good_herm_iff, good_herm_iff,
    det_J_lift_ne_zero_iff (isNilpotent_st_tP hMb hCD _)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨st_of_st_J_lift _ _ h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨st_J_lift _ (Forms.conj_conj hq) r1 r2 h1, h2⟩

/-- The constant `δ = ∏_{j < p} ∏_{i < j} (-(i + 1))`. -/
def deltaT (F : Type) [Field F] (p : ℕ) : F :=
  ∏ j : Fin p, ∏ i ∈ range j.val, (-((i + 1 : ℕ) : F))

omit [Fintype F] [DecidableEq F] [Nonempty (Fin m)] in
theorem deltaT_ne_zero : deltaT F p ≠ 0 := by
  refine prod_ne_zero_iff.2 fun j _ => prod_ne_zero_iff.2 fun i hi => neg_ne_zero.2 ?_
  have := mem_range.1 hi
  exact natCast_ne_zero_of_lt p (by omega) (by have := j.2; omega)

omit [Fintype F] [DecidableEq F] in
theorem isSquare_mul_sq_iff {a b : F} (hb : b ≠ 0) : IsSquare (a * b ^ 2) ↔ IsSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / b, ?_⟩
    field_simp
    linear_combination hr
  · rintro ⟨r, rfl⟩
    exact ⟨r * b, by ring⟩

omit [Nonempty (Fin m)] in
theorem st_id_symm_iff (A : Matrix (Fin m) (Fin m) F) : st (RingHom.id F) A = A ↔ Aᵀ = A := by
  rw [st_id]

include hMb hCD in
/-- The class hypothesis, symmetric case with `p` odd. -/
theorem cls_odd (hp2 : ringChar F ≠ 2) (k : Matrix (Fin m) (Fin m) F)
    (r1 : st (RingHom.id F) D * k = k * C) (r2 : st (RingHom.id F) C * k = k * D) :
    Good (RingHom.id F) (Jm p (st (RingHom.id F) (tP p M C D)) * liftHom F p (Fin m) k) ↔
      Good (RingHom.id F) (deltaT F p • k) := by
  have hs := isNilpotent_st_tP hMb hCD (RingHom.id F)
  have hδ := deltaT_ne_zero (F := F) (p := p)
  have hpodd : p ≠ 2 := by rw [← ringChar.eq F p]; exact hp2
  obtain ⟨r, hr⟩ : ∃ r, p = 2 * r + 1 := by
    rcases hp.out.eq_two_or_odd' with h | ⟨r, hr⟩
    · exact absurd h hpodd
    · exact ⟨r, hr⟩
  rw [good_id_odd_iff hp2, good_id_odd_iff hp2, ← st_id, ← st_id, det_J_lift,
    prod_det_gP hs, det_smul, Fintype.card_fin]
  have hsym : st (RingHom.id F) (Jm p (st (RingHom.id F) (tP p M C D)) *
      liftHom F p (Fin m) k) = Jm p (st (RingHom.id F) (tP p M C D)) *
      liftHom F p (Fin m) k ↔ st (RingHom.id F) (deltaT F p • k) = deltaT F p • k := by
    rw [st_smul, RingHom.id_apply]
    constructor
    · intro h
      rw [st_of_st_J_lift _ _ h]
    · intro h
      have hk : st (RingHom.id F) k = k := smul_right_injective _ hδ h
      exact st_J_lift _ (fun _ => rfl) r1 r2 hk
  rw [hsym]
  refine and_congr_right fun _ => ?_
  have hpow : k.det ^ p = k.det * (k.det ^ r) ^ 2 := by rw [hr]; ring
  rw [hpow, ← deltaT, ← mul_assoc]
  constructor
  · rintro ⟨h1, h2⟩
    have hk : k.det ≠ 0 := by
      intro h0; apply h1; rw [h0]; simp
    exact ⟨mul_ne_zero (pow_ne_zero _ hδ) hk, (isSquare_mul_sq_iff (pow_ne_zero _ hk)).1 h2⟩
  · rintro ⟨h1, h2⟩
    have hk : k.det ≠ 0 := right_ne_zero_of_mul h1
    refine ⟨?_, (isSquare_mul_sq_iff (pow_ne_zero _ hk)).2 h2⟩
    exact mul_ne_zero h1 (pow_ne_zero _ (pow_ne_zero _ hk))

omit [Fintype F] [DecidableEq F] [Nonempty (Fin m)] in
omit hp [CharP F p] in
theorem dot_bdiag (B : Fin p → Matrix (Fin m) (Fin m) F) (X : Fin p × Fin m → F) :
    X ⬝ᵥ (bdiag B *ᵥ X) = ∑ j, blk X j ⬝ᵥ (B j *ᵥ blk X j) := by
  simp only [dotProduct, mulVec, bdiag, of_apply, blk, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · simp

omit [Fintype F] [DecidableEq F] [Nonempty (Fin m)] in
omit hp [CharP F p] in
theorem ins_dot_ins (j : Fin p) (x y : Fin m → F) : ins j x ⬝ᵥ ins j y = x ⬝ᵥ y := by
  simp only [dotProduct, ins, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl; simp [hl]
  · simp

omit [Nonempty (Fin m)] hp [CharP F p] in
include hCD in
/-- In the symmetric case, `k * tP C D` is alternating when `k` is. -/
theorem alt_tP {k : Matrix (Fin m) (Fin m) F}
    (r1 : st (RingHom.id F) D * k = k * C) (halt : ∀ y, y ⬝ᵥ (k *ᵥ y) = 0) (y : Fin m → F) :
    y ⬝ᵥ ((k * tP p M C D) *ᵥ y) = 0 := by
  have hcomm : Commute (uP p M C) (uP p M D) := (comm_uP (comm_uP hCD).symm).symm
  have iu : Intw k (uP p M (st (RingHom.id F) D)) (uP p M C) :=
    Intw.uP p M (r1 : Intw k _ _)
  have hterm : ∀ n : ℕ, y ⬝ᵥ ((k * (uP p M C * uP p M D) ^ n) *ᵥ y) = 0 := by
    intro n
    have i' := iu.pow n
    unfold Intw at i'
    rw [← st_uP, ← st_pow] at i'
    rw [hcomm.mul_pow, ← Matrix.mul_assoc, ← i', st_id, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
    exact halt _
  rw [tP, Matrix.mul_neg, Matrix.mul_sum, neg_mulVec, dotProduct_neg, Matrix.sum_mulVec,
    dotProduct_sum]
  simp [hterm]

include hMb hCD in
/-- The class hypothesis, symmetric case with `p = 2` (`δ = 1`). -/
theorem cls_two (hp2 : ringChar F = 2) (k : Matrix (Fin m) (Fin m) F)
    (r1 : st (RingHom.id F) D * k = k * C) (r2 : st (RingHom.id F) C * k = k * D) :
    Good (RingHom.id F) (Jm p (st (RingHom.id F) (tP p M C D)) * liftHom F p (Fin m) k) ↔
      Good (RingHom.id F) ((1 : F) • k) := by
  have hs := isNilpotent_st_tP hMb hCD (RingHom.id F)
  have hp2' : p = 2 := by rw [← ringChar.eq F p]; exact hp2
  rw [one_smul, good_id_two_iff hp2, good_id_two_iff hp2, ← st_id, ← st_id,
    det_J_lift_ne_zero_iff hs]
  have hsym : st (RingHom.id F) (Jm p (st (RingHom.id F) (tP p M C D)) *
      liftHom F p (Fin m) k) = Jm p (st (RingHom.id F) (tP p M C D)) *
      liftHom F p (Fin m) k ↔ st (RingHom.id F) k = k :=
    ⟨st_of_st_J_lift _ _, st_J_lift _ (fun _ => rfl) r1 r2⟩
  rw [hsym]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [J_lift_eq]
  constructor
  · rintro ⟨X, hX⟩
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hX
    rw [dot_bdiag]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [gP_intw _ r1 r2]
    have hj : j.val = 0 ∨ j.val = 1 := by have := j.2; omega
    rcases hj with h0 | h1
    · rw [h0, gP_zero, Matrix.mul_one]; exact hcon _
    · rw [h1, gP_succ, gP_zero, Matrix.one_mul, Matrix.mul_sub, sub_mulVec, dotProduct_sub,
        alt_tP hCD r1 hcon, Matrix.mul_smul, Matrix.mul_one, smul_mulVec, dotProduct_smul,
        hcon, smul_zero, sub_zero]
  · rintro ⟨x, hx⟩
    refine ⟨ins (fin0 p) x, ?_⟩
    rw [bdiag_ins, ins_dot_ins]
    simpa [fin0] using hx

end Classes

section Final

/-- Theorem 2 (Transpose Weyl transfer) on the raw counts. -/
theorem transpose_transfer (F : Type) [Field F] [Fintype F] [DecidableEq F] (m : ℕ)
    (hm : 0 < m) :
    Fintype.card {A : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F //
        A * Aᵀ - Aᵀ * A = 1} * Fintype.card {g : Matrix (Fin m) (Fin m) F // g * gᵀ = 1} =
      Fintype.card {g : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F //
          g * gᵀ = 1} * Fintype.card {X : Matrix (Fin m) (Fin m) F // X * Xᵀ = Xᵀ * X} := by
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have key : Nat.card {A : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F //
        A * st (RingHom.id F) A - st (RingHom.id F) A * A = 1} *
        Nat.card (USet (RingHom.id F) (Fin m)) =
      Nat.card (USet (RingHom.id F) (Fin (ringChar F * m))) *
        Nat.card {X : Matrix (Fin m) (Fin m) F //
          X * st (RingHom.id F) X = st (RingHom.id F) X * X} := by
    by_cases hp2 : ringChar F = 2
    · exact sigma_transfer (RingHom.id F) (fun _ => rfl) m hm 1 one_ne_zero
        (fun _ hMb _ _ hCD k r1 r2 => cls_two hMb hCD hp2 k r1 r2)
    · exact sigma_transfer (RingHom.id F) (fun _ => rfl) m hm (deltaT F (ringChar F))
        deltaT_ne_zero (fun _ hMb _ _ hCD k r1 r2 => cls_odd hMb hCD hp2 k r1 r2)
  simp only [USet, st_id, Nat.card_eq_fintype_card] at key
  exact key

/-- Theorem 4 (Hermitian Weyl transfer) on the raw counts. -/
theorem herm_transfer (K : Type) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (hq : Fintype.card K = q ^ 2) (m : ℕ) (hm : 0 < m) :
    Fintype.card {A : Matrix (Fin (ringChar K * m)) (Fin (ringChar K * m)) K //
        A * (A.map (fun x => x ^ q))ᵀ - (A.map (fun x => x ^ q))ᵀ * A = 1} *
        Fintype.card {g : Matrix (Fin m) (Fin m) K // g * (g.map (fun x => x ^ q))ᵀ = 1} =
      Fintype.card {g : Matrix (Fin (ringChar K * m)) (Fin (ringChar K * m)) K //
          g * (g.map (fun x => x ^ q))ᵀ = 1} *
        Fintype.card {X : Matrix (Fin m) (Fin m) K //
          X * (X.map (fun x => x ^ q))ᵀ = (X.map (fun x => x ^ q))ᵀ * X} := by
  have : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have key := sigma_transfer (Forms.conj hq) (Forms.conj_conj hq) m hm 1 one_ne_zero
    (fun _ hMb _ _ hCD k r1 r2 => cls_herm hMb hCD hq k r1 r2)
  simp only [USet, Nat.card_eq_fintype_card] at key
  exact key

end Final

end WeylTransferFiniteFields.Proofs
