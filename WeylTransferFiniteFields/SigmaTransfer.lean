/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Star
public import WeylTransferFiniteFields.TransferGL
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# The transfer for `A * A^* - A^* * A = 1`

Let `σ` be a ring involution of `F` and `A^* = st σ A`. Call `H` good when
`H = g^* g` for an invertible `g`. Write `cond g (P, Q)` for
`g^* g Q = P^* g^* g`; it says `g Q g⁻¹ = (g P g⁻¹)^*`.

* Counting pairs `(g, w)` with `cond g w` in two ways gives
  `|GL ι| |T ι| = ∑_w #{g | cond g w}` and, at size `m`,
  `|GL m| |N m| = ∑_{(C, D)} #{h | cond h (C, D)}`.
* The torsor of `TransferGL` turns the first sum into
  `|GL ι| / |GL m| * ∑_{(C, D)} #{g | cond g (Pt, Qt)}`.
* `#{g | g^* g ∈ S} = |U| * #(S ∩ good)`, and
  `H₀ ↦ J lift(δ⁻¹ H₀)` matches good solutions of `H₀ D = C^* H₀` with good
  solutions of `H Qt = Pt^* H`, given the class hypothesis `hcls`.

Together: `|T ι| |U m| = |U ι| |N m|` (`sigma_transfer_model`).

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix Finset

/-- A subtype of a product as a sigma type over the first factor. -/
def prodSubtypeSigma {A B : Type*} (c : A → B → Prop) :
    {x : A × B // c x.1 x.2} ≃ Σ a, {b // c a b} where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨(y.1, y.2.1), y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A subtype of a product as a sigma type over the second factor. -/
def prodSubtypeSigma' {A B : Type*} (c : A → B → Prop) :
    {x : A × B // c x.1 x.2} ≃ Σ b, {a // c a b} where
  toFun x := ⟨x.1.2, x.1.1, x.2⟩
  invFun y := ⟨(y.2.1, y.1), y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Generic

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (σ : F →+* F)
  {α : Type*} [Fintype α] [DecidableEq α]

/-- `st σ g` as a unit. -/
def stU (g : GL α F) : GL α F :=
  ⟨st σ g.val, st σ g⁻¹.val, by rw [← st_mul, Units.inv_mul, st_one],
    by rw [← st_mul, Units.mul_inv, st_one]⟩

omit [Fintype F] [DecidableEq F] in
@[simp] theorem stU_val (g : GL α F) : (stU σ g).val = st σ g.val := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem stU_inv_val (g : GL α F) : (stU σ g)⁻¹.val = st σ g⁻¹.val := rfl

omit [Fintype F] [DecidableEq F] in
theorem stU_mul (g h : GL α F) : stU σ (g * h) = stU σ h * stU σ g :=
  Units.ext (by simp [st_mul])

omit [Fintype F] [DecidableEq F] in
theorem stU_inv (g : GL α F) : stU σ g⁻¹ = (stU σ g)⁻¹ := Units.ext rfl

omit [Fintype F] [DecidableEq F] in
theorem st_conj (g : GL α F) (P : Matrix α α F) :
    st σ (g.val * P * g⁻¹.val) = (stU σ g)⁻¹.val * st σ P * (stU σ g).val := by
  simp only [st_mul, stU_val, stU_inv_val, Matrix.mul_assoc]

/-- `g^* g Q = P^* g^* g` iff `g Q g⁻¹ = (g P g⁻¹)^*`. -/
theorem cond_iff (g : GL α F) (P Q : Matrix α α F) :
    st σ g.val * g.val * Q = st σ P * (st σ g.val * g.val) ↔
      g.val * Q * g⁻¹.val = st σ (g.val * P * g⁻¹.val) := by
  rw [st_conj, ← stU_val σ g]
  set s := stU σ g
  constructor
  · intro h
    calc g.val * Q * g⁻¹.val = s⁻¹.val * (s.val * g.val * Q) * g⁻¹.val := by
          simp [Matrix.mul_assoc]
      _ = s⁻¹.val * (st σ P * (s.val * g.val)) * g⁻¹.val := by rw [h]
      _ = s⁻¹.val * st σ P * s.val := by simp [Matrix.mul_assoc]
  · intro h
    calc s.val * g.val * Q = s.val * (g.val * Q * g⁻¹.val) * g.val := by
          simp [Matrix.mul_assoc]
      _ = s.val * (s⁻¹.val * st σ P * s.val) * g.val := by rw [h]
      _ = st σ P * (s.val * g.val) := by simp [Matrix.mul_assoc]

/-- Matrices with `g g^* = 1`. -/
abbrev USet (σ : F →+* F) (α : Type*) [Fintype α] [DecidableEq α] :=
  {g : Matrix α α F // g * st σ g = 1}

/-- `H` is good when `H = g^* g` for an invertible `g`. -/
def Good (H : Matrix α α F) : Prop := ∃ g : GL α F, st σ g.val * g.val = H

/-- The fibre of `g ↦ g^* g` over a good matrix is a copy of the unitary set. -/
theorem card_fiber_good {H : Matrix α α F} (hH : Good σ H) :
    Nat.card {g : GL α F // st σ g.val * g.val = H} = Nat.card (USet σ α) := by
  obtain ⟨g₀, rfl⟩ := hH
  symm
  let toU : USet σ α → GL α F := fun u => ⟨u.1, st σ u.1, u.2, mul_eq_one_comm.1 u.2⟩
  have hval : ∀ u, (toU u).val = u.1 := fun _ => rfl
  refine Nat.card_eq_of_bijective (fun u => ⟨toU u * g₀, ?_⟩) ⟨?_, ?_⟩
  · rw [Units.val_mul, st_mul, hval, Matrix.mul_assoc, ← Matrix.mul_assoc (st σ u.1),
      mul_eq_one_comm.1 u.2, Matrix.one_mul]
  · intro u u' h
    have h1 : toU u = toU u' := mul_right_cancel (congrArg Subtype.val h)
    exact Subtype.ext (by rw [← hval, h1, hval])
  · rintro ⟨g, hg⟩
    have hU : stU σ g * g = stU σ g₀ * g₀ := Units.ext (by simpa using hg)
    have hu : (g * g₀⁻¹) * stU σ (g * g₀⁻¹) = 1 := by
      rw [stU_mul, stU_inv, ← mul_assoc, mul_assoc g, ← _root_.mul_inv_rev, ← hU, _root_.mul_inv_rev,
        ← mul_assoc, mul_inv_cancel, one_mul, inv_mul_cancel]
    refine ⟨⟨(g * g₀⁻¹).val, by simpa using congrArg Units.val hu⟩, ?_⟩
    apply Subtype.ext
    change toU _ * g₀ = g
    have : toU ⟨(g * g₀⁻¹).val, by simpa using congrArg Units.val hu⟩ = g * g₀⁻¹ :=
      Units.ext rfl
    rw [this, inv_mul_cancel_right]

/-- `#{g | P (g^* g)} = #{H | P H, H good} * |U|`. -/
theorem card_good_preimage (P : Matrix α α F → Prop) :
    Nat.card {g : GL α F // P (st σ g.val * g.val)} =
      Nat.card {H : Matrix α α F // P H ∧ Good σ H} * Nat.card (USet σ α) := by
  classical
  let f : {g : GL α F // P (st σ g.val * g.val)} → {H // P H ∧ Good σ H} :=
    fun g => ⟨st σ g.1.val * g.1.val, g.2, g.1, rfl⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have hf : ∀ H : {H // P H ∧ Good σ H}, Nat.card {x // f x = H} = Nat.card (USet σ α) := by
    intro H
    rw [← card_fiber_good σ H.2.2]
    apply Nat.card_congr
    exact { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
            invFun := fun y => ⟨⟨y.1, by rw [y.2]; exact H.2.1⟩, Subtype.ext y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  rw [Finset.sum_congr rfl (fun H _ => hf H), Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  simp only [Nat.card_eq_fintype_card]

/-- The condition `g^* g Q = P^* g^* g` on `(g, (P, Q))`. -/
def Cond (g : GL α F) (PQ : Matrix α α F × Matrix α α F) : Prop :=
  st σ g.val * g.val * PQ.2 = st σ PQ.1 * (st σ g.val * g.val)

/-- Counting `(g, (P, Q))` with `R (P, Q)` and `cond g (P, Q)`, over `g` first. -/
theorem card_pairs_cond (R : Matrix α α F × Matrix α α F → Prop)
    (hR : ∀ (g : GL α F) (PQ : Matrix α α F × Matrix α α F),
      R (g.val * PQ.1 * g⁻¹.val, g.val * PQ.2 * g⁻¹.val) ↔ R PQ) :
    Nat.card {x : GL α F × {PQ // R PQ} // Cond σ x.1 x.2.1} =
      Nat.card (GL α F) * Nat.card {A : Matrix α α F // R (A, st σ A)} := by
  classical
  have e : ∀ g : GL α F, {PQ : {PQ // R PQ} // Cond σ g PQ.1} ≃
      {A : Matrix α α F // R (A, st σ A)} := fun g =>
    { toFun := fun PQ => ⟨g.val * PQ.1.1.1 * g⁻¹.val, by
        rw [← (cond_iff σ g _ _).1 PQ.2]; exact (hR g _).2 PQ.1.2⟩
      invFun := fun A => ⟨⟨(g⁻¹.val * A.1 * g.val, g⁻¹.val * st σ A.1 * g.val), by
          have := (hR g⁻¹ (A.1, st σ A.1)).2 A.2
          simpa only [inv_inv] using this⟩, by
          show Cond σ g _
          rw [Cond, cond_iff]
          simp [Matrix.mul_assoc]⟩
      left_inv := by
        rintro ⟨⟨⟨P, Q⟩, hPQ⟩, hc⟩
        have hc' := (cond_iff σ g P Q).1 hc
        apply Subtype.ext; apply Subtype.ext
        simp only
        rw [← hc']
        ext1 <;> simp [Matrix.mul_assoc]
      right_inv := by
        rintro ⟨A, hA⟩
        apply Subtype.ext
        simp [Matrix.mul_assoc] }
  rw [Nat.card_congr (prodSubtypeSigma (fun g (PQ : {PQ // R PQ}) => Cond σ g PQ.1)),
    Nat.card_sigma, Finset.sum_congr rfl (fun g _ => Nat.card_congr (e g)),
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simp only [Nat.card_eq_fintype_card]

omit [DecidableEq F] in
/-- The same pairs, counted over `(P, Q)` first. -/
theorem card_pairs_cond' (S : Type*) [Fintype S] (v : S → Matrix α α F × Matrix α α F) :
    Nat.card {x : GL α F × S // Cond σ x.1 (v x.2)} =
      ∑ w : S, Nat.card {g : GL α F // Cond σ g (v w)} := by
  rw [Nat.card_congr (prodSubtypeSigma' (fun g w => Cond σ g (v w))), Nat.card_sigma]

/-- `cond` is invariant: `cond g (k P k⁻¹, k Q k⁻¹) ↔ cond (g k) (P, Q)`. -/
theorem cond_conj (g k : GL α F) (P Q : Matrix α α F) :
    Cond σ g (k.val * P * k⁻¹.val, k.val * Q * k⁻¹.val) ↔ Cond σ (g * k) (P, Q) := by
  rw [Cond, Cond, cond_iff, cond_iff]
  simp only [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

theorem card_cond_conj (k : GL α F) (P Q : Matrix α α F) :
    Nat.card {g : GL α F // Cond σ g (k.val * P * k⁻¹.val, k.val * Q * k⁻¹.val)} =
      Nat.card {g : GL α F // Cond σ g (P, Q)} := by
  apply Nat.card_congr
  exact (Equiv.subtypeEquiv (Equiv.mulRight k) (fun g => cond_conj σ g k P Q))

omit [Fintype F] [DecidableEq F] in
theorem good_st {H : Matrix α α F} (hσ : ∀ x, σ (σ x) = x) (hH : Good σ H) : st σ H = H := by
  obtain ⟨g, rfl⟩ := hH
  rw [st_mul, st_st σ hσ]

end Generic

section Main

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (σ : F →+* F)
  (hσ : ∀ x, σ (σ x) = x) {p : ℕ} [hp : Fact p.Prime] [CharP F p] {m : ℕ}
  [Nonempty (Fin m)] {M : ℕ}

local notation "ι" => Fin p × Fin m

include hσ in
/-- The good solutions of `H Qt = Pt^* H` match the good solutions of
`H₀ D = C^* H₀`. -/
theorem card_good_sol (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hM1 : 1 ≤ M) (δ : F) (hδ : δ ≠ 0)
    (hcls : ∀ (C D : Matrix (Fin m) (Fin m) F), Commute C D → ∀ k : Matrix (Fin m) (Fin m) F,
      st σ D * k = k * C → st σ C * k = k * D →
        (Good σ (Jm p (st σ (tP p M C D)) * liftHom F p (Fin m) k) ↔ Good σ (δ • k)))
    {C D : Matrix (Fin m) (Fin m) F} (hCD : Commute C D) :
    Nat.card {H : Matrix ι ι F // H * Qt p M C D = st σ (Pt p M C D) * H ∧ Good σ H} =
      Nat.card {H : Matrix (Fin m) (Fin m) F // H * D = st σ C * H ∧ Good σ H} := by
  have hJ : IsUnit (Jm p (st σ (tP p M C D))) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Jm, det_bdiag]
    refine prod_ne_zero_iff.2 fun k _ => det_gP_ne_zero (p := p) ?_ k.2
    exact st_isNilpotent σ ⟨_, tP_pow hMb hCD⟩
  set J := Jm p (st σ (tP p M C D)) with hJdef
  have hDC : Commute (st σ D) (st σ C) := st_commute σ hCD.symm
  have hδ' : δ⁻¹ * δ = 1 := inv_mul_cancel₀ hδ
  -- The relations for `k` from a good `H₀` with `H₀ D = C^* H₀`.
  have rel : ∀ H₀ : Matrix (Fin m) (Fin m) F, H₀ * D = st σ C * H₀ → Good σ H₀ →
      st σ D * (δ⁻¹ • H₀) = (δ⁻¹ • H₀) * C ∧ st σ C * (δ⁻¹ • H₀) = (δ⁻¹ • H₀) * D := by
    intro H₀ h hg
    have hs := good_st σ hσ hg
    have h' := congrArg (st σ) h
    rw [st_mul, st_mul, st_st σ hσ, hs] at h'
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_smul, Matrix.smul_mul, h']
    · rw [Matrix.mul_smul, Matrix.smul_mul, h]
  let f : {H : Matrix (Fin m) (Fin m) F // H * D = st σ C * H ∧ Good σ H} →
      {H : Matrix ι ι F // H * Qt p M C D = st σ (Pt p M C D) * H ∧ Good σ H} :=
    fun H₀ => ⟨J * liftHom F p (Fin m) (δ⁻¹ • H₀.1), by
      obtain ⟨r1, r2⟩ := rel H₀.1 H₀.2.1 H₀.2.2
      obtain ⟨-, i2⟩ := model_intw (p := p) (M := M) r1 r2
      refine ⟨?_, ?_⟩
      · rw [Matrix.mul_assoc, ← i2, ← Matrix.mul_assoc, J_Qt σ hMb hCD, Matrix.mul_assoc]
      · rw [hcls C D hCD _ r1 r2, smul_smul, mul_inv_cancel₀ hδ, one_smul]
        exact H₀.2.2⟩
  symm
  refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
  · intro H₀ H₀' h
    have h1 := congrArg Subtype.val h
    simp only [f] at h1
    have h2 := liftHom_injective (hJ.mul_left_cancel h1)
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero hδ) h2)
  · rintro ⟨H, hQ, hg⟩
    have hs := good_st σ hσ hg
    have hP : st σ (Qt p M C D) * H = H * Pt p M C D := by
      have h' := congrArg (st σ) hQ
      rw [st_mul, st_mul, st_st σ hσ, hs] at h'
      exact h'
    set u := hJ.unit
    have hu : u.val = J := hJ.unit_spec
    set K := u⁻¹.val * H
    have hJK : J * K = H := by rw [← hu]; simp [K]
    have hP' : Pt p M (st σ D) (st σ C) * K = K * Pt p M C D := by
      have e : J * Pt p M (st σ D) (st σ C) = st σ (Qt p M C D) * J := J_Pt σ hMb hCD
      rw [← hu] at e
      calc Pt p M (st σ D) (st σ C) * K
          = u⁻¹.val * (u.val * Pt p M (st σ D) (st σ C)) * u⁻¹.val * H := by
            simp [K, Matrix.mul_assoc]
        _ = u⁻¹.val * (st σ (Qt p M C D) * H) := by rw [e]; simp [Matrix.mul_assoc]
        _ = K * Pt p M C D := by rw [hP]; simp [K, Matrix.mul_assoc]
    have hQ' : Qt p M (st σ D) (st σ C) * K = K * Qt p M C D := by
      have e : J * Qt p M (st σ D) (st σ C) = st σ (Pt p M C D) * J := J_Qt σ hMb hCD
      rw [← hu] at e
      calc Qt p M (st σ D) (st σ C) * K
          = u⁻¹.val * (u.val * Qt p M (st σ D) (st σ C)) * u⁻¹.val * H := by
            simp [K, Matrix.mul_assoc]
        _ = u⁻¹.val * (st σ (Pt p M C D) * H) := by rw [e]; simp [Matrix.mul_assoc]
        _ = K * Qt p M C D := by rw [← hQ]; simp [K, Matrix.mul_assoc]
    obtain ⟨hK, r1, r2⟩ := model_fiber hMb hM1 hDC hCD K hP' hQ'
    set k := topLeft p K
    have hH : J * liftHom F p (Fin m) k = H := by rw [← hK, hJK]
    refine ⟨⟨δ • k, ?_, ?_⟩, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, ← r2]
    · rw [← hcls C D hCD k r1 r2, hH]; exact hg
    · apply Subtype.ext
      simp only [f]
      rw [smul_smul, inv_mul_cancel₀ hδ, one_smul, hH]

omit [Fintype F] [DecidableEq F] in
theorem conj_eq_conj_iff {α : Type*} [Fintype α] [DecidableEq α] (g : GL α F)
    (X Y : Matrix α α F) : g.val * X * g⁻¹.val = g.val * Y * g⁻¹.val ↔ X = Y := by
  constructor
  · intro h
    have := congrArg (fun Z => g⁻¹.val * Z * g.val) h
    simpa [Matrix.mul_assoc] using this
  · rintro rfl; rfl

include hσ in
/-- The transfer on `ι = Fin p × Fin m`, given the class hypothesis. -/
theorem sigma_transfer_model
    (hMa : ∀ x : Matrix ι ι F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M) (hM1 : 1 ≤ M)
    (δ : F) (hδ : δ ≠ 0)
    (hcls : ∀ (C D : Matrix (Fin m) (Fin m) F), Commute C D → ∀ k : Matrix (Fin m) (Fin m) F,
      st σ D * k = k * C → st σ C * k = k * D →
        (Good σ (Jm p (st σ (tP p M C D)) * liftHom F p (Fin m) k) ↔ Good σ (δ • k))) :
    Nat.card {A : Matrix ι ι F // A * st σ A - st σ A * A = 1} * Nat.card (USet σ (Fin m)) =
      Nat.card (USet σ ι) *
        Nat.card {X : Matrix (Fin m) (Fin m) F // X * st σ X = st σ X * X} := by
  -- Counting over `GL ι × W ι`.
  have hRw : ∀ (g : GL ι F) (PQ : Matrix ι ι F × Matrix ι ι F),
      (g.val * PQ.1 * g⁻¹.val) * (g.val * PQ.2 * g⁻¹.val) -
        (g.val * PQ.2 * g⁻¹.val) * (g.val * PQ.1 * g⁻¹.val) = 1 ↔
      PQ.1 * PQ.2 - PQ.2 * PQ.1 = 1 := by
    intro g PQ
    rw [conj_mul_conj, conj_mul_conj, ← sub_mul, ← mul_sub]
    have e1 : (1 : Matrix ι ι F) = g.val * 1 * g⁻¹.val := by simp
    rw [e1, conj_eq_conj_iff]
    simp
  have h1 : Nat.card {x : GL ι F × WeylSet F ι // Cond σ x.1 x.2.1} =
      Nat.card (GL ι F) * Nat.card {A : Matrix ι ι F // A * st σ A - st σ A * A = 1} :=
    card_pairs_cond σ (fun PQ => PQ.1 * PQ.2 - PQ.2 * PQ.1 = 1) hRw
  have h2 := card_pairs_cond' σ (WeylSet F ι) Subtype.val
  -- The torsor.
  let Fw : WeylSet F ι → ℕ := fun w => Nat.card {g : GL ι F // Cond σ g w.1}
  let f : CommSet F (Fin m) → ℕ := fun CD =>
    Nat.card {g : GL ι F // Cond σ g (Pt p M CD.1.1 CD.1.2, Qt p M CD.1.1 CD.1.2)}
  have h3 : (∑ w, Fw w) * Nat.card (GL (Fin m) F) = Nat.card (GL ι F) * ∑ CD, f CD := by
    have e1 : ∑ x : GL ι F × CommSet F (Fin m), Fw (psiMap (p := p) hMb x) =
        ∑ w, Nat.card (GL (Fin m) F) * Fw w := by
      rw [← Fintype.sum_fiberwise (psiMap (p := p) hMb)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_congr rfl (fun (i : {i // psiMap (p := p) hMb i = w}) _ =>
        congrArg Fw i.2), Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, card_fiber_nat hMa hMb hM1 w]
    have e2 : ∀ x : GL ι F × CommSet F (Fin m), Fw (psiMap (p := p) hMb x) = f x.2 := by
      intro x
      simp only [Fw, f, psiMap]
      exact card_cond_conj σ x.1 _ _
    rw [Finset.sum_mul, Finset.sum_congr rfl (fun w _ => mul_comm (Fw w) _), ← e1,
      Finset.sum_congr rfl (fun x _ => e2 x), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  -- Counting at size `m`.
  have hRc : ∀ (g : GL (Fin m) F) (PQ : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F),
      (g.val * PQ.1 * g⁻¹.val) * (g.val * PQ.2 * g⁻¹.val) =
        (g.val * PQ.2 * g⁻¹.val) * (g.val * PQ.1 * g⁻¹.val) ↔
      PQ.1 * PQ.2 = PQ.2 * PQ.1 := by
    intro g PQ
    rw [conj_mul_conj, conj_mul_conj, conj_eq_conj_iff]
  have h4 : Nat.card {x : GL (Fin m) F × CommSet F (Fin m) // Cond σ x.1 x.2.1} =
      Nat.card (GL (Fin m) F) *
        Nat.card {X : Matrix (Fin m) (Fin m) F // X * st σ X = st σ X * X} :=
    card_pairs_cond σ (fun PQ => PQ.1 * PQ.2 = PQ.2 * PQ.1) hRc
  have h5 := card_pairs_cond' σ (CommSet F (Fin m)) Subtype.val
  -- Pointwise comparison.
  have h6 : ∀ CD : CommSet F (Fin m),
      f CD * Nat.card (USet σ (Fin m)) =
        Nat.card (USet σ ι) * Nat.card {h : GL (Fin m) F // Cond σ h CD.1} := by
    rintro ⟨⟨C, D⟩, hCD⟩
    have hc : Commute C D := hCD
    have e1 := card_good_preimage σ (fun H : Matrix ι ι F =>
      H * Qt p M C D = st σ (Pt p M C D) * H)
    have e2 := card_good_preimage σ (fun H : Matrix (Fin m) (Fin m) F =>
      H * D = st σ C * H)
    have e3 := card_good_sol σ hσ hMb hM1 δ hδ hcls hc
    change Nat.card {g : GL ι F // st σ g.val * g.val * Qt p M C D =
        st σ (Pt p M C D) * (st σ g.val * g.val)} * _ =
      _ * Nat.card {h : GL (Fin m) F // st σ h.val * h.val * D = st σ C * (st σ h.val * h.val)}
    rw [e1, e2, e3]
    ring
  -- Assemble.
  have hG : 0 < Nat.card (GL ι F) * Nat.card (GL (Fin m) F) :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left hG
  have h7 : (∑ CD, f CD) * Nat.card (USet σ (Fin m)) =
      Nat.card (USet σ ι) * ∑ CD : CommSet F (Fin m),
        Nat.card {h : GL (Fin m) F // Cond σ h CD.1} := by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun CD _ => h6 CD
  have hT : Nat.card (GL ι F) * Nat.card {A : Matrix ι ι F // A * st σ A - st σ A * A = 1} =
      ∑ w, Fw w := h1.symm.trans h2
  have hN : Nat.card (GL (Fin m) F) *
      Nat.card {X : Matrix (Fin m) (Fin m) F // X * st σ X = st σ X * X} =
      ∑ CD : CommSet F (Fin m), Nat.card {h : GL (Fin m) F // Cond σ h CD.1} :=
    h4.symm.trans h5
  calc Nat.card (GL ι F) * Nat.card (GL (Fin m) F) *
        (Nat.card {A : Matrix ι ι F // A * st σ A - st σ A * A = 1} *
          Nat.card (USet σ (Fin m)))
      = (Nat.card (GL ι F) * Nat.card {A : Matrix ι ι F // A * st σ A - st σ A * A = 1}) *
          Nat.card (GL (Fin m) F) * Nat.card (USet σ (Fin m)) := by ring
    _ = Nat.card (GL ι F) * ((∑ CD, f CD) * Nat.card (USet σ (Fin m))) := by
        rw [hT, h3]; ring
    _ = Nat.card (GL ι F) * (Nat.card (USet σ ι) * (Nat.card (GL (Fin m) F) *
          Nat.card {X : Matrix (Fin m) (Fin m) F // X * st σ X = st σ X * X})) := by
        rw [h7, hN]
    _ = _ := by ring

end Main

section Final

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (σ : F →+* F)

omit [Fintype F] [DecidableEq F] in
theorem st_reindexAlgEquiv {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α']
    [DecidableEq α'] (e : α ≃ α') (A : Matrix α α F) :
    st σ (reindexAlgEquiv F F e A) = reindexAlgEquiv F F e (st σ A) := by
  ext i j
  simp [coe_reindexAlgEquiv]

theorem card_T_congr {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α']
    [DecidableEq α'] (e : α ≃ α') :
    Nat.card {A : Matrix α α F // A * st σ A - st σ A * A = 1} =
      Nat.card {A : Matrix α' α' F // A * st σ A - st σ A * A = 1} := by
  refine Nat.card_congr (Equiv.subtypeEquiv (reindexAlgEquiv F F e).toEquiv ?_)
  intro A
  change _ ↔ reindexAlgEquiv F F e A * st σ (reindexAlgEquiv F F e A) -
    st σ (reindexAlgEquiv F F e A) * reindexAlgEquiv F F e A = 1
  rw [st_reindexAlgEquiv, ← map_mul, ← map_mul, ← map_sub,
    ← map_one (reindexAlgEquiv F F e), (reindexAlgEquiv F F e).injective.eq_iff]

theorem card_U_congr {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α']
    [DecidableEq α'] (e : α ≃ α') :
    Nat.card (USet σ α) = Nat.card (USet σ α') := by
  refine Nat.card_congr (Equiv.subtypeEquiv (reindexAlgEquiv F F e).toEquiv ?_)
  intro A
  change _ ↔ reindexAlgEquiv F F e A * st σ (reindexAlgEquiv F F e A) = 1
  rw [st_reindexAlgEquiv, ← map_mul, ← map_one (reindexAlgEquiv F F e),
    (reindexAlgEquiv F F e).injective.eq_iff]

/-- The σ-transfer `T_{pm} |U_m| = |U_{pm}| N_m`, given the class hypothesis. -/
theorem sigma_transfer (hσ : ∀ x, σ (σ x) = x) (m : ℕ) (hm : 0 < m) (δ : F) (hδ : δ ≠ 0)
    (hcls : ∀ M : ℕ, (∀ x : Matrix (Fin m) (Fin m) F,
        x ^ ringChar F ^ (2 * M) = x ^ ringChar F ^ M) →
      ∀ (C D : Matrix (Fin m) (Fin m) F), Commute C D → ∀ k : Matrix (Fin m) (Fin m) F,
        st σ D * k = k * C → st σ C * k = k * D →
          (Good σ (Jm (ringChar F) (st σ (tP (ringChar F) M C D)) *
            liftHom F (ringChar F) (Fin m) k) ↔ Good σ (δ • k))) :
    Nat.card {A : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F //
        A * st σ A - st σ A * A = 1} * Nat.card (USet σ (Fin m)) =
      Nat.card (USet σ (Fin (ringChar F * m))) *
        Nat.card {X : Matrix (Fin m) (Fin m) F // X * st σ X = st σ X * X} := by
  have hc : CharP F (ringChar F) := ringChar.charP F
  generalize ringChar F = p at hc hcls ⊢
  have := hc
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set N := Fintype.card (Matrix (Fin p × Fin m) (Fin p × Fin m) F) +
    Fintype.card (Matrix (Fin m) (Fin m) F)
  have hMa : ∀ x : Matrix (Fin p × Fin m) (Fin p × Fin m) F,
      x ^ p ^ (2 * N.factorial) = x ^ p ^ N.factorial :=
    pow_pow_two_factorial p (by omega)
  have hMb : ∀ x : Matrix (Fin m) (Fin m) F,
      x ^ p ^ (2 * N.factorial) = x ^ p ^ N.factorial :=
    pow_pow_two_factorial p (by omega)
  have key := sigma_transfer_model σ hσ hMa hMb (Nat.factorial_pos N) δ hδ (hcls _ hMb)
  let e : Fin (p * m) ≃ Fin p × Fin m := finProdFinEquiv.symm
  rw [card_T_congr σ e, card_U_congr σ e]
  exact key

end Final

end WeylTransferFiniteFields.Proofs
