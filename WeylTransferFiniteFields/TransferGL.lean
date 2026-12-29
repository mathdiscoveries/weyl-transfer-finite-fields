/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.Structure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

/-!
# The Weyl-pair count over `GL`

Let `F` be a finite field of characteristic `p` and `ι = Fin p × Fin m` with `m ≥ 1`.
Choose `M ≥ 1` with `x ^ p ^ (2*M) = x ^ p ^ M` for all square matrices over `F`
of sizes `m` and `p*m`. The map
`Ψ (g, C, D) = (g Pt(C, D) g⁻¹, g Qt(C, D) g⁻¹)` from `GL ι × Comm m` to
the Weyl pairs on `ι` is onto (`weyl_structure`), and each fibre is a
`GL m`-torsor: `h ↦ (g₀ lift h, h⁻¹ C₀ h, h⁻¹ D₀ h)` (`model_fiber`,
`model_intw`). Counting gives
`W(ι) · |GL m| = |GL ι| · |Comm m|`, and reindexing transfers it to
`Fin (p * m)`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix Finset

section Units

variable {R : Type*} [Monoid R]

theorem conj_mul_conj (g : Rˣ) (x y : R) :
    (↑g * x * ↑g⁻¹) * (↑g * y * ↑g⁻¹) = ↑g * (x * y) * ↑g⁻¹ := by
  simp [mul_assoc]

theorem conj_eq_of_intw (g k : Rˣ) {a a' : R} (h : a * ↑k = ↑k * a') :
    ↑(g * k) * a' * ↑(g * k)⁻¹ = ↑g * a * ↑g⁻¹ := by
  simp only [Units.val_mul, _root_.mul_inv_rev]
  rw [mul_assoc (↑g : R) ↑k a', ← h]
  simp [mul_assoc]

theorem intw_of_conj_eq (g g₀ : Rˣ) {a a₀ : R}
    (h : ↑g * a * ↑g⁻¹ = ↑g₀ * a₀ * ↑g₀⁻¹) :
    a₀ * ↑(g₀⁻¹ * g) = ↑(g₀⁻¹ * g) * a := by
  calc a₀ * ↑(g₀⁻¹ * g) = ↑g₀⁻¹ * (↑g₀ * a₀ * ↑g₀⁻¹) * ↑g := by simp [mul_assoc]
    _ = ↑g₀⁻¹ * (↑g * a * ↑g⁻¹) * ↑g := by rw [h]
    _ = ↑(g₀⁻¹ * g) * a := by simp [mul_assoc]

end Units

theorem conj_comm_eq_one {R : Type*} [Ring R] (g : Rˣ) {a b : R} (h : a * b - b * a = 1) :
    (↑g * a * ↑g⁻¹) * (↑g * b * ↑g⁻¹) - (↑g * b * ↑g⁻¹) * (↑g * a * ↑g⁻¹) = 1 := by
  rw [conj_mul_conj, conj_mul_conj, ← sub_mul, ← mul_sub, h, mul_one, Units.mul_inv]

section Reindex

/-- A ring isomorphism preserves the number of pairs with `x y - y x = 1`. -/
theorem card_weyl_congr {R S : Type*} [Ring R] [Ring S] [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S] (f : R ≃+* S) :
    Fintype.card {AB : R × R // AB.1 * AB.2 - AB.2 * AB.1 = 1} =
      Fintype.card {AB : S × S // AB.1 * AB.2 - AB.2 * AB.1 = 1} := by
  refine Fintype.card_congr (Equiv.subtypeEquiv (f.toEquiv.prodCongr f.toEquiv) ?_)
  intro x
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, RingEquiv.toEquiv_eq_coe,
    RingEquiv.coe_toEquiv]
  rw [← map_mul, ← map_mul, ← map_sub, ← map_one f, f.injective.eq_iff]

/-- A ring isomorphism preserves the number of commuting pairs. -/
theorem card_comm_congr {R S : Type*} [Ring R] [Ring S] [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S] (f : R ≃+* S) :
    Fintype.card {AB : R × R // AB.1 * AB.2 = AB.2 * AB.1} =
      Fintype.card {AB : S × S // AB.1 * AB.2 = AB.2 * AB.1} := by
  refine Fintype.card_congr (Equiv.subtypeEquiv (f.toEquiv.prodCongr f.toEquiv) ?_)
  intro x
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, RingEquiv.toEquiv_eq_coe,
    RingEquiv.coe_toEquiv]
  rw [← map_mul, ← map_mul, f.injective.eq_iff]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem card_GL_congr {α α' : Type*} [Fintype α] [DecidableEq α] [Fintype α']
    [DecidableEq α'] (e : α ≃ α') :
    Fintype.card (GL α F) = Fintype.card (GL α' F) :=
  Fintype.card_congr (Units.mapEquiv (reindexAlgEquiv F F e).toMulEquiv).toEquiv

end Reindex

section Torsor

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} [hp : Fact p.Prime]
  [CharP F p] {m : ℕ} [Nonempty (Fin m)]

local notation "ι" => Fin p × Fin m

/-- Weyl pairs on `α`. -/
abbrev WeylSet (F : Type*) [Field F] (α : Type*) [Fintype α] [DecidableEq α] :=
  {AB : Matrix α α F × Matrix α α F // AB.1 * AB.2 - AB.2 * AB.1 = 1}

/-- Commuting pairs on `β`. -/
abbrev CommSet (F : Type*) [Field F] (β : Type*) [Fintype β] [DecidableEq β] :=
  {CD : Matrix β β F × Matrix β β F // CD.1 * CD.2 = CD.2 * CD.1}

/-- `Ψ (g, C, D) = (g Pt g⁻¹, g Qt g⁻¹)`. -/
def psiMap {M : ℕ} (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
    (x : GL ι F × CommSet F (Fin m)) : WeylSet F ι :=
  ⟨((x.1 : Matrix ι ι F) * Pt p M x.2.1.1 x.2.1.2 * ((x.1⁻¹ : GL ι F) : Matrix ι ι F),
    (x.1 : Matrix ι ι F) * Qt p M x.2.1.1 x.2.1.2 * ((x.1⁻¹ : GL ι F) : Matrix ι ι F)),
    conj_comm_eq_one _ (Pt_Qt_comm hMb x.2.2)⟩

variable {M : ℕ}
  (hMa : ∀ x : Matrix (Fin p × Fin m) (Fin p × Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M)
  (hMb : ∀ x : Matrix (Fin m) (Fin m) F, x ^ p ^ (2 * M) = x ^ p ^ M) (hM1 : 1 ≤ M)

/-- The lift `GL m → GL ι`. -/
def liftU : GL (Fin m) F →* GL ι F := Units.map (liftHom F p (Fin m)).toMonoidHom

omit [DecidableEq F] in
include hMa hM1 in
theorem psiMap_surjective : Function.Surjective (psiMap (p := p) hMb) := by
  rintro ⟨⟨P, Q⟩, hPQ⟩
  obtain ⟨Φ, C, D, hΦ, hCD, hP, hQ⟩ :=
    weyl_structure hMa hM1 m (by simp) (P := P) (Q := Q) hPQ
  have hu : IsUnit Φ := mulVec_injective_iff_isUnit.1 hΦ.1
  refine ⟨(hu.unit, ⟨(C, D), hCD.eq⟩), ?_⟩
  have e : ∀ A A' : Matrix ι ι F, A * Φ = Φ * A' →
      hu.unit.val * A' * hu.unit⁻¹.val = A := by
    intro A A' h
    have h' : A * hu.unit.val = hu.unit.val * A' := by rwa [IsUnit.unit_spec]
    rw [← h', Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  apply Subtype.ext
  exact Prod.ext (e _ _ hP) (e _ _ hQ)

include hMa hM1 in
theorem card_fiber (w : WeylSet F ι) :
    Fintype.card {x // psiMap (p := p) hMb x = w} = Fintype.card (GL (Fin m) F) := by
  obtain ⟨⟨g₀, ⟨⟨C₀, D₀⟩, hCD₀⟩⟩, rfl⟩ := psiMap_surjective hMa hMb hM1 w
  have hc : ∀ (h : GL (Fin m) F) (C : Matrix (Fin m) (Fin m) F),
      C * h.val = h.val * (h⁻¹.val * C * h.val) := by
    intro h C; simp [Matrix.mul_assoc]
  have hcomm : ∀ (h : GL (Fin m) F),
      (h⁻¹.val * C₀ * h.val) * (h⁻¹.val * D₀ * h.val) =
        (h⁻¹.val * D₀ * h.val) * (h⁻¹.val * C₀ * h.val) := by
    intro h
    have e := conj_mul_conj h⁻¹
    rw [inv_inv] at e
    rw [e, e, hCD₀]
  let f : GL (Fin m) F → {x // psiMap (p := p) hMb x = psiMap hMb (g₀, ⟨(C₀, D₀), hCD₀⟩)} :=
    fun h => ⟨(g₀ * liftU h, ⟨(h⁻¹.val * C₀ * h.val, h⁻¹.val * D₀ * h.val), hcomm h⟩), by
      obtain ⟨h1, h2⟩ := model_intw (p := p) (M := M) (hc h C₀) (hc h D₀)
      simp only [psiMap]
      congr 2
      · exact conj_eq_of_intw g₀ (liftU h) h1
      · exact conj_eq_of_intw g₀ (liftU h) h2⟩
  symm
  refine Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩
  · intro h h' hh
    have e1 : g₀ * liftU h = g₀ * liftU h' := congrArg (fun x => x.1.1) hh
    have e2 := congrArg Units.val (mul_left_cancel e1)
    simp only [liftU, Units.coe_map] at e2
    exact Units.ext (liftHom_injective e2)
  · rintro ⟨⟨g, ⟨⟨C, D⟩, hCD⟩⟩, hy⟩
    simp only [psiMap, Subtype.mk.injEq, Prod.mk.injEq] at hy
    obtain ⟨hyP, hyQ⟩ := hy
    have kP := intw_of_conj_eq g g₀ hyP
    have kQ := intw_of_conj_eq g g₀ hyQ
    have kP' := intw_of_conj_eq g₀ g hyP.symm
    have kQ' := intw_of_conj_eq g₀ g hyQ.symm
    obtain ⟨hK, hC, hD⟩ := model_fiber hMb hM1 hCD₀ hCD _ kP kQ
    obtain ⟨hK', -, -⟩ := model_fiber hMb hM1 hCD hCD₀ _ kP' kQ'
    set K := ((g₀⁻¹ * g : GL ι F) : Matrix ι ι F) with hKdef
    set K' := ((g⁻¹ * g₀ : GL ι F) : Matrix ι ι F) with hK'def
    have hKK : K * K' = 1 := by
      rw [hKdef, hK'def, ← Units.val_mul]; simp [mul_assoc]
    have hK'K : K' * K = 1 := by
      rw [hKdef, hK'def, ← Units.val_mul]; simp [mul_assoc]
    set h := topLeft p K
    set h' := topLeft p K'
    have hh : h * h' = 1 := liftHom_injective (F := F) (p := p)
      (by rw [map_mul, map_one, ← hK, ← hK', hKK])
    have hh' : h' * h = 1 := liftHom_injective (F := F) (p := p)
      (by rw [map_mul, map_one, ← hK, ← hK', hK'K])
    let u : GL (Fin m) F := ⟨h, h', hh, hh'⟩
    refine ⟨u, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      change (g₀ : Matrix ι ι F) * liftHom F p (Fin m) h = g
      rw [← hK, hKdef, ← Units.val_mul, mul_inv_cancel_left]
    · apply Subtype.ext
      apply Prod.ext
      · change h' * C₀ * h = C
        rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hh', Matrix.one_mul]
      · change h' * D₀ * h = D
        rw [Matrix.mul_assoc, hD, ← Matrix.mul_assoc, hh', Matrix.one_mul]

include hMa hM1 in
theorem card_fiber_nat (w : WeylSet F ι) :
    Nat.card {x // psiMap (p := p) hMb x = w} = Nat.card (GL (Fin m) F) := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_fiber hMa hMb hM1]

include hMa hMb hM1 in
theorem card_weyl_model :
    Fintype.card (WeylSet F ι) * Fintype.card (GL (Fin m) F) =
      Fintype.card (GL ι F) * Fintype.card (CommSet F (Fin m)) := by
  rw [← Fintype.card_prod (GL ι F) (CommSet F (Fin m)),
    Fintype.card_eq_sum_ones (α := GL ι F × CommSet F (Fin m)),
    ← Fintype.sum_fiberwise (psiMap (p := p) hMb) (fun _ => 1)]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl (fun w _ => card_fiber hMa hMb hM1 w), Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

end Torsor

section Final

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The transfer identity over `GL`, on `Fin (ringChar F * m)`. -/
theorem weyl_transfer_gl (m : ℕ) (hm : 0 < m) :
    Fintype.card {AB : Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F ×
        Matrix (Fin (ringChar F * m)) (Fin (ringChar F * m)) F //
        AB.1 * AB.2 - AB.2 * AB.1 = 1} * Fintype.card (GL (Fin m) F) =
      Fintype.card (GL (Fin (ringChar F * m)) F) *
        Fintype.card {CD : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F //
          CD.1 * CD.2 = CD.2 * CD.1} := by
  have hc : CharP F (ringChar F) := ringChar.charP F
  generalize ringChar F = p at hc ⊢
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
  have key := card_weyl_model hMa hMb (Nat.factorial_pos N)
  let e : Fin (p * m) ≃ Fin p × Fin m := finProdFinEquiv.symm
  rw [card_weyl_congr (reindexAlgEquiv F F e).toRingEquiv, card_GL_congr e]
  exact key

end Final

end WeylTransferFiniteFields.Proofs
