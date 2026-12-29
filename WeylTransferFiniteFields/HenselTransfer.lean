/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.NilpotentPairs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

/-!
# Hensel lift and primary-to-nilpotent torsor transfer

For any finite field `F` (`|F| = q`), any monic irreducible polynomial `P ∈ F[X]`
of degree `d = P.natDegree`, residue field `K = AdjoinRoot P` (`|K| = q^d`), and
exponent `e : ℕ`:

* `poly_taylor_mod`: first-order polynomial Taylor expansion over any commutative ring;
* `henselEquiv` (requiring positive exponent `e ≥ 1`): since finite fields are perfect
  (`PerfectField.ofFinite`), `P` is separable (`IsCoprime P P.derivative`), so Newton
  iteration lifts `X mod P` to a root `α` of `P` in `R = AdjoinRoot (P ^ e)`, giving an
  `F`-algebra isomorphism `AdjoinRoot (X ^ e : Polynomial K) ≃ₐ[F] AdjoinRoot (P ^ e)`;
* `primCommCount_mul_card_GL` (for every `e : ℕ`): for `e ≥ 1`, transporting the
  `K[T]/(T^e)`-module structure via `henselEquiv` yields the `GL_e(K)`-torsor transfer
  `primCommCount F P e * |GL_e(K)| = |GL_{d*e}(F)| * nilpCommTotal K e`, while the
  boundary case `e = 0` is proved separately by counting singletons (`1 * 1 = 1 * 1`).

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs.FeitFine

open Matrix Polynomial LinearMap Module Finset

section TaylorAndNilpotency

/-- Conjugation preserves matrix multiplication. -/
theorem gl_conj_mul_conj {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (g : GL ι R) (A B : Matrix ι ι R) :
    (g.val * A * g⁻¹.val) * (g.val * B * g⁻¹.val) = g.val * (A * B) * g⁻¹.val := by
  calc (g.val * A * g⁻¹.val) * (g.val * B * g⁻¹.val)
      = g.val * A * (g⁻¹.val * g.val) * B * g⁻¹.val := by simp [Matrix.mul_assoc]
    _ = g.val * (A * B) * g⁻¹.val := by simp [Matrix.mul_assoc]

/-- Intertwining yields equality of conjugates. -/
theorem gl_conj_eq_of_intw {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (g₀ h : GL ι R) {A₀ A₁ : Matrix ι ι R}
    (hintw : A₀ * h.val = h.val * A₁) :
    (g₀ * h).val * A₁ * (g₀ * h)⁻¹.val = g₀.val * A₀ * g₀⁻¹.val := by
  calc (g₀ * h).val * A₁ * (g₀ * h)⁻¹.val
      = g₀.val * (h.val * A₁) * (h⁻¹.val * g₀⁻¹.val) := by
          simp [Units.val_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
    _ = g₀.val * (A₀ * h.val) * (h⁻¹.val * g₀⁻¹.val) := by rw [hintw]
    _ = g₀.val * A₀ * (h.val * h⁻¹.val) * g₀⁻¹.val := by simp [Matrix.mul_assoc]
    _ = g₀.val * A₀ * g₀⁻¹.val := by simp [Matrix.mul_assoc]

/-- Equality of conjugates yields an intertwiner `g₀⁻¹ * g`. -/
theorem gl_intw_of_conj_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (g g₀ : GL ι R) {A A₀ : Matrix ι ι R}
    (hconj : g.val * A * g⁻¹.val = g₀.val * A₀ * g₀⁻¹.val) :
    A₀ * (g₀⁻¹ * g).val = (g₀⁻¹ * g).val * A := by
  have h1 : g₀⁻¹.val * (g.val * A * g⁻¹.val) * g.val =
      g₀⁻¹.val * (g₀.val * A₀ * g₀⁻¹.val) * g.val := by rw [hconj]
  have hL : g₀⁻¹.val * (g.val * A * g⁻¹.val) * g.val = (g₀⁻¹ * g).val * A := by
    calc g₀⁻¹.val * (g.val * A * g⁻¹.val) * g.val
        = (g₀⁻¹.val * g.val) * A * (g⁻¹.val * g.val) := by simp [Matrix.mul_assoc]
      _ = (g₀⁻¹ * g).val * A := by simp [Units.val_mul]
  have hR : g₀⁻¹.val * (g₀.val * A₀ * g₀⁻¹.val) * g.val = A₀ * (g₀⁻¹ * g).val := by
    calc g₀⁻¹.val * (g₀.val * A₀ * g₀⁻¹.val) * g.val
        = (g₀⁻¹.val * g₀.val) * A₀ * (g₀⁻¹.val * g.val) := by simp [Matrix.mul_assoc]
      _ = A₀ * (g₀⁻¹ * g).val := by simp [Units.val_mul]
  rw [hL, hR] at h1
  exact h1.symm

/-- Conjugation preserves powers of matrices. -/
theorem gl_conj_pow {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (g : GL ι R) (A : Matrix ι ι R) (m : ℕ) :
    (g.val * A * g⁻¹.val) ^ m = g.val * A ^ m * g⁻¹.val := by
  induction m with
  | zero => simp
  | succ m ihm => rw [pow_succ, pow_succ, ihm, gl_conj_mul_conj]

/-- Conjugation by `g : GL ι R` is injective. -/
theorem gl_conj_injective {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (g : GL ι R) {A B : Matrix ι ι R}
    (h : g.val * A * g⁻¹.val = g.val * B * g⁻¹.val) : A = B := by
  calc A = g⁻¹.val * (g.val * A * g⁻¹.val) * g.val := by simp [Matrix.mul_assoc]
    _ = g⁻¹.val * (g.val * B * g⁻¹.val) * g.val := by rw [h]
    _ = B := by simp [Matrix.mul_assoc]

/-- If `A₁ * X = X * A₂` in an `R`-algebra `S`, then `aeval A₁ q * X = X * aeval A₂ q`
for every polynomial `q : Polynomial R`. -/
theorem aeval_intw {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    {A₁ A₂ X : S} (h : A₁ * X = X * A₂) (q : Polynomial R) :
    Polynomial.aeval A₁ q * X = X * Polynomial.aeval A₂ q := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, add_mul, mul_add, ih₁, ih₂]
  | monomial m c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm]
    congr 1
    induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ, pow_succ, mul_assoc, h, ← mul_assoc, ihm, mul_assoc]

/-- Conjugation by `g : GL ι R` commutes with `Polynomial.aeval`. -/
theorem gl_conj_aeval {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (g : GL ι R) (A : Matrix ι ι R) (q : Polynomial R) :
    Polynomial.aeval (g.val * A * g⁻¹.val) q = g.val * Polynomial.aeval A q * g⁻¹.val := by
  have hintw : (g.val * A * g⁻¹.val) * g.val = g.val * A := by simp [Matrix.mul_assoc]
  have h := aeval_intw hintw q
  calc Polynomial.aeval (g.val * A * g⁻¹.val) q
      = (Polynomial.aeval (g.val * A * g⁻¹.val) q * g.val) * g⁻¹.val := by simp [Matrix.mul_assoc]
    _ = g.val * Polynomial.aeval A q * g⁻¹.val := by rw [h, Matrix.mul_assoc]

/-- Reindexing preserves the cardinality of `GL`. -/
theorem gl_card_congr {ι₁ ι₂ F : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Field F] [Fintype F] [DecidableEq F]
    (e : ι₁ ≃ ι₂) :
    Fintype.card (GL ι₁ F) = Fintype.card (GL ι₂ F) :=
  Fintype.card_congr (Units.mapEquiv (Matrix.reindexAlgEquiv F F e).toMulEquiv).toEquiv

/-- First-order polynomial Taylor expansion over any commutative ring:
`P.eval (a + h) = P.eval a + P.derivative.eval a * h + h ^ 2 * Q`. -/
theorem poly_taylor_mod {R : Type*} [CommRing R] (P : Polynomial R) (a h : R) :
    ∃ Q : R, P.eval (a + h) = P.eval a + P.derivative.eval a * h + h ^ 2 * Q := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨Qp, hp⟩ := ihp
    obtain ⟨Qq, hq⟩ := ihq
    refine ⟨Qp + Qq, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    rw [hp, hq]
    ring
  | monomial n c =>
    have hpow : ∀ m : ℕ, ∃ Q : R,
        (a + h) ^ m = a ^ m + (m : R) * a ^ (m - 1) * h + h ^ 2 * Q := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ihm =>
        cases m with
        | zero => exact ⟨0, by simp⟩
        | succ m =>
          obtain ⟨Q, hQ⟩ := ihm
          refine ⟨((m + 1 : ℕ) : R) * a ^ m + (a + h) * Q, ?_⟩
          rw [pow_succ', hQ]
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ring
    obtain ⟨Q, hQ⟩ := hpow n
    refine ⟨c * Q, ?_⟩
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      Polynomial.eval_monomial, hQ]
    ring

/-- Over a field `K`, an `e × e` matrix `N` is nilpotent iff `N ^ e = 0`. -/
theorem isNilpotent_matrix_iff_pow_eq_zero {K : Type*} [Field K] {e : ℕ}
    (N : Matrix (Fin e) (Fin e) K) : IsNilpotent N ↔ N ^ e = 0 := by
  constructor
  · rintro ⟨m, hm⟩
    -- Consider the ascending chain of kernels `ker (N^k)` in `Fin e → K`
    let f : Module.End K (Fin e → K) := Matrix.toLin' N
    have hfpow : ∀ k, (f ^ k : Module.End K (Fin e → K)) = Matrix.toLin' (N ^ k) := fun k => by
      induction k with
      | zero => exact Matrix.toLin'_one.symm
      | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.toLin'_mul]; rfl
    have hker_mono : ∀ k, LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ (k + 1)) := by
      intro k v hv
      rw [LinearMap.mem_ker, pow_succ', Module.End.mul_apply, LinearMap.mem_ker.mp hv, map_zero]
    have hker_stab : ∀ k, LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1)) →
        ∀ j, LinearMap.ker (f ^ (k + j)) = LinearMap.ker (f ^ k) := by
      intro k hk j
      induction j with
      | zero => simp
      | succ j ih =>
        apply le_antisymm
        · intro v hv
          rw [← ih, LinearMap.mem_ker]
          have hv' : (f ^ (k + 1)) ((f ^ j) v) = 0 := by
            rw [← Module.End.mul_apply, ← pow_add]
            have hadd : k + 1 + j = k + (j + 1) := by omega
            rw [hadd]
            exact LinearMap.mem_ker.mp hv
          have hmem : (f ^ j) v ∈ LinearMap.ker (f ^ (k + 1)) := hv'
          rw [← hk, LinearMap.mem_ker] at hmem
          rw [← Module.End.mul_apply, ← pow_add] at hmem
          exact hmem
        · rw [← ih]
          exact hker_mono (k + j)
    -- If `ker (f^e) ≠ ⊤`, then every step `0 ≤ k < e` must strictly increase `finrank (ker (f^k))`
    have htop : LinearMap.ker (f ^ e) = ⊤ := by
      by_contra hne
      have hstrict : ∀ k ≤ e, k ≤ Module.finrank K (LinearMap.ker (f ^ k)) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          have hle := ih (by omega)
          by_cases heq : LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1))
          · exfalso
            have hker_top : LinearMap.ker (f ^ m) = ⊤ := by
              rw [hfpow m, hm, map_zero]; exact LinearMap.ker_zero
            have hke : LinearMap.ker (f ^ e) = LinearMap.ker (f ^ k) := by
              have := hker_stab k heq (e - k)
              rwa [Nat.add_sub_of_le (by omega)] at this
            by_cases hkm : k ≤ m
            · have hkm_eq := hker_stab k heq (m - k)
              rw [Nat.add_sub_of_le hkm, hker_top] at hkm_eq
              exact hne (hke.trans hkm_eq.symm)
            · have hle_em : LinearMap.ker (f ^ m) ≤ LinearMap.ker (f ^ e) := by
                have hmono : ∀ a b, a ≤ b → LinearMap.ker (f ^ a) ≤ LinearMap.ker (f ^ b) := by
                  intro a b hab
                  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
                  clear hab
                  induction d with
                  | zero => exact le_rfl
                  | succ d ihd => exact le_trans ihd (hker_mono (a + d))
                exact hmono m e (by omega)
              rw [hker_top, top_le_iff] at hle_em
              exact hne hle_em
          · have hlt : LinearMap.ker (f ^ k) < LinearMap.ker (f ^ (k + 1)) :=
              lt_of_le_of_ne (hker_mono k) heq
            have hfin := Submodule.finrank_lt_finrank_of_lt hlt
            omega
      have he := hstrict e le_rfl
      have htop_eq : LinearMap.ker (f ^ e) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hle := Submodule.finrank_le (LinearMap.ker (f ^ e))
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle ⊢
        omega
      exact hne htop_eq
    apply Matrix.toLin'.injective
    rw [map_zero, ← hfpow e]
    apply LinearMap.ext; intro v
    have hv : v ∈ LinearMap.ker (f ^ e) := by rw [htop]; trivial
    exact LinearMap.mem_ker.mp hv
  · intro h
    exact ⟨e, h⟩

end TaylorAndNilpotency

section HenselLift

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- Cardinality of `AdjoinRoot f` for a monic polynomial `f` over a finite field `F`. -/
theorem card_adjoinRoot_monic {f : Polynomial F} (hf : f.Monic) :
    Nat.card (AdjoinRoot f) = Fintype.card F ^ f.natDegree := by
  let b : Basis (Fin f.natDegree) F (AdjoinRoot f) := AdjoinRoot.powerBasisAux' hf
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Ring homomorphism out of `AdjoinRoot f` into a (possibly noncommutative) `R`-algebra `S`
sending `root f` to any element `x : S` with `aeval x f = 0`. -/
noncomputable def adjoinRootLiftNC {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (f : Polynomial R) (x : S) (hx : Polynomial.aeval x f = 0) :
    AdjoinRoot f →+* S :=
  Ideal.Quotient.lift (Ideal.span {f}) (Polynomial.aeval x).toRingHom fun g hg => by
    rw [Ideal.mem_span_singleton] at hg
    obtain ⟨q, rfl⟩ := hg
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, hx, zero_mul]

theorem adjoinRootLiftNC_mk {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (f : Polynomial R) (x : S) (hx : Polynomial.aeval x f = 0) (g : Polynomial R) :
    adjoinRootLiftNC f x hx (AdjoinRoot.mk f g) = Polynomial.aeval x g :=
  rfl

theorem adjoinRootLiftNC_of {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (f : Polynomial R) (x : S) (hx : Polynomial.aeval x f = 0) (c : R) :
    adjoinRootLiftNC f x hx (AdjoinRoot.of f c) = algebraMap R S c :=
  Polynomial.aeval_C x c

theorem adjoinRootLiftNC_root {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (f : Polynomial R) (x : S) (hx : Polynomial.aeval x f = 0) :
    adjoinRootLiftNC f x hx (AdjoinRoot.root f) = x :=
  Polynomial.aeval_X x

omit [DecidableEq F] in
/-- Hensel lift: for a monic irreducible polynomial `P ∈ F[X]` over a finite field `F`
and `e ≥ 1`, there exists `α ∈ AdjoinRoot (P ^ e)` such that `P(α) = 0` and
`α - root (P ^ e)` lies in the ideal `(P)`. -/
theorem exists_hensel_root {P : Polynomial F} (hP_irr : Irreducible P) {e : ℕ} (he : 1 ≤ e) :
    ∃ α : AdjoinRoot (P ^ e),
      P.eval₂ (AdjoinRoot.of (P ^ e)) α = 0 ∧
      (AdjoinRoot.root (P ^ e) - α) ^ e = 0 := by
  let R := AdjoinRoot (P ^ e)
  let ι : F →+* R := AdjoinRoot.of (P ^ e)
  let π : Polynomial F →+* R := AdjoinRoot.mk (P ^ e)
  let x : R := AdjoinRoot.root (P ^ e)
  let pElem : R := π P
  let I : Ideal R := Ideal.span {pElem}
  have hpElem_pow : pElem ^ e = 0 := by
    change (AdjoinRoot.mk (P ^ e) P) ^ e = 0
    rw [← map_pow]
    exact AdjoinRoot.mk_self
  have hIpow_eq_bot : I ^ e = ⊥ := by
    rw [Ideal.span_singleton_pow, hpElem_pow, Ideal.span_singleton_eq_bot]
  -- `P` is separable because `F` is a finite (hence perfect) field
  have hsep : P.Separable := PerfectField.separable_of_irreducible hP_irr
  have hcop : IsCoprime P P.derivative := hsep
  obtain ⟨u, v, huv⟩ := hcop
  -- Build `α_k` with `P.eval₂ ι α_k ∈ I ^ k` and `α_k - x ∈ I` for every `k ≥ 1`
  have hstep : ∀ k : ℕ, 1 ≤ k → ∃ α : R, P.eval₂ ι α ∈ I ^ k ∧ α - x ∈ I := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        refine ⟨x, ?_, ?_⟩
        · rw [pow_one]
          have hxP : P.eval₂ ι x = pElem := AdjoinRoot.aeval_eq P
          rw [hxP]
          exact Ideal.subset_span rfl
        · rw [sub_self]
          exact Ideal.zero_mem I
      | succ k =>
        obtain ⟨α, hPα, hαx⟩ := ih (Nat.succ_pos k)
        let h : R := -(v.eval₂ ι α * P.eval₂ ι α)
        refine ⟨α + h, ?_, ?_⟩
        · obtain ⟨Q, hQ⟩ := poly_taylor_mod (P.map ι) α h
          have heval_map : ∀ (f : Polynomial F) (r : R), (f.map ι).eval r = f.eval₂ ι r :=
            fun f r => Polynomial.eval_map ι r
          have hderiv_map : (P.map ι).derivative = P.derivative.map ι :=
            Polynomial.derivative_map P ι
          rw [heval_map, heval_map, hderiv_map, heval_map] at hQ
          have huv_α : u.eval₂ ι α * P.eval₂ ι α + v.eval₂ ι α * P.derivative.eval₂ ι α = 1 := by
            have := congrArg (Polynomial.eval₂ ι α) huv
            simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one] using this
          have hcalc : P.eval₂ ι (α + h) =
              u.eval₂ ι α * (P.eval₂ ι α) ^ 2 + h ^ 2 * Q := by
            rw [hQ]
            have h1 : P.eval₂ ι α + P.derivative.eval₂ ι α * h =
                P.eval₂ ι α * (1 - v.eval₂ ι α * P.derivative.eval₂ ι α) := by
              simp only [h]; ring
            have h2 : 1 - v.eval₂ ι α * P.derivative.eval₂ ι α = u.eval₂ ι α * P.eval₂ ι α := by
              linear_combination -huv_α
            rw [h1, h2]
            ring
          rw [hcalc]
          have hsq : (P.eval₂ ι α) ^ 2 ∈ I ^ (k + 2) := by
            have h2k : (P.eval₂ ι α) ^ 2 ∈ I ^ (2 * (k + 1)) := by
              rw [sq, two_mul, pow_add]
              exact Ideal.mul_mem_mul hPα hPα
            exact Ideal.pow_le_pow_right (by omega) h2k
          have hh_mem : h ∈ I ^ (k + 1) :=
            Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hPα)
          have hhsq : h ^ 2 ∈ I ^ (k + 2) := by
            have h2k : h ^ 2 ∈ I ^ (2 * (k + 1)) := by
              rw [sq, two_mul, pow_add]
              exact Ideal.mul_mem_mul hh_mem hh_mem
            exact Ideal.pow_le_pow_right (by omega) h2k
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hsq) (Ideal.mul_mem_right _ _ hhsq)
        · have hh_memI : h ∈ I := by
            have hle : I ^ (k + 1) ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero k)
            exact hle (Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hPα))
          have hsub : α + h - x = (α - x) + h := by ring
          rw [hsub]
          exact Ideal.add_mem _ hαx hh_memI
  obtain ⟨α, hPα, hαx⟩ := hstep e he
  rw [hIpow_eq_bot, Ideal.mem_bot] at hPα
  have hxa : x - α ∈ I := by
    have : x - α = -(α - x) := by ring
    rw [this]
    exact Submodule.neg_mem _ hαx
  have hxapow : (x - α) ^ e ∈ I ^ e := Ideal.pow_mem_pow hxa e
  rw [hIpow_eq_bot, Ideal.mem_bot] at hxapow
  exact ⟨α, hPα, hxapow⟩

/-- Hensel `F`-algebra isomorphism `K[T]/(T^e) ≃ₐ[F] F[X]/(P^e)` for `K = AdjoinRoot P`,
where `P ∈ F[X]` is monic irreducible and `e ≥ 1`. -/
noncomputable def henselEquiv {P : Polynomial F} (hP_monic : P.Monic)
    (hP_irr : Irreducible P) {e : ℕ} (he : 1 ≤ e) :
    AdjoinRoot (X ^ e : Polynomial (AdjoinRoot P)) ≃ₐ[F] AdjoinRoot (P ^ e) := by
  classical
  haveI : Fact (Irreducible P) := ⟨hP_irr⟩
  let K := AdjoinRoot P
  let R := AdjoinRoot (P ^ e)
  let A := AdjoinRoot (X ^ e : Polynomial K)
  let α := Classical.choose (exists_hensel_root (F := F) hP_irr he)
  have hα := Classical.choose_spec (exists_hensel_root (F := F) hP_irr he)
  -- `j : K →+* R` sending `root P ↦ α`
  let j : K →+* R := AdjoinRoot.lift (AdjoinRoot.of (P ^ e)) α hα.1
  -- `φ : A →+* R` sending `of (X^e) c ↦ j c` and `root (X^e) ↦ root (P^e) - α`
  have hpow : (X ^ e : Polynomial K).eval₂ j (AdjoinRoot.root (P ^ e) - α) = 0 := by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_X]
    exact hα.2
  let φ : A →+* R := AdjoinRoot.lift j (AdjoinRoot.root (P ^ e) - α) hpow
  -- Promote `φ` to an `F`-algebra hom `A →ₐ[F] R`
  let φAlg : A →ₐ[F] R :=
    { toRingHom := φ
      commutes' := fun c => by
        change AdjoinRoot.lift j (AdjoinRoot.root (P ^ e) - α) hpow
          ((AdjoinRoot.of (X ^ e : Polynomial K)) (AdjoinRoot.of P c)) = AdjoinRoot.of (P ^ e) c
        rw [AdjoinRoot.lift_of hpow]
        exact AdjoinRoot.lift_of hα.1 }
  -- Surjectivity: `root (P^e) = φ (of (X^e) (root P) + root (X^e))`
  have hsurj : Function.Surjective φAlg := by
    intro r
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective r
    induction g using Polynomial.induction_on' with
    | add p q ihp ihq =>
      obtain ⟨ap, hap⟩ := ihp
      obtain ⟨aq, haq⟩ := ihq
      exact ⟨ap + aq, by rw [map_add, hap, haq, map_add]⟩
    | monomial n c =>
      let tA : A := AdjoinRoot.of (X ^ e : Polynomial K) (AdjoinRoot.root P) +
        AdjoinRoot.root (X ^ e : Polynomial K)
      have htA : φAlg tA = AdjoinRoot.root (P ^ e) := by
        change φ (AdjoinRoot.of (X ^ e : Polynomial K) (AdjoinRoot.root P) +
            AdjoinRoot.root (X ^ e : Polynomial K)) = AdjoinRoot.root (P ^ e)
        rw [map_add]
        have h1 : φ (AdjoinRoot.of (X ^ e : Polynomial K) (AdjoinRoot.root P)) = α := by
          change AdjoinRoot.lift j (AdjoinRoot.root (P ^ e) - α) hpow
            (AdjoinRoot.of (X ^ e : Polynomial K) (AdjoinRoot.root P)) = α
          rw [AdjoinRoot.lift_of hpow]
          exact AdjoinRoot.lift_root hα.1
        have h2 : φ (AdjoinRoot.root (X ^ e : Polynomial K)) = AdjoinRoot.root (P ^ e) - α :=
          AdjoinRoot.lift_root hpow
        rw [h1, h2]
        ring
      refine ⟨algebraMap F A c * tA ^ n, ?_⟩
      rw [map_mul, map_pow, AlgHom.commutes, htA]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rfl
  -- Equal finite cardinalities: both have `q ^ (P.natDegree * e)` elements
  have hfinK : Finite K := by
    have : Fintype K := Fintype.ofEquiv (Fin P.natDegree → F)
      (AdjoinRoot.powerBasisAux' hP_monic).equivFun.toEquiv.symm
    infer_instance
  have hcardK : Nat.card K = Fintype.card F ^ P.natDegree := card_adjoinRoot_monic hP_monic
  have hfinA : Finite A := by
    have : Fintype K := Fintype.ofFinite K
    have : Fintype A := Fintype.ofEquiv (Fin (X ^ e : Polynomial K).natDegree → K)
      (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow e)).equivFun.toEquiv.symm
    infer_instance
  have hfinR : Finite R := by
    have : Fintype R := Fintype.ofEquiv (Fin (P ^ e).natDegree → F)
      (AdjoinRoot.powerBasisAux' (hP_monic.pow e)).equivFun.toEquiv.symm
    infer_instance
  have hcardA : Nat.card A = Fintype.card F ^ (P.natDegree * e) := by
    have : Fintype K := Fintype.ofFinite K
    have hdeg : (X ^ e : Polynomial K).natDegree = e := Polynomial.natDegree_X_pow e
    let bA := AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow (R := K) e)
    rw [Nat.card_congr bA.equivFun.toEquiv, Nat.card_fun, hdeg, hcardK,
      Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]
  have hcardR : Nat.card R = Fintype.card F ^ (P.natDegree * e) := by
    rw [card_adjoinRoot_monic (hP_monic.pow e), hP_monic.natDegree_pow, mul_comm]
  have hbij : Function.Bijective φAlg := by
    have : Fintype A := Fintype.ofFinite A
    have : Fintype R := Fintype.ofFinite R
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hsurj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardA, hcardR]
  exact AlgEquiv.ofBijective φAlg hbij

end HenselLift

section PrimaryTorsorTransfer

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Primary commuting pairs `(A, B)` of `(d * e) × (d * e)` matrices over `F` with
`P(A)^e = 0` (`d = P.natDegree`). -/
abbrev PrimCommSet (F : Type*) [Field F] (P : Polynomial F) (e : ℕ) :=
  {AB : Matrix (Fin (P.natDegree * e)) (Fin (P.natDegree * e)) F ×
      Matrix (Fin (P.natDegree * e)) (Fin (P.natDegree * e)) F //
    AB.1 * AB.2 = AB.2 * AB.1 ∧ (Polynomial.aeval AB.1 P) ^ e = 0}

/-- Count of primary commuting pairs `(A, B)` with `P(A)^e = 0`. -/
noncomputable def primCommCount (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (P : Polynomial F) (e : ℕ) : ℕ := by
  classical
  exact Fintype.card (PrimCommSet F P e)

/-- **Primary-to-nilpotent transfer**: for any monic irreducible `P ∈ F[X]` of degree `d`
and residue field `K = AdjoinRoot P`,
`primCommCount F P e * |GL_e(K)| = |GL_{d*e}(F)| * nilpCommTotal K e`. -/
theorem primCommCount_mul_card_GL {P : Polynomial F} (hP_monic : P.Monic)
    (hP_irr : Irreducible P) (e : ℕ) :
    letI : Fact (Irreducible P) := ⟨hP_irr⟩
    letI : Fintype (AdjoinRoot P) := Fintype.ofEquiv (Fin P.natDegree → F)
      (AdjoinRoot.powerBasisAux' hP_monic).equivFun.toEquiv.symm
    letI : DecidableEq (AdjoinRoot P) := Classical.decEq _
    primCommCount F P e * Fintype.card (GL (Fin e) (AdjoinRoot P)) =
      Fintype.card (GL (Fin (P.natDegree * e)) F) * nilpCommTotal (AdjoinRoot P) e := by
  classical
  let _instFact : Fact (Irreducible P) := ⟨hP_irr⟩
  let K := AdjoinRoot P
  let _instFinK : Fintype K := Fintype.ofEquiv (Fin P.natDegree → F)
    (AdjoinRoot.powerBasisAux' hP_monic).equivFun.toEquiv.symm
  let _instDecK : DecidableEq K := Classical.decEq _
  rcases Nat.eq_zero_or_pos e with rfl | he
  · -- `e = 0`: every set is a singleton (`1 * 1 = 1 * 1`)
    have h1 : primCommCount F P 0 = 1 := by
      unfold primCommCount
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨(0, 0), rfl, by ext i; exact absurd i.2 (by omega)⟩, fun x => ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> (ext i j; exact absurd i.2 (by omega))
    have h2 : Fintype.card (GL (Fin 0) K) = 1 := by rw [fintype_card_GL_field 0]; simp
    have h3 : Fintype.card (GL (Fin (P.natDegree * 0)) F) = 1 := by
      rw [mul_zero, fintype_card_GL_field 0]; simp
    have h4 : nilpCommTotal K 0 = 1 := by
      unfold nilpCommTotal
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨(0, 0), ⟨1, pow_one 0⟩, rfl⟩, fun x => Subtype.ext (Prod.ext
        (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
    change primCommCount F P 0 * Fintype.card (GL (Fin 0) K) =
      Fintype.card (GL (Fin (P.natDegree * 0)) F) * nilpCommTotal K 0
    rw [h1, h2, h3, h4]
  · -- `e ≥ 1`: use `henselEquiv` to build the `GL_e(K)`-torsor
    set d := P.natDegree
    let φ : AdjoinRoot (X ^ e : Polynomial K) ≃ₐ[F] AdjoinRoot (P ^ e) :=
      henselEquiv hP_monic hP_irr he
    -- Pick a representative polynomial `xPoly ∈ K[T]` for `φ⁻¹ (root (P^e))`
    obtain ⟨xPoly, hxPoly⟩ := AdjoinRoot.mk_surjective (φ.symm (AdjoinRoot.root (P ^ e)))
    -- Pick a representative polynomial `tPoly ∈ F[X]` for `φ (root (X^e))`
    obtain ⟨tPoly, htPoly⟩ := AdjoinRoot.mk_surjective (φ (AdjoinRoot.root (X ^ e : Polynomial K)))
    -- Pick for each `c : K` a polynomial `qPoly c ∈ F[X]` representing `φ (of (X^e) c)`
    have hq_ex : ∀ c : K, ∃ q : Polynomial F, AdjoinRoot.mk (P ^ e) q =
        φ (AdjoinRoot.of (X ^ e : Polynomial K) c) :=
      fun c => AdjoinRoot.mk_surjective _
    choose qPoly hqPoly using hq_ex
    -- Fix one `F`-linear equiv `bKe : (Fin e → K) ≃ₗ[F] (Fin (d * e) → F)`
    let bK : K ≃ₗ[F] (Fin d → F) := (AdjoinRoot.powerBasisAux' hP_monic).equivFun
    let eProd : (Fin e × Fin d) ≃ Fin (d * e) :=
      finProdFinEquiv.trans (finCongr (mul_comm e d))
    let bKe : (Fin e → K) ≃ₗ[F] (Fin (d * e) → F) :=
      { toFun := fun v idx => bK (v (eProd.symm idx).1) (eProd.symm idx).2
        invFun := fun w i => bK.symm (fun j => w (eProd (i, j)))
        map_add' := fun v₁ v₂ => by ext idx; simp [map_add]
        map_smul' := fun c v => by ext idx; simp [map_smul]
        left_inv := fun v => by
          ext i
          dsimp only
          have hfun : (fun j => bK (v (eProd.symm (eProd (i, j))).1)
              (eProd.symm (eProd (i, j))).2) = bK (v i) := by
            ext j; simp [eProd.symm_apply_apply]
          rw [hfun, bK.symm_apply_apply]
        right_inv := fun w => by
          ext idx
          simp [bK.apply_symm_apply, eProd.apply_symm_apply] }
    -- Ring embedding `embed : Matrix (Fin e) (Fin e) K →+* Matrix (Fin (d * e)) (Fin (d * e)) F`
    let toEndF : Matrix (Fin e) (Fin e) K →+* Module.End F (Fin (d * e) → F) :=
      { toFun := fun M => bKe.toLinearMap.comp
          (((Matrix.toLin' M).restrictScalars F).comp bKe.symm.toLinearMap)
        map_one' := by
          apply LinearMap.ext; intro v
          simp [Matrix.toLin'_one]
        map_mul' := fun M N => by
          apply LinearMap.ext; intro v
          simp [Matrix.toLin'_mul, Module.End.mul_apply]
        map_zero' := by
          apply LinearMap.ext; intro v; simp
        map_add' := fun M N => by
          apply LinearMap.ext; intro v; simp }
    let embed : Matrix (Fin e) (Fin e) K →+* Matrix (Fin (d * e)) (Fin (d * e)) F :=
      { toFun := fun M => Matrix.toLin'.symm (toEndF M)
        map_one' := by
          apply Matrix.toLin'.injective
          rw [Matrix.toLin'_one, LinearEquiv.apply_symm_apply, map_one]; rfl
        map_mul' := fun M N => by
          apply Matrix.toLin'.injective
          rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply, map_mul]; rfl
        map_zero' := by
          apply Matrix.toLin'.injective
          rw [map_zero, LinearEquiv.apply_symm_apply, map_zero]
        map_add' := fun M N => by
          apply Matrix.toLin'.injective
          rw [LinearEquiv.apply_symm_apply, map_add, map_add, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply] }
    have hembed_inj : Function.Injective embed := by
      intro M₁ M₂ h
      have h1 : toEndF M₁ = toEndF M₂ := Matrix.toLin'.symm.injective h
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      have hv := LinearMap.congr_fun h1 (bKe v)
      simp only [toEndF, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.coe_restrictScalars] at hv
      exact bKe.injective hv
    -- Evaluation bridge: for any `N : M_e(K)` with `N^e = 0`, we get a ring hom
    -- `evF : AdjoinRoot (P^e) →+* M_{de}(F)` sending `a ↦ embed (adjoinRootLiftNC (X^e) N _ (φ⁻¹ a))`
    let evK (N : Matrix (Fin e) (Fin e) K) (hN : N ^ e = 0) :
        AdjoinRoot (X ^ e : Polynomial K) →+* Matrix (Fin e) (Fin e) K :=
      adjoinRootLiftNC (X ^ e : Polynomial K) N (by
        rw [map_pow, Polynomial.aeval_X, hN])
    let evF (N : Matrix (Fin e) (Fin e) K) (hN : N ^ e = 0) :
        AdjoinRoot (P ^ e) →+* Matrix (Fin (d * e)) (Fin (d * e)) F :=
      (embed.comp (evK N hN)).comp φ.symm.toRingHom
    have hevF_of : ∀ (N : Matrix (Fin e) (Fin e) K) (hN : N ^ e = 0) (c : F),
        evF N hN (AdjoinRoot.of (P ^ e) c) = algebraMap F _ c := by
      intro N hN c
      change embed (evK N hN (φ.symm (algebraMap F (AdjoinRoot (P ^ e)) c))) = algebraMap F _ c
      rw [AlgEquiv.commutes]
      change embed (evK N hN (AdjoinRoot.of (X ^ e : Polynomial K) (AdjoinRoot.of P c))) = _
      rw [adjoinRootLiftNC_of]
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      simp only [embed, toEndF, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.coe_restrictScalars, Algebra.algebraMap_eq_smul_one, map_smul,
        Matrix.toLin'_one, LinearMap.smul_apply, LinearMap.id_apply]
      have hsc : AdjoinRoot.of P c • bKe.symm v = c • bKe.symm v := by
        ext i
        exact (Algebra.smul_def c (bKe.symm v i)).symm
      rw [hsc, map_smul, bKe.apply_symm_apply]
    have hevF_mk : ∀ (N : Matrix (Fin e) (Fin e) K) (hN : N ^ e = 0) (g : Polynomial F),
        evF N hN (AdjoinRoot.mk (P ^ e) g) =
          Polynomial.aeval (evF N hN (AdjoinRoot.root (P ^ e))) g := by
      intro N hN g
      induction g using Polynomial.induction_on' with
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
          map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hevF_of N hN c]
    -- Model `A_model N = embed (aeval N xPoly)`
    let Amodel (N : Matrix (Fin e) (Fin e) K) : Matrix (Fin (d * e)) (Fin (d * e)) F :=
      embed (Polynomial.aeval N xPoly)
    have hAmodel_eq : ∀ (N : Matrix (Fin e) (Fin e) K) (hN : N ^ e = 0),
        Amodel N = evF N hN (AdjoinRoot.root (P ^ e)) := by
      intro N hN
      change embed (Polynomial.aeval N xPoly) = embed (evK N hN (φ.symm (AdjoinRoot.root (P ^ e))))
      rw [← hxPoly]
      rfl
    have hAmodel_Ppow : ∀ (N : Matrix (Fin e) (Fin e) K) (hN : N ^ e = 0),
        (Polynomial.aeval (Amodel N) P) ^ e = 0 := by
      intro N hN
      rw [hAmodel_eq N hN, ← map_pow, ← hevF_mk N hN (P ^ e), AdjoinRoot.mk_self, map_zero]
    have hAmodel_qPoly : ∀ (N : Matrix (Fin e) (Fin e) K) (hN : N ^ e = 0) (c : K),
        Polynomial.aeval (Amodel N) (qPoly c) = embed (algebraMap K (Matrix (Fin e) (Fin e) K) c) := by
      intro N hN c
      rw [hAmodel_eq N hN, ← hevF_mk N hN (qPoly c), hqPoly c]
      change embed (evK N hN (φ.symm (φ (AdjoinRoot.of (X ^ e : Polynomial K) c)))) = _
      rw [AlgEquiv.symm_apply_apply, adjoinRootLiftNC_of]
    have hAmodel_tPoly : ∀ (N : Matrix (Fin e) (Fin e) K) (hN : N ^ e = 0),
        Polynomial.aeval (Amodel N) tPoly = embed N := by
      intro N hN
      rw [hAmodel_eq N hN, ← hevF_mk N hN tPoly, htPoly]
      change embed (evK N hN (φ.symm (φ (AdjoinRoot.root (X ^ e : Polynomial K))))) = _
      rw [AlgEquiv.symm_apply_apply, adjoinRootLiftNC_root]
    -- The torsor map Ψ has domain `GL (Fin (d * e)) F × NilpSet` and codomain `PrimCommSet F P e`.
    let NilpSet := {NB : Matrix (Fin e) (Fin e) K × Matrix (Fin e) (Fin e) K //
      IsNilpotent NB.1 ∧ NB.1 * NB.2 = NB.2 * NB.1}
    let Ψ : GL (Fin (d * e)) F × NilpSet → PrimCommSet F P e := fun ⟨g, ⟨⟨N, B'⟩, hnil, hcomm⟩⟩ =>
      have hNe : N ^ e = 0 := (isNilpotent_matrix_iff_pow_eq_zero N).mp hnil
      ⟨(g.val * Amodel N * g⁻¹.val, g.val * embed B' * g⁻¹.val), by
        refine ⟨?_, ?_⟩
        · have hcommM : Amodel N * embed B' = embed B' * Amodel N := by
            rw [← map_mul, ← map_mul]
            congr 1
            exact aeval_intw hcomm xPoly
          have h1 := gl_conj_mul_conj g (Amodel N) (embed B')
          have h2 := gl_conj_mul_conj g (embed B') (Amodel N)
          rw [h1, h2, hcommM]
        · rw [← map_pow, gl_conj_aeval g (Amodel N) (P ^ e), map_pow, hAmodel_Ppow N hNe,
            mul_zero, zero_mul]⟩
    -- Surjectivity of `Ψ`
    have hΨ_surj : Function.Surjective Ψ := by
      rintro ⟨⟨A, B⟩, hAB, hPAe⟩
      -- Construct ring hom `evA : AdjoinRoot (P^e) →+* Matrix (Fin (d*e)) (Fin (d*e)) F`
      let evA : AdjoinRoot (P ^ e) →+* Matrix (Fin (d * e)) (Fin (d * e)) F :=
        adjoinRootLiftNC (P ^ e) A (by rw [map_pow]; exact hPAe)
      have hevA_mk : ∀ q : Polynomial F, evA (AdjoinRoot.mk (P ^ e) q) = Polynomial.aeval A q :=
        fun _ => rfl
      -- Pull back along `φ` to give `V = Fin (d * e) → F` a `K`-vector space structure!
      let scK : K →+* Matrix (Fin (d * e)) (Fin (d * e)) F :=
        evA.comp (φ.toRingHom.comp (AdjoinRoot.of (X ^ e : Polynomial K)))
      let toLinRingHom : Matrix (Fin (d * e)) (Fin (d * e)) F →+* Module.End F (Fin (d * e) → F) :=
        { toFun := Matrix.toLin'
          map_one' := Matrix.toLin'_one
          map_mul' := Matrix.toLin'_mul
          map_zero' := map_zero _
          map_add' := map_add _ }
      let modK : Module K (Fin (d * e) → F) :=
        Module.compHom (Fin (d * e) → F) (toLinRingHom.comp scK)
      have : IsScalarTower F K (Fin (d * e) → F) := by
        constructor
        intro c k v
        rw [Algebra.smul_def]
        change Matrix.toLin' (scK (AdjoinRoot.of P c * k)) v =
          c • Matrix.toLin' (scK k) v
        rw [map_mul, Matrix.toLin'_mul, LinearMap.comp_apply]
        have hscF : scK (AdjoinRoot.of P c) = algebraMap F _ c := by
          change evA (φ (AdjoinRoot.of (X ^ e : Polynomial K) (AdjoinRoot.of P c))) = _
          have h1 : φ (AdjoinRoot.of (X ^ e : Polynomial K) (AdjoinRoot.of P c)) =
              AdjoinRoot.of (P ^ e) c := φ.commutes c
          rw [h1, adjoinRootLiftNC_of]
        rw [hscF]
        simp [Algebra.algebraMap_eq_smul_one, Matrix.toLin'_one]
      have hdimK : Module.finrank K (Fin (d * e) → F) = e := by
        have hmul := Module.finrank_mul_finrank F K (Fin (d * e) → F)
        have hKd : Module.finrank F K = d := by
          have := Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' hP_monic)
          simpa using this
        have hVde : Module.finrank F (Fin (d * e) → F) = d * e := by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        rw [hKd, hVde] at hmul
        have hdpos : 0 < d := hP_irr.natDegree_pos
        exact mul_left_cancel₀ hdpos.ne' hmul
      -- Pick a `K`-linear equiv `eV : (Fin e → K) ≃ₗ[K] (Fin (d * e) → F)`
      let eV : (Fin e → K) ≃ₗ[K] (Fin (d * e) → F) :=
        (Module.finBasisOfFinrankEq K (Fin (d * e) → F) hdimK).equivFun.symm
      -- `gF : (Fin (d*e) → F) ≃ₗ[F] (Fin (d*e) → F)` via `eV ∘ bKe⁻¹`
      let gLin : (Fin (d * e) → F) ≃ₗ[F] (Fin (d * e) → F) :=
        bKe.symm.trans (eV.restrictScalars F)
      let gM : Matrix (Fin (d * e)) (Fin (d * e)) F := Matrix.toLin'.symm gLin.toLinearMap
      let gM_inv : Matrix (Fin (d * e)) (Fin (d * e)) F := Matrix.toLin'.symm gLin.symm.toLinearMap
      have hg_mul : gM * gM_inv = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        apply LinearMap.ext; intro v; simp [gM, gM_inv]
      have hg_inv_mul : gM_inv * gM = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        apply LinearMap.ext; intro v; simp [gM, gM_inv]
      let g : GL (Fin (d * e)) F := ⟨gM, gM_inv, hg_mul, hg_inv_mul⟩
      have hg_val : g.val = gM := rfl
      have hg_inv_val : g⁻¹.val = gM_inv := rfl
      -- Any matrix `M` commuting with `A` is `K`-linear!
      have hKlin : ∀ M : Matrix (Fin (d * e)) (Fin (d * e)) F, M * A = A * M →
          ∀ (c : K) (v : Fin (d * e) → F),
            Matrix.toLin' M (c • v) = c • Matrix.toLin' M v := by
        intro M hMA c v
        have hsc_poly : scK c = Polynomial.aeval A (qPoly c) := by
          change evA (φ (AdjoinRoot.of (X ^ e : Polynomial K) c)) = _
          rw [← hqPoly c, hevA_mk]
        have hMc : M * scK c = scK c * M := by
          rw [hsc_poly]
          exact (aeval_intw hMA.symm (qPoly c)).symm
        change Matrix.toLin' M (Matrix.toLin' (scK c) v) = Matrix.toLin' (scK c) (Matrix.toLin' M v)
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hMc, Matrix.toLin'_mul, LinearMap.comp_apply]
      -- Construct `N` and `B'` in `M_e(K)` by pulling `tMat = evA (φ (root (X^e)))` and `B` back along `eV`
      let tMat : Matrix (Fin (d * e)) (Fin (d * e)) F :=
        evA (φ (AdjoinRoot.root (X ^ e : Polynomial K)))
      have htMat_poly : tMat = Polynomial.aeval A tPoly := by
        change evA (φ (AdjoinRoot.root (X ^ e : Polynomial K))) = _
        rw [← htPoly, hevA_mk]
      have htMat_comm : tMat * A = A * tMat := by
        rw [htMat_poly]
        exact aeval_intw rfl tPoly
      let tEndK : Module.End K (Fin (d * e) → F) :=
        { toFun := Matrix.toLin' tMat
          map_add' := map_add _
          map_smul' := fun c v => hKlin tMat htMat_comm c v }
      let bEndK : Module.End K (Fin (d * e) → F) :=
        { toFun := Matrix.toLin' B
          map_add' := map_add _
          map_smul' := fun c v => hKlin B hAB.symm c v }
      let N : Matrix (Fin e) (Fin e) K := Matrix.toLin'.symm (eV.symm.conj tEndK)
      let B' : Matrix (Fin e) (Fin e) K := Matrix.toLin'.symm (eV.symm.conj bEndK)
      -- Check `embed N = g⁻¹ * tMat * g` and `embed B' = g⁻¹ * B * g`
      have hembed_conj : ∀ (M : Matrix (Fin (d * e)) (Fin (d * e)) F)
          (hM : M * A = A * M),
          let MEndK : Module.End K (Fin (d * e) → F) :=
            ⟨⟨Matrix.toLin' M, map_add _⟩, fun c v => hKlin M hM c v⟩
          g.val * embed (Matrix.toLin'.symm (eV.symm.conj MEndK)) * g⁻¹.val = M := by
        intro M hM MEndK
        apply Matrix.toLin'.injective
        apply LinearMap.ext; intro v
        rw [hg_val, hg_inv_val]
        simp only [Matrix.toLin'_mul, LinearMap.comp_apply, gM, gM_inv, embed, toEndF,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe, LinearMap.coe_restrictScalars,
          LinearEquiv.conj_apply, LinearEquiv.symm_symm, gLin, LinearEquiv.trans_apply,
          LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
        change eV (eV.symm (MEndK (eV (eV.symm v)))) = Matrix.toLin' M v
        simp [MEndK]
      have hN_conj : g.val * embed N * g⁻¹.val = tMat := hembed_conj tMat htMat_comm
      have hB_conj : g.val * embed B' * g⁻¹.val = B := hembed_conj B hAB.symm
      have hNe : N ^ e = 0 := by
        apply hembed_inj
        rw [map_pow, map_zero]
        have htpow : tMat ^ e = 0 := by
          change (evA (φ (AdjoinRoot.root (X ^ e : Polynomial K)))) ^ e = 0
          rw [← map_pow, ← map_pow]
          have hr : (AdjoinRoot.root (X ^ e : Polynomial K)) ^ e = 0 := by
            rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
          rw [hr, map_zero, map_zero]
        apply gl_conj_injective g
        rw [← gl_conj_pow g (embed N) e, hN_conj, htpow, mul_zero, zero_mul]
      have hNB_comm : N * B' = B' * N := by
        apply hembed_inj
        rw [map_mul, map_mul]
        apply gl_conj_injective g
        rw [← gl_conj_mul_conj, ← gl_conj_mul_conj, hN_conj, hB_conj, htMat_poly]
        exact aeval_intw hAB tPoly
      -- Finally verify `g * Amodel N * g⁻¹ = A`!
      have hA_conj : g.val * Amodel N * g⁻¹.val = A := by
        have hsc_conj : ∀ c : K, g.val * embed (algebraMap K _ c) * g⁻¹.val = scK c := by
          intro c
          apply Matrix.toLin'.injective
          apply LinearMap.ext; intro v
          rw [hg_val, hg_inv_val]
          simp only [Matrix.toLin'_mul, LinearMap.comp_apply, gM, gM_inv, embed, toEndF,
            RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe, LinearMap.coe_restrictScalars,
            gLin, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
            LinearEquiv.symm_apply_apply]
          change eV (Matrix.toLin' (algebraMap K (Matrix (Fin e) (Fin e) K) c) (eV.symm v)) =
            Matrix.toLin' (scK c) v
          have hmap : Matrix.toLin' (algebraMap K (Matrix (Fin e) (Fin e) K) c)
              (eV.symm v) = c • eV.symm v := by
            simp [Algebra.algebraMap_eq_smul_one, Matrix.toLin'_one]
          rw [hmap, map_smul, eV.apply_symm_apply]
          rfl
        have hpoly_eq : ∀ q : Polynomial K,
            g.val * embed (Polynomial.aeval N q) * g⁻¹.val =
              evA (φ (AdjoinRoot.mk (X ^ e : Polynomial K) q)) := by
          intro q
          induction q using Polynomial.induction_on' with
          | add p₁ p₂ ih₁ ih₂ =>
            rw [map_add, map_add, mul_add, add_mul, map_add, map_add, map_add, ih₁, ih₂]
          | monomial m c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
              Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow, AdjoinRoot.mk_C,
              AdjoinRoot.mk_X, map_mul, map_pow, map_mul, map_pow, ← gl_conj_mul_conj, hsc_conj c,
              ← gl_conj_pow g (embed N) m, hN_conj]
            rfl
        rw [hpoly_eq xPoly, hxPoly, AlgEquiv.apply_symm_apply, adjoinRootLiftNC_root]
      refine ⟨(g, ⟨(N, B'), ⟨e, hNe⟩, hNB_comm⟩), ?_⟩
      apply Subtype.ext
      exact Prod.ext hA_conj hB_conj
    -- Group embedding `embedGL : GL (Fin e) K →* GL (Fin (d * e)) F`
    let embedGL : GL (Fin e) K →* GL (Fin (d * e)) F := Units.map embed.toMonoidHom
    -- For `N₁ ^ e = N₂ ^ e = 0`, any `H : GL (Fin (d * e)) F` with
    -- `Amodel N₁ * H = H * Amodel N₂` lies in the image of `embedGL`.
    have hintw_in_K : ∀ (N₁ N₂ : Matrix (Fin e) (Fin e) K) (hN₁ : N₁ ^ e = 0) (hN₂ : N₂ ^ e = 0)
        (H : GL (Fin (d * e)) F),
        Amodel N₁ * H.val = H.val * Amodel N₂ →
        ∃ h : GL (Fin e) K, embedGL h = H := by
      intro N₁ N₂ hN₁ hN₂ H hHA
      -- For every `c : K`, `embed (c • 1) * H = H * embed (c • 1)`, so `bKe⁻¹ ∘ H ∘ bKe` is `K`-linear!
      have hH_Klin : ∀ (c : K) (v : Fin e → K),
          bKe.symm (Matrix.toLin' H.val (bKe (c • v))) =
            c • bKe.symm (Matrix.toLin' H.val (bKe v)) := by
        intro c v
        have hc := aeval_intw hHA (qPoly c)
        rw [hAmodel_qPoly N₁ hN₁ c, hAmodel_qPoly N₂ hN₂ c] at hc
        have hv := LinearMap.congr_fun (congrArg Matrix.toLin' hc) (bKe v)
        simp only [Matrix.toLin'_mul, LinearMap.comp_apply, embed, toEndF,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply, LinearMap.coe_restrictScalars] at hv
        have hsc : ∀ w : Fin e → K,
            Matrix.toLin' (algebraMap K (Matrix (Fin e) (Fin e) K) c) w = c • w := by
          intro w; simp [Algebra.algebraMap_eq_smul_one, Matrix.toLin'_one]
        rw [hsc, hsc] at hv
        exact bKe.injective (by simpa using hv.symm)
      -- Same for `H⁻¹` since `Amodel N₂ * H⁻¹ = H⁻¹ * Amodel N₁`
      have hHA_inv : Amodel N₂ * H⁻¹.val = H⁻¹.val * Amodel N₁ := by
        calc Amodel N₂ * H⁻¹.val = H⁻¹.val * (H.val * Amodel N₂) * H⁻¹.val := by simp
          _ = H⁻¹.val * (Amodel N₁ * H.val) * H⁻¹.val := by rw [hHA]
          _ = H⁻¹.val * Amodel N₁ := by simp [Matrix.mul_assoc]
      have hHinv_Klin : ∀ (c : K) (v : Fin e → K),
          bKe.symm (Matrix.toLin' H⁻¹.val (bKe (c • v))) =
            c • bKe.symm (Matrix.toLin' H⁻¹.val (bKe v)) := by
        intro c v
        have hc := aeval_intw hHA_inv (qPoly c)
        rw [hAmodel_qPoly N₂ hN₂ c, hAmodel_qPoly N₁ hN₁ c] at hc
        have hv := LinearMap.congr_fun (congrArg Matrix.toLin' hc) (bKe v)
        simp only [Matrix.toLin'_mul, LinearMap.comp_apply, embed, toEndF,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          LinearEquiv.apply_symm_apply, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply, LinearMap.coe_restrictScalars] at hv
        have hsc : ∀ w : Fin e → K,
            Matrix.toLin' (algebraMap K (Matrix (Fin e) (Fin e) K) c) w = c • w := by
          intro w; simp [Algebra.algebraMap_eq_smul_one, Matrix.toLin'_one]
        rw [hsc, hsc] at hv
        exact bKe.injective (by simpa using hv.symm)
      let fK : Module.End K (Fin e → K) :=
        ⟨⟨fun v => bKe.symm (Matrix.toLin' H.val (bKe v)),
          fun v w => by simp [map_add]⟩, hH_Klin⟩
      let fKinv : Module.End K (Fin e → K) :=
        ⟨⟨fun v => bKe.symm (Matrix.toLin' H⁻¹.val (bKe v)),
          fun v w => by simp [map_add]⟩, hHinv_Klin⟩
      let hM : Matrix (Fin e) (Fin e) K := Matrix.toLin'.symm fK
      let hMinv : Matrix (Fin e) (Fin e) K := Matrix.toLin'.symm fKinv
      have hmul1 : hM * hMinv = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, LinearMap.id_apply, hM, hMinv,
          LinearEquiv.apply_symm_apply]
        change bKe.symm (Matrix.toLin' H.val (bKe (bKe.symm (Matrix.toLin' H⁻¹.val (bKe v))))) = v
        rw [bKe.apply_symm_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, Units.mul_inv,
          Matrix.toLin'_one, LinearMap.id_apply, bKe.symm_apply_apply]
      have hmul2 : hMinv * hM = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, LinearMap.id_apply, hM, hMinv,
          LinearEquiv.apply_symm_apply]
        change bKe.symm (Matrix.toLin' H⁻¹.val (bKe (bKe.symm (Matrix.toLin' H.val (bKe v))))) = v
        rw [bKe.apply_symm_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, Units.inv_mul,
          Matrix.toLin'_one, LinearMap.id_apply, bKe.symm_apply_apply]
      refine ⟨⟨hM, hMinv, hmul1, hmul2⟩, ?_⟩
      apply Units.ext
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro v
      simp [embedGL, embed, toEndF, hM, fK]
    -- Every fiber of `Ψ` has cardinality `Fintype.card (GL (Fin e) K)`!
    have hΨ_fiber : ∀ w : PrimCommSet F P e,
        Fintype.card {x : GL (Fin (d * e)) F × NilpSet // Ψ x = w} =
          Fintype.card (GL (Fin e) K) := by
      intro w
      obtain ⟨⟨g₀, ⟨⟨N₀, B'₀⟩, hnil₀, hcomm₀⟩⟩, rfl⟩ := hΨ_surj w
      have hN₀e : N₀ ^ e = 0 := (isNilpotent_matrix_iff_pow_eq_zero N₀).mp hnil₀
      let act : GL (Fin e) K →
          {x : GL (Fin (d * e)) F × NilpSet //
            Ψ x = Ψ (g₀, ⟨(N₀, B'₀), hnil₀, hcomm₀⟩)} := fun h =>
        let N₁ := h⁻¹.val * N₀ * h.val
        let B'₁ := h⁻¹.val * B'₀ * h.val
        have hnil₁ : IsNilpotent N₁ := by
          rw [isNilpotent_matrix_iff_pow_eq_zero]
          have hpow : N₁ ^ e = h⁻¹.val * N₀ ^ e * h.val := by
            simpa [N₁] using gl_conj_pow h⁻¹ N₀ e
          rw [hpow, hN₀e, mul_zero, zero_mul]
        have hcomm₁ : N₁ * B'₁ = B'₁ * N₁ := by
          have h1 : N₁ * B'₁ = h⁻¹.val * (N₀ * B'₀) * h.val := by
            simpa [N₁, B'₁] using gl_conj_mul_conj h⁻¹ N₀ B'₀
          have h2 : B'₁ * N₁ = h⁻¹.val * (B'₀ * N₀) * h.val := by
            simpa [N₁, B'₁] using gl_conj_mul_conj h⁻¹ B'₀ N₀
          rw [h1, h2, hcomm₀]
        ⟨(g₀ * embedGL h, ⟨(N₁, B'₁), hnil₁, hcomm₁⟩), by
          apply Subtype.ext
          apply Prod.ext
          · -- `Amodel N₀ * embed h = embed h * Amodel N₁`
            have hA_intw : Amodel N₀ * (embedGL h).val = (embedGL h).val * Amodel N₁ := by
              change embed (Polynomial.aeval N₀ xPoly) * embed h.val =
                embed h.val * embed (Polynomial.aeval N₁ xPoly)
              rw [← map_mul, ← map_mul]
              congr 1
              have hN_intw : N₀ * h.val = h.val * N₁ := by simp [N₁, Matrix.mul_assoc]
              exact aeval_intw hN_intw xPoly
            exact gl_conj_eq_of_intw g₀ (embedGL h) hA_intw
          · have hB_intw : embed B'₀ * (embedGL h).val = (embedGL h).val * embed B'₁ := by
              change embed B'₀ * embed h.val = embed h.val * embed B'₁
              rw [← map_mul, ← map_mul]
              congr 1
              simp [B'₁, Matrix.mul_assoc]
            exact gl_conj_eq_of_intw g₀ (embedGL h) hB_intw⟩
      symm
      refine Fintype.card_of_bijective (f := act) ⟨?_, ?_⟩
      · intro h₁ h₂ hh
        have heq1 : g₀ * embedGL h₁ = g₀ * embedGL h₂ := congrArg (fun x => x.1.1) hh
        have heq2 := congrArg Units.val (mul_left_cancel heq1)
        exact Units.ext (hembed_inj heq2)
      · rintro ⟨⟨g, ⟨⟨N, B'⟩, hnil, hcomm⟩⟩, hy⟩
        have hNe : N ^ e = 0 := (isNilpotent_matrix_iff_pow_eq_zero N).mp hnil
        simp only [Ψ, Subtype.mk.injEq, Prod.mk.injEq] at hy
        obtain ⟨hyA, hyB⟩ := hy
        have kA := gl_intw_of_conj_eq g g₀ hyA
        have kB := gl_intw_of_conj_eq g g₀ hyB
        obtain ⟨h, hh⟩ := hintw_in_K N₀ N hN₀e hNe (g₀⁻¹ * g) kA
        refine ⟨h, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · change g₀ * embedGL h = g
          rw [hh, mul_inv_cancel_left]
        · apply Subtype.ext
          apply Prod.ext
          · -- Show `h⁻¹ * N₀ * h = N` using `tPoly`!
            have ht_intw : embed N₀ * (embedGL h).val = (embedGL h).val * embed N := by
              rw [hh, ← hAmodel_tPoly N₀ hN₀e, ← hAmodel_tPoly N hNe]
              exact aeval_intw kA tPoly
            have hN_eq : N₀ * h.val = h.val * N := hembed_inj (by simpa [embedGL] using ht_intw)
            calc h⁻¹.val * N₀ * h.val = h⁻¹.val * (N₀ * h.val) := by rw [Matrix.mul_assoc]
              _ = h⁻¹.val * (h.val * N) := by rw [hN_eq]
              _ = N := by simp
          · have hB_eq : B'₀ * h.val = h.val * B' := by
              apply hembed_inj
              rw [map_mul, map_mul]
              have hval : embed h.val = (g₀⁻¹ * g).val := by rw [← hh]; rfl
              rw [hval]
              exact kB
            calc h⁻¹.val * B'₀ * h.val = h⁻¹.val * (B'₀ * h.val) := by rw [Matrix.mul_assoc]
              _ = h⁻¹.val * (h.val * B') := by rw [hB_eq]
              _ = B' := by simp
    -- Fiberwise sum finishes the count!
    have hcount : Fintype.card (GL (Fin (d * e)) F × NilpSet) =
        Fintype.card (PrimCommSet F P e) * Fintype.card (GL (Fin e) K) := by
      rw [Fintype.card_eq_sum_ones, ← Fintype.sum_fiberwise Ψ (fun _ => 1)]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl fun w _ => hΨ_fiber w, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    rw [Fintype.card_prod] at hcount
    exact hcount.symm

end PrimaryTorsorTransfer

end WeylTransferFiniteFields.Proofs.FeitFine
