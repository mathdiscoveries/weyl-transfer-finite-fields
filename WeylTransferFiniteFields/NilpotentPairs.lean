/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.QSeries
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Commuting pairs whose first matrix is nilpotent

Proves the nilpotent Feit–Fine generating-series identity for every finite field
`F` (`q = Fintype.card F`):

```
  nilpCommTotal F n / |GL_n(F)|
    = coeff n (∏ k ∈ Finset.range n, expand (k + 1) (qExpSeries (q⁻¹)))
```

via the elementary image-filtration recurrence on `W = LinearMap.range f`
(zero rational canonical form, zero PID structure theorem):

* For `k ≤ n` and `r = n - k`, `card_subspaces_finrank` gives
  `#{W ≤ F^n : finrank W = k} * (q^(r*k) * |GL_k| * |GL_r|) = |GL_n|`.
* `card_surjective_linearMap`: `#{h : U →ₗ Q : Surjective h} = ∏ i < t, (q^r - q^i)` (`t ≤ r`);
* In `card_lifts_over_image`, take `0 < r ≤ n`, a subspace `W` of dimension
  `k = n - r` and a nilpotent `f_W` on `W` of nullity `t`. The local count
  `hValidH` gives `q^(r*(k-t)) * Surj(r, t)` lifts of `f_W` with image `W`.
  Here `Surj(r, t)` counts linear surjections from dimension `r` to dimension `t`
  over `F` and is zero for `t > r`. Each lift is nilpotent.
* In the same proof `hfibG` gives `q^(r^2)` lifts of `g_W` commuting with each
  fixed lift `f`, assuming `g_W` commutes with `f_W`.
* For `0 < r ≤ n`, normalization gives `a = nilpNorm F` satisfying
  `a n r = ∑_{t ≤ r} qPochInv (q⁻¹) (r - t) * a (n - r) t`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs.FeitFine

open Matrix LinearMap Module Finset PowerSeries

section GLOrder

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `Fintype.card (GL (Fin n) F) = ∏ i : Fin n, (q ^ n - q ^ i.val)`. -/
theorem fintype_card_GL_field (n : ℕ) :
    Fintype.card (GL (Fin n) F) =
      ∏ i : Fin n, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) := by
  rw [← Nat.card_eq_fintype_card]
  exact Matrix.card_GL_field n

theorem card_GL_field_pos (n : ℕ) : 0 < Fintype.card (GL (Fin n) F) :=
  Fintype.card_pos_iff.mpr ⟨1⟩

omit [DecidableEq F] in
theorem card_F_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := F)

omit [DecidableEq F] in
theorem one_lt_card_F : (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card (α := F)

omit [DecidableEq F] in
theorem inv_card_F_pos : (0 : ℝ) < (Fintype.card F : ℝ)⁻¹ :=
  inv_pos.mpr card_F_pos

omit [DecidableEq F] in
theorem inv_card_F_lt_one : (Fintype.card F : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ one_lt_card_F

/-- Split `∏_{i < n} (q^n - q^i)` at `k ≤ n`:
`|GL_n(F)| = (∏_{i < k} (q^n - q^i)) * q^((n-k)*k) * |GL_{n-k}(F)|`. -/
theorem card_GL_split {n k : ℕ} (hk : k ≤ n) :
    (∏ i : Fin k, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ))) *
        (Fintype.card F ^ ((n - k) * k) * Fintype.card (GL (Fin (n - k)) F)) =
      Fintype.card (GL (Fin n) F) := by
  set q := Fintype.card F
  rw [fintype_card_GL_field (n - k), fintype_card_GL_field n]
  rw [Fin.prod_univ_eq_prod_range (fun i => q ^ n - q ^ i) k,
      Fin.prod_univ_eq_prod_range (fun i => q ^ (n - k) - q ^ i) (n - k),
      Fin.prod_univ_eq_prod_range (fun i => q ^ n - q ^ i) n]
  have hnk : k + (n - k) = n := Nat.add_sub_of_le hk
  have hsplit : ∏ i ∈ Finset.range n, (q ^ n - q ^ i) =
      (∏ i ∈ Finset.range k, (q ^ n - q ^ i)) *
        ∏ j ∈ Finset.range (n - k), (q ^ n - q ^ (k + j)) := by
    have h := Finset.prod_range_add (fun i => q ^ n - q ^ i) k (n - k)
    rwa [hnk] at h
  rw [hsplit]
  congr 1
  have hpow : q ^ ((n - k) * k) = ∏ _j ∈ Finset.range (n - k), q ^ k := by
    rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Nat.mul_sub_left_distrib, ← pow_add, ← pow_add, hnk]

/-- Real identity: `q^(m^2) / |GL_m(F)| = qPochInv (q⁻¹) m`. -/
theorem pow_sq_div_card_GL_eq_qPochInv (m : ℕ) :
    ((Fintype.card F : ℝ) ^ (m ^ 2)) / (Fintype.card (GL (Fin m) F) : ℝ) =
      qPochInv ((Fintype.card F : ℝ)⁻¹) m := by
  set q : ℕ := Fintype.card F
  have hq0 : (q : ℝ) ≠ 0 := (card_F_pos (F := F)).ne'
  have hGL : (Fintype.card (GL (Fin m) F) : ℝ) =
      ∏ i ∈ Finset.range m, ((q : ℝ) ^ m - (q : ℝ) ^ i) := by
    rw [fintype_card_GL_field m]
    change ((∏ i : Fin m, (q ^ m - q ^ (i : ℕ)) : ℕ) : ℝ) = _
    rw [Fin.prod_univ_eq_prod_range (fun i => q ^ m - q ^ i) m]
    push_cast
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < m := Finset.mem_range.mp hi
    have hle : q ^ i ≤ q ^ m := Nat.pow_le_pow_right Fintype.card_pos hi'.le
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  rw [hGL]
  have hfactor :
      (∏ i ∈ Finset.range m, ((q : ℝ) ^ m - (q : ℝ) ^ i)) =
        (q : ℝ) ^ (m ^ 2) *
          ∏ i ∈ Finset.range m, (1 - ((q : ℝ)⁻¹) ^ (m - i)) := by
    have hqm : (q : ℝ) ^ (m ^ 2) = ∏ _i ∈ Finset.range m, (q : ℝ) ^ m := by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul, sq]
    rw [hqm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < m := Finset.mem_range.mp hi
    rw [mul_sub, mul_one, inv_pow]
    congr 1
    have hadd : i + (m - i) = m := Nat.add_sub_of_le hi'.le
    have hpow_m : (q : ℝ) ^ m = (q : ℝ) ^ i * (q : ℝ) ^ (m - i) := by
      rw [← pow_add, hadd]
    rw [hpow_m]
    field_simp [hq0]
  have hreflect :
      (∏ i ∈ Finset.range m, (1 - ((q : ℝ)⁻¹) ^ (m - i))) =
        ∏ r ∈ Finset.range m, (1 - ((q : ℝ)⁻¹) ^ (r + 1)) := by
    rw [← Finset.prod_range_reflect (fun r => (1 - ((q : ℝ)⁻¹) ^ (r + 1))) m]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < m := Finset.mem_range.mp hi
    have heq : m - 1 - i + 1 = m - i := by omega
    rw [heq]
  rw [hfactor, hreflect]
  have hqsq : (q : ℝ) ^ (m ^ 2) ≠ 0 := pow_ne_zero _ hq0
  rw [div_mul_eq_div_div, div_self hqsq, one_div, ← Finset.prod_inv_distrib]
  rfl

end GLOrder

section SubspaceAndSurjectionCounting

private instance finite_linearMap {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] [Finite M] [Finite N] :
    Finite (M →ₗ[R] N) :=
  Finite.of_injective (fun f : M →ₗ[R] N => (f : M → N)) DFunLike.coe_injective

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- Cardinality of a finite-dimensional vector space over `F`: `Fintype.card V = q ^ finrank F V`. -/
theorem card_eq_pow_finrank_fintype {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] : Fintype.card V = Fintype.card F ^ Module.finrank F V :=
  Module.card_eq_pow_finrank (K := F) (V := V)

/-- Number of `k`-dimensional subspaces of `Fin n → F`, in cleared-denominator form. -/
theorem card_subspaces_finrank {n k : ℕ} (hk : k ≤ n) :
    Fintype.card {W : Submodule F (Fin n → F) // Module.finrank F W = k} *
        (Fintype.card F ^ ((n - k) * k) * Fintype.card (GL (Fin k) F) *
          Fintype.card (GL (Fin (n - k)) F)) =
      Fintype.card (GL (Fin n) F) := by
  classical
  let S := {s : Fin k → (Fin n → F) // LinearIndependent F s}
  let Sub := {W : Submodule F (Fin n → F) // Module.finrank F W = k}
  let toSub : S → Sub := fun s =>
    ⟨Submodule.span F (Set.range s.1), by rw [finrank_span_eq_card s.2, Fintype.card_fin]⟩
  have hcardS : Fintype.card S =
      ∏ i : Fin k, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) := by
    rw [← Nat.card_eq_fintype_card]
    have h := card_linearIndependent (K := F) (V := Fin n → F) (k := k)
      (by simpa [Module.finrank_fintype_fun_eq_card] using hk)
    simpa [Module.finrank_fintype_fun_eq_card] using h
  have hfiber : ∀ W : Sub, Fintype.card {s : S // toSub s = W} = Fintype.card (GL (Fin k) F) := by
    intro W
    -- Biject `{s : S // span s = W}` with `{t : Fin k → W.1 // LinearIndependent F t}`
    let e1 : {s : S // toSub s = W} ≃ {t : Fin k → W.1 // LinearIndependent F t} :=
      { toFun := fun ⟨⟨s, hs⟩, hW⟩ =>
          ⟨fun i => ⟨s i, by
            have hmem : s i ∈ Submodule.span F (Set.range s) :=
              Submodule.subset_span (Set.mem_range_self i)
            have hEq : Submodule.span F (Set.range s) = W.1 := congrArg Subtype.val hW
            rwa [hEq] at hmem⟩,
            hs.of_comp W.1.subtype⟩
        invFun := fun ⟨t, ht⟩ =>
          ⟨⟨fun i => (t i : Fin n → F), ht.map' W.1.subtype (Submodule.ker_subtype W.1)⟩, by
            apply Subtype.ext
            have hle : Submodule.span F (Set.range fun i => (t i : Fin n → F)) ≤ W.1 := by
              rw [Submodule.span_le]
              rintro _ ⟨i, rfl⟩
              exact (t i).2
            apply Submodule.eq_of_le_of_finrank_eq hle
            change Module.finrank F (Submodule.span F (Set.range (W.1.subtype ∘ t))) =
              Module.finrank F W.1
            rw [finrank_span_eq_card (ht.map' W.1.subtype (Submodule.ker_subtype W.1)),
              Fintype.card_fin, W.2]⟩
        left_inv := fun ⟨⟨s, hs⟩, hW⟩ => by ext i; rfl
        right_inv := fun ⟨t, ht⟩ => by ext i; rfl }
    rw [Fintype.card_congr e1, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have hli := card_linearIndependent (K := F) (V := W.1) (k := k) (by rw [W.2])
    rw [W.2] at hli
    rw [hli, Matrix.card_GL_field k]
  have hsum : Fintype.card S = Fintype.card Sub * Fintype.card (GL (Fin k) F) := by
    rw [Fintype.card_eq_sum_ones, ← Fintype.sum_fiberwise toSub (fun _ => 1)]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun W _ => hfiber W, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hsplit := card_GL_split (F := F) hk
  rw [← hcardS, hsum] at hsplit
  rw [← hsplit]
  ring

omit [DecidableEq F] in
/-- Number of surjective linear maps `U →ₗ[F] Q` between finite-dimensional spaces of
dimensions `r` and `t`. -/
theorem card_surjective_linearMap {U Q : Type*} [AddCommGroup U] [Module F U] [Fintype U]
    [DecidableEq U] [AddCommGroup Q] [Module F Q] [Fintype Q] [DecidableEq Q]
    {r t : ℕ} (hU : Module.finrank F U = r) (hQ : Module.finrank F Q = t) :
    Nat.card {h : U →ₗ[F] Q // Function.Surjective h} =
      if t ≤ r then ∏ i : Fin t, (Fintype.card F ^ r - Fintype.card F ^ (i : ℕ)) else 0 := by
  classical
  by_cases htr : t ≤ r
  · simp only [htr, ↓reduceIte]
    let eU : U ≃ₗ[F] (Fin r → F) := (Module.finBasisOfFinrankEq F U hU).equivFun
    let eQ : Q ≃ₗ[F] (Fin t → F) := (Module.finBasisOfFinrankEq F Q hQ).equivFun
    -- Transfer to `Matrix (Fin t) (Fin r) F` via `toLin'`
    let eLin : (U →ₗ[F] Q) ≃ Matrix (Fin t) (Fin r) F :=
      { toFun := fun h => LinearMap.toMatrix' (eQ.toLinearMap.comp (h.comp eU.symm.toLinearMap))
        invFun := fun M => eQ.symm.toLinearMap.comp ((Matrix.toLin' M).comp eU.toLinearMap)
        left_inv := fun h => by
          apply LinearMap.ext; intro u
          simp [Matrix.toLin'_toMatrix']
        right_inv := fun M => by
          ext i j
          simp }
    have hsurj_iff : ∀ h : U →ₗ[F] Q,
        Function.Surjective h ↔ LinearIndependent F (Matrix.of.symm (eLin h)) := by
      intro h
      let M : Matrix (Fin t) (Fin r) F := eLin h
      have h1 : Function.Surjective h ↔ Function.Surjective (Matrix.toLin' M) := by
        have hM : Matrix.toLin' M = eQ.toLinearMap.comp (h.comp eU.symm.toLinearMap) := by
          simp [M, eLin, Matrix.toLin'_toMatrix']
        rw [hM]
        constructor
        · intro hh
          exact eQ.surjective.comp (hh.comp eU.symm.surjective)
        · intro hcomp q
          obtain ⟨v, hv⟩ := hcomp (eQ q)
          exact ⟨eU.symm v, eQ.injective hv⟩
      rw [h1, ← LinearMap.range_eq_top]
      have h2 : LinearMap.range (Matrix.toLin' M) = ⊤ ↔ M.rank = t := by
        constructor
        · intro hr
          unfold Matrix.rank
          change Module.finrank F (LinearMap.range (Matrix.toLin' M)) = t
          rw [hr, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        · intro hr
          apply Submodule.eq_top_of_finrank_eq
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
          exact hr
      rw [h2, ← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
      have hcol : Mᵀ.col = Matrix.of.symm M := rfl
      rw [hcol, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank]
      exact eq_comm
    let eFinal : {h : U →ₗ[F] Q // Function.Surjective h} ≃
        {s : Fin t → (Fin r → F) // LinearIndependent F s} :=
      Equiv.subtypeEquiv (eLin.trans Matrix.of.symm) hsurj_iff
    rw [Nat.card_congr eFinal]
    have h := card_linearIndependent (K := F) (V := Fin r → F) (k := t)
      (by simpa [Module.finrank_fintype_fun_eq_card] using htr)
    simpa [Module.finrank_fintype_fun_eq_card] using h
  · simp only [htr, ↓reduceIte]
    have hEmpty : IsEmpty {h : U →ₗ[F] Q // Function.Surjective h} :=
      ⟨fun ⟨h, hh⟩ => by
        have hle := LinearMap.finrank_le_finrank_of_surjective hh
        omega⟩
    have hFin : Fintype {h : U →ₗ[F] Q // Function.Surjective h} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact @Fintype.card_eq_zero _ hFin hEmpty

omit [DecidableEq F] in
/-- Fiber size of post-composition by a surjective linear map `π : V →ₗ[F] W`:
every fiber of `h ↦ π ∘ h` on `U →ₗ[F] V` has cardinality `|ker π| ^ finrank F U`. -/
theorem card_fiber_comp_left {U V W : Type*}
    [AddCommGroup U] [Module F U] [Fintype U] [DecidableEq U]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    (π : V →ₗ[F] W) (hπ : Function.Surjective π) (target : U →ₗ[F] W) :
    Nat.card {h : U →ₗ[F] V // π.comp h = target} =
      Fintype.card F ^ (Module.finrank F U * Module.finrank F (LinearMap.ker π)) := by
  classical
  -- Construct one lift `h₀ : U →ₗ[F] V` using a basis of `U` and surjectivity of `π`
  let bU := Module.finBasis F U
  have hlift : ∀ i : Fin (Module.finrank F U), ∃ v : V, π v = target (bU i) :=
    fun i => hπ (target (bU i))
  choose v₀ hv₀ using hlift
  let h₀ : U →ₗ[F] V := bU.constr F v₀
  have hh₀ : π.comp h₀ = target := by
    apply bU.ext
    intro i
    simp [h₀, hv₀]
  -- Biject `{h // π.comp h = target}` with `U →ₗ[F] ker π` via `h ↦ h - h₀`
  let e : {h : U →ₗ[F] V // π.comp h = target} ≃ (U →ₗ[F] LinearMap.ker π) :=
    { toFun := fun ⟨h, hh⟩ =>
        (h - h₀).codRestrict (LinearMap.ker π) fun u => by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
          have h1 : π (h u) = target u := by simpa using LinearMap.congr_fun hh u
          have h2 : π (h₀ u) = target u := by simpa using LinearMap.congr_fun hh₀ u
          rw [h1, h2, sub_self]
      invFun := fun δ =>
        ⟨h₀ + (LinearMap.ker π).subtype.comp δ, by
          ext u
          simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, Submodule.coe_subtype]
          have h1 : π (h₀ u) = target u := by simpa using LinearMap.congr_fun hh₀ u
          have h2 : π (δ u).1 = 0 := LinearMap.mem_ker.mp (δ u).2
          rw [h1, h2, add_zero]⟩
      left_inv := fun ⟨h, hh⟩ => by
        apply Subtype.ext
        ext u
        simp
      right_inv := fun δ => by
        ext u
        simp }
  let eMat : (U →ₗ[F] LinearMap.ker π) ≃ (Fin (Module.finrank F U) → LinearMap.ker π) :=
    { toFun := fun f i => f (bU i)
      invFun := fun g => bU.constr F g
      left_inv := fun f => bU.ext fun i => by simp
      right_inv := fun g => funext fun i => by simp }
  rw [Nat.card_congr (e.trans eMat), Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    card_eq_pow_finrank_fintype (F := F) (V := LinearMap.ker π), ← pow_mul, mul_comm]

end SubspaceAndSurjectionCounting

section NilpotentRecurrence

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Commuting endomorphism pairs `(f, g)` on `V` with `f` nilpotent and `finrank (ker f) = r`. -/
abbrev NilpCommEnd (F : Type*) [Field F] (V : Type*) [AddCommGroup V] [Module F V] (r : ℕ) :=
  {fg : Module.End F V × Module.End F V //
    IsNilpotent fg.1 ∧ Module.finrank F (LinearMap.ker fg.1) = r ∧ fg.1 * fg.2 = fg.2 * fg.1}

/-- Count of commuting pairs on `Fin n → F` whose first matrix is nilpotent with nullity `r`. -/
noncomputable def nilpCommCount (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n r : ℕ) : ℕ :=
  Nat.card (NilpCommEnd F (Fin n → F) r)

/-- Total count of commuting matrix pairs `(A, B)` in `M_n(F)` with `A` nilpotent. -/
noncomputable def nilpCommTotal (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) : ℕ := by
  classical
  exact Fintype.card
    {AB : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F //
      IsNilpotent AB.1 ∧ AB.1 * AB.2 = AB.2 * AB.1}

/-- Normalized nilpotent count `nilpCommCount F n r / |GL_n(F)|`. -/
noncomputable def nilpNorm (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n r : ℕ) : ℝ :=
  (nilpCommCount F n r : ℝ) / (Fintype.card (GL (Fin n) F) : ℝ)

omit [Fintype F] [DecidableEq F] in
private lemma linearEquiv_conj_mul {V V' : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (e : V ≃ₗ[F] V') (a b : Module.End F V) :
    e.conj (a * b) = e.conj a * e.conj b := by
  apply LinearMap.ext; intro v'
  simp [LinearEquiv.conj_apply, Module.End.mul_apply]

omit [Fintype F] [DecidableEq F] in
private lemma linearEquiv_conj_pow {V V' : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (e : V ≃ₗ[F] V') (a : Module.End F V) (m : ℕ) :
    e.conj (a ^ m) = e.conj a ^ m := by
  induction m with
  | zero => apply LinearMap.ext; intro v'; simp [LinearEquiv.conj_apply]
  | succ m ih => rw [pow_succ, pow_succ, linearEquiv_conj_mul, ih]

/-- Transport `NilpCommEnd` across any linear equivalence `V ≃ₗ[F] V'`. -/
noncomputable def nilpCommEndCongr {V V' : Type*}
    [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
    (e : V ≃ₗ[F] V') (r : ℕ) : NilpCommEnd F V r ≃ NilpCommEnd F V' r where
  toFun fg :=
    ⟨(e.conj fg.1.1, e.conj fg.1.2), by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨m, hm⟩ := fg.2.1
        refine ⟨m, ?_⟩
        rw [← linearEquiv_conj_pow, hm, map_zero]
      · have hker : LinearMap.ker (e.conj fg.1.1) =
            Submodule.map e.toLinearMap (LinearMap.ker fg.1.1) := by
          ext v'
          simp only [LinearMap.mem_ker, LinearEquiv.conj_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, Submodule.mem_map]
          constructor
          · intro hv
            refine ⟨e.symm v', ?_, e.apply_symm_apply v'⟩
            exact e.injective (by simpa using hv)
          · rintro ⟨v, hv, rfl⟩
            simp [hv]
        rw [hker, LinearEquiv.finrank_map_eq, fg.2.2.1]
      · rw [← linearEquiv_conj_mul, ← linearEquiv_conj_mul, fg.2.2.2]⟩
  invFun fg :=
    ⟨(e.symm.conj fg.1.1, e.symm.conj fg.1.2), by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨m, hm⟩ := fg.2.1
        refine ⟨m, ?_⟩
        rw [← linearEquiv_conj_pow, hm, map_zero]
      · have hker : LinearMap.ker (e.symm.conj fg.1.1) =
            Submodule.map e.symm.toLinearMap (LinearMap.ker fg.1.1) := by
          ext v
          simp only [LinearMap.mem_ker, LinearEquiv.conj_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, Submodule.mem_map]
          constructor
          · intro hv
            refine ⟨e v, ?_, e.symm_apply_apply v⟩
            exact e.symm.injective (by simpa using hv)
          · rintro ⟨v', hv', rfl⟩
            simp [hv']
        rw [hker, LinearEquiv.finrank_map_eq, fg.2.2.1]
      · rw [← linearEquiv_conj_mul, ← linearEquiv_conj_mul, fg.2.2.2]⟩
  left_inv fg := by
    apply Subtype.ext
    apply Prod.ext <;> (apply LinearMap.ext; intro v; simp [LinearEquiv.conj_apply])
  right_inv fg := by
    apply Subtype.ext
    apply Prod.ext <;> (apply LinearMap.ext; intro v; simp [LinearEquiv.conj_apply])

theorem card_nilpCommEnd_of_finrank {V : Type*} [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] {k t : ℕ} (hV : Module.finrank F V = k) :
    Nat.card (NilpCommEnd F V t) = nilpCommCount F k t := by
  let e : V ≃ₗ[F] (Fin k → F) := (Module.finBasisOfFinrankEq F V hV).equivFun
  exact Nat.card_congr (nilpCommEndCongr (F := F) e t)

theorem nilpCommTotal_eq_sum (n : ℕ) :
    nilpCommTotal F n = ∑ r ∈ Finset.range (n + 1), nilpCommCount F n r := by
  classical
  have htoLin_pow : ∀ (A : Matrix (Fin n) (Fin n) F) (m : ℕ),
      Matrix.toLin' (A ^ m) = Matrix.toLin' A ^ m := by
    intro A m
    induction m with
    | zero => exact Matrix.toLin'_one
    | succ m ih => rw [pow_succ, pow_succ, Matrix.toLin'_mul, ih]; rfl
  let E := {fg : Module.End F (Fin n → F) × Module.End F (Fin n → F) //
    IsNilpotent fg.1 ∧ fg.1 * fg.2 = fg.2 * fg.1}
  let eLin := Matrix.toLin' (R := F) (n := Fin n) (m := Fin n)
  let e1 : {AB : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F //
      IsNilpotent AB.1 ∧ AB.1 * AB.2 = AB.2 * AB.1} ≃ E :=
    Equiv.subtypeEquiv (eLin.toEquiv.prodCongr eLin.toEquiv) fun AB => by
      simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, LinearEquiv.coe_toEquiv]
      constructor
      · rintro ⟨⟨m, hm⟩, hc⟩
        refine ⟨⟨m, ?_⟩, ?_⟩
        · change Matrix.toLin' AB.1 ^ m = 0
          rw [← htoLin_pow, hm, map_zero]
        · change Matrix.toLin' AB.1 ∘ₗ Matrix.toLin' AB.2 =
            Matrix.toLin' AB.2 ∘ₗ Matrix.toLin' AB.1
          rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hc]
      · rintro ⟨⟨m, hm⟩, hc⟩
        refine ⟨⟨m, eLin.injective ?_⟩, eLin.injective ?_⟩
        · change Matrix.toLin' (AB.1 ^ m) = Matrix.toLin' 0
          rw [htoLin_pow, hm, map_zero]
        · change Matrix.toLin' (AB.1 * AB.2) = Matrix.toLin' (AB.2 * AB.1)
          rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
          exact hc
  have : Fintype E := Fintype.ofFinite E
  rw [nilpCommTotal, ← Nat.card_eq_fintype_card, Nat.card_congr e1, Nat.card_eq_fintype_card]
  let idx : E → Fin (n + 1) := fun fg =>
    ⟨Module.finrank F (LinearMap.ker fg.1.1), by
      have hle : Module.finrank F (LinearMap.ker fg.1.1) ≤ n := by
        have := Submodule.finrank_le (LinearMap.ker fg.1.1)
        simpa [Module.finrank_fintype_fun_eq_card] using this
      omega⟩
  rw [Fintype.card_eq_sum_ones, ← Fintype.sum_fiberwise idx (fun _ => 1)]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hfib : ∀ x : Fin (n + 1),
      Fintype.card {fg : E // idx fg = x} = nilpCommCount F n x.val := by
    intro x
    let e2 : {fg : E // idx fg = x} ≃ NilpCommEnd F (Fin n → F) x.val :=
      { toFun := fun ⟨⟨fg, hnil, hcomm⟩, hidx⟩ =>
          ⟨fg, hnil, congrArg Fin.val hidx, hcomm⟩
        invFun := fun ⟨fg, hnil, hker, hcomm⟩ =>
          ⟨⟨fg, hnil, hcomm⟩, Fin.ext hker⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e2]
    rfl
  simp_rw [hfib]
  exact Fin.sum_univ_eq_sum_range (fun r => nilpCommCount F n r) (n + 1)

theorem nilpNorm_zero_zero : nilpNorm F 0 0 = 1 := by
  classical
  unfold nilpNorm nilpCommCount
  have : Fintype (NilpCommEnd F (Fin 0 → F) 0) := Fintype.ofFinite _
  have h1 : Nat.card (NilpCommEnd F (Fin 0 → F) 0) = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    refine ⟨⟨(0, 0), ⟨1, pow_one 0⟩, ?_, rfl⟩, fun x => ?_⟩
    · exact Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
    · apply Subtype.ext
      apply Prod.ext <;> (apply LinearMap.ext; intro v; exact Subsingleton.elim _ _)
  have h2 : Fintype.card (GL (Fin 0) F) = 1 := by
    rw [fintype_card_GL_field 0]
    simp
  rw [h1, h2]
  norm_num

theorem nilpNorm_eq_zero_of_lt {n r : ℕ} (h : n < r) : nilpNorm F n r = 0 := by
  unfold nilpNorm nilpCommCount
  have hEmpty : IsEmpty (NilpCommEnd F (Fin n → F) r) :=
    ⟨fun ⟨⟨f, _⟩, _, hker, _⟩ => by
      dsimp only at hker
      have hle : Module.finrank F (LinearMap.ker f) ≤ n := by
        have := Submodule.finrank_le (LinearMap.ker f)
        simpa [Module.finrank_fintype_fun_eq_card] using this
      omega⟩
  have hFin : Fintype (NilpCommEnd F (Fin n → F) r) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, @Fintype.card_eq_zero _ hFin hEmpty]
  simp

theorem nilpNorm_zero_of_pos {n : ℕ} (hn : 0 < n) : nilpNorm F n 0 = 0 := by
  unfold nilpNorm nilpCommCount
  have hEmpty : IsEmpty (NilpCommEnd F (Fin n → F) 0) :=
    ⟨fun ⟨⟨f, _⟩, ⟨m, hm⟩, hker, _⟩ => by
      dsimp only at hm hker
      have hkerbot : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp hker
      have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hkerbot
      have hinjm : Function.Injective (f ^ m) := by
        clear hm
        induction m with
        | zero => exact Function.injective_id
        | succ m ih =>
          rw [pow_succ']
          exact hinj.comp ih
      have hv : (fun _ : Fin n => (1 : F)) ≠ 0 := by
        intro h0
        have := congrFun h0 ⟨0, hn⟩
        exact one_ne_zero this
      have hfm : (f ^ m) (fun _ : Fin n => (1 : F)) = (f ^ m) 0 := by
        rw [hm]; simp
      exact hv (hinjm hfm)⟩
  have hFin : Fintype (NilpCommEnd F (Fin n → F) 0) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, @Fintype.card_eq_zero _ hFin hEmpty]
  simp

/-- Main subspace-filtration step: for `0 < r ≤ n`, `k = n - r`, fixed `W` of dim `k`,
and a fixed commuting pair `(fW, gW)` on `W` with `fW` nilpotent and `dim ker fW = t`,
the number of lifts `(f, g)` on `V = Fin n → F` with `range f = W`, `f|_W = fW`,
`g|_W = gW`, and `f * g = g * f` is `q^(r^2 + r*(k-t)) * Surj(r, t)`. -/
theorem card_lifts_over_image {n r : ℕ} (_hr0 : 0 < r) (hrn : r ≤ n)
    (W : Submodule F (Fin n → F)) (hW : Module.finrank F W = n - r)
    (t : ℕ) (fgW : NilpCommEnd F W t) :
    let k := n - r
    Nat.card {fg : NilpCommEnd F (Fin n → F) r //
      LinearMap.range fg.1.1 = W ∧
      (∀ w : W, fg.1.1 w = fgW.1.1 w) ∧
      (∀ w : W, fg.1.2 w = fgW.1.2 w)} =
      if t ≤ r then
        Fintype.card F ^ (r ^ 2 + r * (k - t)) *
          ∏ i : Fin t, (Fintype.card F ^ r - Fintype.card F ^ (i : ℕ))
      else 0 := by
  classical
  intro k
  -- Pick a complement `U` of `W` in `V = Fin n → F`; `finrank U = r`
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  have hU : Module.finrank F U = r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hWU
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hW] at hsum
    omega
  -- Direct sum equiv `W × U ≃ₗ[F] (Fin n → F)`
  let eWU : (W × U) ≃ₗ[F] (Fin n → F) := Submodule.prodEquivOfIsCompl W U hWU
  have heWU_apply : ∀ (w : W) (u : U), eWU (w, u) = (w : Fin n → F) + (u : Fin n → F) := by
    intro w u
    change (W.subtype.coprod U.subtype) (w, u) = _
    simp
  have heWU_symm_W : ∀ w : W, eWU.symm (w : Fin n → F) = (w, 0) := fun w =>
    eWU.injective (by rw [eWU.apply_symm_apply, heWU_apply, Submodule.coe_zero, add_zero])
  have heWU_symm_U : ∀ u : U, eWU.symm (u : Fin n → F) = (0, u) := fun u =>
    eWU.injective (by rw [eWU.apply_symm_apply, heWU_apply, Submodule.coe_zero, zero_add])
  let fW : Module.End F W := fgW.1.1
  let gW : Module.End F W := fgW.1.2
  have hfW_nilp : IsNilpotent fW := fgW.2.1
  have hfW_ker : Module.finrank F (LinearMap.ker fW) = t := fgW.2.2.1
  have hfW_comm : fW * gW = gW * fW := fgW.2.2.2
  -- Quotient `Q = W ⧸ range fW` has dimension `t`
  let Q := W ⧸ LinearMap.range fW
  let πQ : W →ₗ[F] Q := Submodule.mkQ (LinearMap.range fW)
  have hrank_fW : Module.finrank F (LinearMap.range fW) = k - t := by
    have hrn_fW := LinearMap.finrank_range_add_finrank_ker fW
    rw [hW, hfW_ker] at hrn_fW
    omega
  have hQ : Module.finrank F Q = t := by
    have hq : Module.finrank F Q + Module.finrank F (LinearMap.range fW) = Module.finrank F W :=
      Submodule.finrank_quotient_add_finrank (LinearMap.range fW)
    rw [hW, hrank_fW] at hq
    have htk : t ≤ k := by
      have := Submodule.finrank_le (LinearMap.ker fW)
      rw [hW, hfW_ker] at this
      exact this
    omega
  -- Step 1: Identify lifts `f : End F V` with `range f = W` and `f|_W = fW` with
  -- `h : U →ₗ[F] W` such that `πQ.comp h : U →ₗ[F] Q` is surjective.
  let mkF : (U →ₗ[F] W) → Module.End F (Fin n → F) := fun h =>
    (W.subtype.comp (fW.coprod h)).comp eWU.symm.toLinearMap
  have hmkF_W : ∀ (h : U →ₗ[F] W) (w : W), mkF h w = fW w := fun h w => by
    simp [mkF, heWU_symm_W]
  have hmkF_U : ∀ (h : U →ₗ[F] W) (u : U), mkF h u = h u := fun h u => by
    simp [mkF, heWU_symm_U]
  have hmkF_range_le : ∀ h : U →ₗ[F] W, LinearMap.range (mkF h) ≤ W := by
    rintro h _ ⟨v, rfl⟩
    exact ((fW.coprod h) (eWU.symm v)).2
  have hmkF_range_eq_iff : ∀ h : U →ₗ[F] W,
      LinearMap.range (mkF h) = W ↔ Function.Surjective (πQ.comp h) := by
    intro h
    constructor
    · intro hrange q
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range fW) q
      have hw : (w : Fin n → F) ∈ LinearMap.range (mkF h) := by rw [hrange]; exact w.2
      obtain ⟨v, hv⟩ := hw
      obtain ⟨⟨w', u⟩, rfl⟩ := eWU.surjective v
      have hsum : (fW w' + h u : W) = w := by
        apply Subtype.ext
        simpa [mkF, eWU] using hv
      refine ⟨u, ?_⟩
      change Submodule.Quotient.mk (h u) = Submodule.Quotient.mk w
      rw [Submodule.Quotient.eq]
      have hsub : h u - w = -(fW w') := by
        rw [← hsum]; abel
      rw [hsub]
      exact Submodule.neg_mem _ (LinearMap.mem_range_self fW w')
    · intro hsurj
      apply le_antisymm (hmkF_range_le h)
      intro x hx
      obtain ⟨u, hu⟩ := hsurj (Submodule.Quotient.mk ⟨x, hx⟩)
      have hdiff : h u - ⟨x, hx⟩ ∈ LinearMap.range fW := by
        change Submodule.Quotient.mk (h u) = Submodule.Quotient.mk ⟨x, hx⟩ at hu
        rwa [Submodule.Quotient.eq] at hu
      obtain ⟨w', hw'⟩ := hdiff
      refine ⟨eWU (-w', u), ?_⟩
      have hcalc : fW (-w') + h u = ⟨x, hx⟩ := by
        rw [map_neg, hw']; abel
      simpa [mkF, eWU] using congrArg Subtype.val hcalc
  have hmkF_nilp : ∀ h : U →ₗ[F] W, IsNilpotent (mkF h) := by
    intro h
    obtain ⟨m, hm⟩ := hfW_nilp
    refine ⟨m + 1, ?_⟩
    apply LinearMap.ext; intro v
    have hvW : mkF h v ∈ W := hmkF_range_le h (LinearMap.mem_range_self (mkF h) v)
    have hpow : ∀ j (w : W), (mkF h ^ j) (w : Fin n → F) = (fW ^ j) w := by
      intro j
      induction j with
      | zero => intro w; simp
      | succ j ih =>
        intro w
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hmkF_W]
    rw [pow_succ, Module.End.mul_apply, hpow m ⟨mkF h v, hvW⟩, hm]
    simp
  have hmkF_ker : ∀ h : U →ₗ[F] W, LinearMap.range (mkF h) = W →
      Module.finrank F (LinearMap.ker (mkF h)) = r := by
    intro h hrange
    have hrn := LinearMap.finrank_range_add_finrank_ker (mkF h)
    rw [hrange, hW, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega
  -- Step 2: Fiber of valid `g` for each valid `h` (size `q^(r^2)`)
  let ValidH := {h : U →ₗ[F] W // Function.Surjective (πQ.comp h)}
  let mkG : (U →ₗ[F] (Fin n → F)) → Module.End F (Fin n → F) := fun s =>
    (W.subtype.comp gW).coprod s |>.comp eWU.symm.toLinearMap
  have hmkG_W : ∀ (s : U →ₗ[F] (Fin n → F)) (w : W), mkG s w = gW w := fun s w => by
    simp [mkG, heWU_symm_W]
  have hmkG_U : ∀ (s : U →ₗ[F] (Fin n → F)) (u : U), mkG s u = s u := fun s u => by
    simp [mkG, heWU_symm_U]
  -- Biject the full lift set with `Σ h : ValidH, {s : U →ₗ[F] V // fToW h ∘ s = gW ∘ h}`
  let fToW (h : U →ₗ[F] W) : (Fin n → F) →ₗ[F] W := (fW.coprod h).comp eWU.symm.toLinearMap
  have hfToW_val : ∀ (h : U →ₗ[F] W) (v : Fin n → F), (fToW h v : Fin n → F) = mkF h v :=
    fun _ _ => rfl
  have hfToW_surj : ∀ h : ValidH, Function.Surjective (fToW h.1) := by
    intro h w
    have hrange := (hmkF_range_eq_iff h.1).mpr h.2
    have hw : (w : Fin n → F) ∈ LinearMap.range (mkF h.1) := by rw [hrange]; exact w.2
    obtain ⟨v, hv⟩ := hw
    exact ⟨v, Subtype.ext hv⟩
  have hfToW_ker : ∀ h : ValidH, Module.finrank F (LinearMap.ker (fToW h.1)) = r := by
    intro h
    have hker_eq : LinearMap.ker (fToW h.1) = LinearMap.ker (mkF h.1) := by
      ext v
      simp only [LinearMap.mem_ker]
      exact ⟨fun hv => by rw [← hfToW_val, hv]; rfl,
        fun hv => Subtype.ext (by simpa [hfToW_val] using hv)⟩
    rw [hker_eq]
    exact hmkF_ker h.1 ((hmkF_range_eq_iff h.1).mpr h.2)
  have hmkF_uniq : ∀ (f : Module.End F (Fin n → F)) (h : U →ₗ[F] W),
      (∀ w : W, f w = fW w) → (∀ u : U, f u = h u) → mkF h = f := by
    intro f h hfw hfu
    apply LinearMap.ext; intro v
    obtain ⟨⟨w, u⟩, rfl⟩ := eWU.surjective v
    rw [heWU_apply, map_add, map_add, hmkF_W, hmkF_U, hfw w, hfu u]
  have hmkG_uniq : ∀ (g : Module.End F (Fin n → F)) (s : U →ₗ[F] (Fin n → F)),
      (∀ w : W, g w = gW w) → (∀ u : U, g u = s u) → mkG s = g := by
    intro g s hgw hgu
    apply LinearMap.ext; intro v
    obtain ⟨⟨w, u⟩, rfl⟩ := eWU.surjective v
    rw [heWU_apply, map_add, map_add, hmkG_W, hmkG_U, hgw w, hgu u]
  have hsig_eq : ∀ (x y : Σ h : ValidH, {s : U →ₗ[F] (Fin n → F) // (fToW h.1).comp s = gW.comp h.1}),
      x.1.1 = y.1.1 → x.2.1 = y.2.1 → x = y := by
    rintro ⟨⟨h₁, hh₁⟩, ⟨s₁, hs₁⟩⟩ ⟨⟨h₂, hh₂⟩, ⟨s₂, hs₂⟩⟩ hh hs
    dsimp only at hh hs
    subst hh
    subst hs
    rfl
  let eFull :
      {fg : NilpCommEnd F (Fin n → F) r //
        LinearMap.range fg.1.1 = W ∧
        (∀ w : W, fg.1.1 w = fgW.1.1 w) ∧
        (∀ w : W, fg.1.2 w = fgW.1.2 w)} ≃
      Σ h : ValidH, {s : U →ₗ[F] (Fin n → F) // (fToW h.1).comp s = gW.comp h.1} :=
    { toFun := fun ⟨⟨⟨f, g⟩, _, _, hcomm⟩, hrange, hf_eq, hg_eq⟩ =>
        let h : U →ₗ[F] W := (f.comp U.subtype).codRestrict W fun u => by
          rw [← hrange]; exact LinearMap.mem_range_self f u
        have hf_eq_mk : f = mkF h := (hmkF_uniq f h hf_eq (fun _ => rfl)).symm
        have hh_surj : Function.Surjective (πQ.comp h) :=
          (hmkF_range_eq_iff h).mp (hf_eq_mk ▸ hrange)
        let s : U →ₗ[F] (Fin n → F) := g.comp U.subtype
        ⟨⟨h, hh_surj⟩, ⟨s, by
          apply LinearMap.ext; intro u
          apply Subtype.ext
          change (mkF h) (g u) = (gW (h u) : Fin n → F)
          rw [← hf_eq_mk]
          have h1 := LinearMap.congr_fun hcomm (u : Fin n → F)
          simp only [Module.End.mul_apply] at h1
          rw [h1]
          exact hg_eq (h u)⟩⟩
      invFun := fun ⟨⟨h, hh⟩, ⟨s, hs⟩⟩ =>
        ⟨⟨(mkF h, mkG s),
          hmkF_nilp h,
          hmkF_ker h ((hmkF_range_eq_iff h).mpr hh),
          by
            apply LinearMap.ext; intro v
            obtain ⟨⟨w, u⟩, rfl⟩ := eWU.surjective v
            simp only [Module.End.mul_apply]
            rw [heWU_apply, map_add, map_add, map_add, map_add,
              hmkG_W, hmkF_W, hmkF_W, hmkG_W, hmkG_U, hmkF_U, hmkG_W]
            congr 1
            · exact congrArg Subtype.val (LinearMap.congr_fun hfW_comm w)
            · exact congrArg Subtype.val (LinearMap.congr_fun hs u)⟩,
          (hmkF_range_eq_iff h).mpr hh,
          hmkF_W h,
          hmkG_W s⟩
      left_inv := fun ⟨⟨⟨f, g⟩, _, _, _⟩, _, hf_eq, hg_eq⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · exact hmkF_uniq f _ hf_eq (fun _ => rfl)
        · exact hmkG_uniq g _ hg_eq (fun _ => rfl)
      right_inv := fun ⟨⟨h, _⟩, ⟨s, _⟩⟩ =>
        hsig_eq _ _
          (LinearMap.ext fun u => Subtype.ext (hmkF_U h u))
          (LinearMap.ext fun u => hmkG_U s u) }
  have : Fintype ValidH := Fintype.ofFinite _
  have : ∀ h : ValidH, Fintype {s : U →ₗ[F] (Fin n → F) // (fToW h.1).comp s = gW.comp h.1} :=
    fun _ => Fintype.ofFinite _
  rw [Nat.card_congr eFull, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfibG : ∀ h : ValidH,
      Fintype.card {s : U →ₗ[F] (Fin n → F) // (fToW h.1).comp s = gW.comp h.1} =
        Fintype.card F ^ (r ^ 2) := by
    intro h
    rw [← Nat.card_eq_fintype_card,
      card_fiber_comp_left (fToW h.1) (hfToW_surj h) (gW.comp h.1), hU, hfToW_ker h, sq]
  simp_rw [hfibG]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Step 3: Count `ValidH = {h : U →ₗ[F] W // Surjective (πQ.comp h)}`
  have : Fintype {hbar : U →ₗ[F] Q // Function.Surjective hbar} := Fintype.ofFinite _
  have hValidH : Fintype.card ValidH =
      Fintype.card F ^ (r * (k - t)) *
        Nat.card {hbar : U →ₗ[F] Q // Function.Surjective hbar} := by
    let proj : ValidH → {hbar : U →ₗ[F] Q // Function.Surjective hbar} :=
      fun h => ⟨πQ.comp h.1, h.2⟩
    rw [Fintype.card_eq_sum_ones, ← Fintype.sum_fiberwise proj (fun _ => 1)]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    have hfib : ∀ hbar : {hbar : U →ₗ[F] Q // Function.Surjective hbar},
        Fintype.card {h : ValidH // proj h = hbar} = Fintype.card F ^ (r * (k - t)) := by
      intro hbar
      let eF : {h : ValidH // proj h = hbar} ≃ {h : U →ₗ[F] W // πQ.comp h = hbar.1} :=
        { toFun := fun ⟨⟨h, _⟩, hh⟩ => ⟨h, congrArg Subtype.val hh⟩
          invFun := fun ⟨h, hh⟩ => ⟨⟨h, hh.symm ▸ hbar.2⟩, Subtype.ext hh⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eF,
        card_fiber_comp_left πQ (Submodule.mkQ_surjective _) hbar.1,
        hU, Submodule.ker_mkQ, hrank_fW]
    rw [Finset.sum_congr rfl fun hbar _ => hfib hbar, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]
  rw [hValidH, card_surjective_linearMap (F := F) hU hQ]
  split_ifs with htr
  · rw [pow_add]
    ring
  · ring

/-- Exact nilpotent recurrence on normalized counts:
for `0 < r ≤ n`, `nilpNorm F n r = ∑ t ≤ r, qPochInv (q⁻¹) (r - t) * nilpNorm F (n - r) t`. -/
theorem nilpNorm_recurrence {n r : ℕ} (_hn : 0 < n) (hr0 : 0 < r) (hrn : r ≤ n) :
    nilpNorm F n r =
      ∑ t ∈ Finset.range (r + 1),
        qPochInv ((Fintype.card F : ℝ)⁻¹) (r - t) * nilpNorm F (n - r) t := by
  classical
  set k := n - r
  set q := Fintype.card F
  -- Partition `NilpCommEnd F (Fin n → F) r` by `W = range f` (which has `finrank W = k`)
  -- and the restricted pair `(f|_W, g|_W)` with its nullity `t = finrank (ker f|_W) ≤ r`
  let Sub := {W : Submodule F (Fin n → F) // Module.finrank F W = k}
  let toSub : NilpCommEnd F (Fin n → F) r → Sub := fun fg =>
    ⟨LinearMap.range fg.1.1, by
      have hrn_eq := LinearMap.finrank_range_add_finrank_ker fg.1.1
      rw [fg.2.2.1, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn_eq
      omega⟩
  have : Fintype (NilpCommEnd F (Fin n → F) r) := Fintype.ofFinite _
  have hpartW : nilpCommCount F n r =
      ∑ W : Sub, Fintype.card {fg : NilpCommEnd F (Fin n → F) r // toSub fg = W} := by
    unfold nilpCommCount
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones, ← Fintype.sum_fiberwise toSub (fun _ => 1)]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  -- Every fiber over `W` has the same cardinality!
  have hWfib : ∀ W : Sub,
      Fintype.card {fg : NilpCommEnd F (Fin n → F) r // toSub fg = W} =
        ∑ t ∈ Finset.range (r + 1),
          nilpCommCount F k t *
            (q ^ (r ^ 2 + r * (k - t)) *
              ∏ i : Fin t, (q ^ r - q ^ (i : ℕ))) := by
    intro W
    -- Restrict `(f, g)` to `W`: both preserve `W = range f`, and `f|_W` is nilpotent!
    let restrictW : {fg : NilpCommEnd F (Fin n → F) r // toSub fg = W} →
        Σ t : Fin (k + 1), NilpCommEnd F W.1 t.1 := fun ⟨⟨⟨f, g⟩, hnil, hker, hcomm⟩, hrange⟩ =>
      have hrW : LinearMap.range f = W.1 := congrArg Subtype.val hrange
      have hfW_inv : ∀ x ∈ W.1, f x ∈ W.1 := fun x _ => by
        rw [← hrW]; exact LinearMap.mem_range_self f x
      have hgW_inv : ∀ x ∈ W.1, g x ∈ W.1 := fun x hx => by
        rw [← hrW] at hx ⊢
        obtain ⟨v, rfl⟩ := hx
        have h1 := LinearMap.congr_fun hcomm v
        simp only [Module.End.mul_apply] at h1
        rw [← h1]
        exact LinearMap.mem_range_self f (g v)
      let fW : Module.End F W.1 := f.restrict hfW_inv
      let gW : Module.End F W.1 := g.restrict hgW_inv
      have hfW_nilp : IsNilpotent fW := by
        obtain ⟨m, hm⟩ := hnil
        refine ⟨m, ?_⟩
        apply LinearMap.ext; intro w
        apply Subtype.ext
        have hpow : ∀ j (x : W.1), ((fW ^ j) x : Fin n → F) = (f ^ j) x := by
          intro j
          induction j with
          | zero => intro x; simp
          | succ j ih =>
            intro x
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
            exact congrArg f (ih x)
        rw [hpow m w, hm]
        simp
      have hfW_comm : fW * gW = gW * fW := by
        apply LinearMap.ext; intro w
        apply Subtype.ext
        exact LinearMap.congr_fun hcomm (w : Fin n → F)
      let t : Fin (k + 1) := ⟨Module.finrank F (LinearMap.ker fW), by
        have hle := Submodule.finrank_le (LinearMap.ker fW)
        rw [W.2] at hle
        omega⟩
      ⟨t, ⟨(fW, gW), hfW_nilp, rfl, hfW_comm⟩⟩
    have : ∀ t : Fin (k + 1), Fintype (NilpCommEnd F W.1 t.1) := fun _ => Fintype.ofFinite _
    rw [Fintype.card_eq_sum_ones, ← Fintype.sum_fiberwise restrictW (fun _ => 1)]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [Fintype.sum_sigma]
    have hfib_eq : ∀ (t : Fin (k + 1)) (fgW : NilpCommEnd F W.1 t.1),
        Fintype.card {x : {fg : NilpCommEnd F (Fin n → F) r // toSub fg = W} //
            restrictW x = ⟨t, fgW⟩} =
          if t.1 ≤ r then
            q ^ (r ^ 2 + r * (k - t.1)) *
              ∏ i : Fin t.1, (q ^ r - q ^ (i : ℕ))
          else 0 := by
      intro t fgW
      have hres_eq : ∀ (x : Σ s : Fin (k + 1), NilpCommEnd F W.1 s.1),
          x.2.1.1 = fgW.1.1 → x.2.1.2 = fgW.1.2 → x = ⟨t, fgW⟩ := by
        rintro ⟨s, ⟨⟨f', g'⟩, hnil', hker', hcomm'⟩⟩ hf' hg'
        dsimp only at hf' hg' hker'
        rcases fgW with ⟨⟨f₀, g₀⟩, hnil₀, hker₀, hcomm₀⟩
        dsimp only at hf' hg' hker₀
        subst hf'
        subst hg'
        have hs : s = t := Fin.ext (hker'.symm.trans hker₀)
        subst hs
        rfl
      let eFib :
          {x : {fg : NilpCommEnd F (Fin n → F) r // toSub fg = W} // restrictW x = ⟨t, fgW⟩} ≃
          {fg : NilpCommEnd F (Fin n → F) r //
            LinearMap.range fg.1.1 = W.1 ∧
            (∀ w : W.1, fg.1.1 w = fgW.1.1 w) ∧
            (∀ w : W.1, fg.1.2 w = fgW.1.2 w)} :=
        { toFun := fun ⟨⟨fg, hrange⟩, hres⟩ =>
            ⟨fg, congrArg Subtype.val hrange,
              fun w => by
                have hpair : (restrictW ⟨fg, hrange⟩).2.1.1 w = fgW.1.1 w := by
                  cases hres; rfl
                exact congrArg Subtype.val hpair,
              fun w => by
                have hpair : (restrictW ⟨fg, hrange⟩).2.1.2 w = fgW.1.2 w := by
                  cases hres; rfl
                exact congrArg Subtype.val hpair⟩
          invFun := fun ⟨fg, hrange, hf_eq, hg_eq⟩ =>
            ⟨⟨fg, Subtype.ext hrange⟩,
              hres_eq (restrictW ⟨fg, Subtype.ext hrange⟩)
                (LinearMap.ext fun w => Subtype.ext (hf_eq w))
                (LinearMap.ext fun w => Subtype.ext (hg_eq w))⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eFib]
      exact card_lifts_over_image hr0 hrn W.1 W.2 t.1 fgW
    simp_rw [hfib_eq]
    have hinner : ∀ t : Fin (k + 1),
        (∑ _fgW : NilpCommEnd F W.1 t.1,
          if t.1 ≤ r then q ^ (r ^ 2 + r * (k - t.1)) * ∏ i : Fin t.1, (q ^ r - q ^ (i : ℕ)) else 0) =
        if t.1 ≤ r then
          nilpCommCount F k t.1 *
            (q ^ (r ^ 2 + r * (k - t.1)) * ∏ i : Fin t.1, (q ^ r - q ^ (i : ℕ)))
        else 0 := by
      intro t
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      split_ifs
      · congr 1
        rw [← Nat.card_eq_fintype_card]
        exact card_nilpCommEnd_of_finrank (F := F) W.2
      · simp
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      if t ≤ r then
        nilpCommCount F k t *
          (q ^ (r ^ 2 + r * (k - t)) * ∏ i : Fin t, (q ^ r - q ^ (i : ℕ)))
      else 0) (k + 1)]
    -- Both `range (k + 1)` (filtered by `t ≤ r`) and `range (r + 1)` agree because
    -- `nilpCommCount F k t = 0` for `k < t`!
    have hzero_gt : ∀ t, k < t → nilpCommCount F k t = 0 := by
      intro t ht
      have h0 := nilpNorm_eq_zero_of_lt (F := F) ht
      unfold nilpNorm at h0
      have hpos : (Fintype.card (GL (Fin k) F) : ℝ) ≠ 0 := by
        exact_mod_cast (card_GL_field_pos (F := F) k).ne'
      have hc0 : (nilpCommCount F k t : ℝ) = 0 := (div_eq_zero_iff.mp h0).resolve_right hpos
      exact_mod_cast hc0
    by_cases hkr : k ≤ r
    · trans (∑ t ∈ Finset.range (r + 1), if t ≤ r then nilpCommCount F k t *
          (q ^ (r ^ 2 + r * (k - t)) * ∏ i : Fin t, (q ^ r - q ^ (i : ℕ))) else 0)
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ htN => ?_
        rw [Finset.mem_range] at htN
        have hgt : k < t := by omega
        simp [hzero_gt t hgt]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have htr : t ≤ r := by rw [Finset.mem_range] at ht; omega
        simp [htr]
    · trans (∑ t ∈ Finset.range (r + 1), if t ≤ r then nilpCommCount F k t *
          (q ^ (r ^ 2 + r * (k - t)) * ∏ i : Fin t, (q ^ r - q ^ (i : ℕ))) else 0)
      · symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ htN => ?_
        rw [Finset.mem_range] at htN
        have htr : ¬ t ≤ r := by omega
        simp [htr]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have htr : t ≤ r := by rw [Finset.mem_range] at ht; omega
        simp [htr]
  -- Combine `hpartW`, `hWfib`, `card_subspaces_finrank`, and `card_GL_split` in `ℝ`!
  have htot : nilpCommCount F n r =
      Fintype.card Sub *
        ∑ t ∈ Finset.range (r + 1),
          nilpCommCount F k t *
            (q ^ (r ^ 2 + r * (k - t)) *
              ∏ i : Fin t, (q ^ r - q ^ (i : ℕ))) := by
    rw [hpartW]
    simp_rw [hWfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Cast to `ℝ` and cancel `|GL_n|`, `|GL_r|`, and powers of `q`
  unfold nilpNorm
  rw [htot]
  have hGLn_ne : (Fintype.card (GL (Fin n) F) : ℝ) ≠ 0 := by
    exact_mod_cast (card_GL_field_pos (F := F) n).ne'
  have hGLk_ne : (Fintype.card (GL (Fin k) F) : ℝ) ≠ 0 := by
    exact_mod_cast (card_GL_field_pos (F := F) k).ne'
  have hGLr_ne : (Fintype.card (GL (Fin r) F) : ℝ) ≠ 0 := by
    exact_mod_cast (card_GL_field_pos (F := F) r).ne'
  have hq_ne : (q : ℝ) ≠ 0 := (card_F_pos (F := F)).ne'
  have hsub_nat := card_subspaces_finrank (F := F) (n := n) (k := k) (Nat.sub_le n r)
  have hnk_eq : n - k = r := by omega
  rw [hnk_eq] at hsub_nat
  have hsub_real :
      (Fintype.card Sub : ℝ) / (Fintype.card (GL (Fin n) F) : ℝ) =
        1 / ((q : ℝ) ^ (r * k) * (Fintype.card (GL (Fin k) F) : ℝ) *
          (Fintype.card (GL (Fin r) F) : ℝ)) := by
    have hsub_cast : (Fintype.card Sub : ℝ) *
        ((q : ℝ) ^ (r * k) * (Fintype.card (GL (Fin k) F) : ℝ) *
          (Fintype.card (GL (Fin r) F) : ℝ)) =
        (Fintype.card (GL (Fin n) F) : ℝ) := by
      exact_mod_cast hsub_nat
    have hden_ne : (q : ℝ) ^ (r * k) * (Fintype.card (GL (Fin k) F) : ℝ) *
        (Fintype.card (GL (Fin r) F) : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq_ne) hGLk_ne) hGLr_ne
    rw [div_eq_div_iff hGLn_ne hden_ne, one_mul, hsub_cast]
  push_cast
  rw [mul_div_right_comm, hsub_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htr : t ≤ r := by rw [Finset.mem_range] at ht; omega
  by_cases htk : t ≤ k
  · have hsplit_nat := card_GL_split (F := F) (n := r) (k := t) htr
    have hGLrt_ne : (Fintype.card (GL (Fin (r - t)) F) : ℝ) ≠ 0 := by
      exact_mod_cast (card_GL_field_pos (F := F) (r - t)).ne'
    have hprod_cast :
        (∏ i : Fin t, ((q ^ r - q ^ (i : ℕ) : ℕ) : ℝ)) =
          ∏ i : Fin t, ((q : ℝ) ^ r - (q : ℝ) ^ (i : ℕ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hle : q ^ (i : ℕ) ≤ q ^ r := Nat.pow_le_pow_right Fintype.card_pos (lt_of_lt_of_le i.2 htr).le
      rw [Nat.cast_sub hle]
      push_cast
      rfl
    have hsplit_cast :
        (∏ i : Fin t, ((q : ℝ) ^ r - (q : ℝ) ^ (i : ℕ))) *
            ((q : ℝ) ^ ((r - t) * t) * (Fintype.card (GL (Fin (r - t)) F) : ℝ)) =
          (Fintype.card (GL (Fin r) F) : ℝ) := by
      have hcast :
          ((∏ i : Fin t, (q ^ r - q ^ (i : ℕ)) : ℕ) : ℝ) *
              ((q : ℝ) ^ ((r - t) * t) * (Fintype.card (GL (Fin (r - t)) F) : ℝ)) =
            (Fintype.card (GL (Fin r) F) : ℝ) := by
        exact_mod_cast hsplit_nat
      rw [Nat.cast_prod, hprod_cast] at hcast
      exact hcast
    rw [hprod_cast, ← pow_sq_div_card_GL_eq_qPochInv (F := F) (r - t)]
    -- Now algebra: compare powers of `q`!
    -- LHS exponent: `r^2 + r*(k-t) - r*k - (r-t)*t = (r-t)^2`!
    have hexp : r ^ 2 + r * (k - t) = (r - t) ^ 2 + r * k + (r - t) * t := by
      have h1 : r * (k - t) + r * t = r * k := by
        rw [← Nat.mul_add, Nat.sub_add_cancel htk]
      have h2 : (r - t) ^ 2 + (r - t) * t = (r - t) * r := by
        rw [sq, ← Nat.mul_add, Nat.sub_add_cancel htr]
      have h3 : (r - t) * r + r * t = r ^ 2 := by
        rw [sq, mul_comm r t, ← Nat.add_mul, Nat.sub_add_cancel htr]
      omega
    have hqpow : (q : ℝ) ^ (r ^ 2 + r * (k - t)) =
        (q : ℝ) ^ ((r - t) ^ 2) * (q : ℝ) ^ (r * k) * (q : ℝ) ^ ((r - t) * t) := by
      rw [hexp, pow_add, pow_add]
    rw [hqpow]
    have hsurj_eq : (∏ i : Fin t, ((q : ℝ) ^ r - (q : ℝ) ^ (i : ℕ))) =
        (Fintype.card (GL (Fin r) F) : ℝ) /
          ((q : ℝ) ^ ((r - t) * t) * (Fintype.card (GL (Fin (r - t)) F) : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hq_ne) hGLrt_ne)]
      exact hsplit_cast
    rw [hsurj_eq]
    field_simp [hq_ne, hGLk_ne, hGLr_ne, hGLrt_ne]
    rfl
  · have hgt : k < t := by omega
    have h0 : nilpNorm F k t = 0 := nilpNorm_eq_zero_of_lt (F := F) hgt
    have hc0 : (nilpCommCount F k t : ℝ) = 0 := by
      unfold nilpNorm at h0
      exact (div_eq_zero_iff.mp h0).resolve_right hGLk_ne
    simp [hc0]

/-- **Nilpotent Feit–Fine Identity**: for every finite field `F` and every `n : ℕ`,
`nilpCommTotal F n / |GL_n(F)| = coeff n (∏ k < n, expand (k + 1) (qExpSeries (q⁻¹)))`. -/
theorem nilpCommTotal_div_card_GL (n : ℕ) :
    (nilpCommTotal F n : ℝ) / (Fintype.card (GL (Fin n) F) : ℝ) =
      PowerSeries.coeff n (∏ k ∈ Finset.range n,
        PowerSeries.expand (k + 1) (Nat.succ_ne_zero k)
          (qExpSeries ((Fintype.card F : ℝ)⁻¹))) := by
  rw [nilpCommTotal_eq_sum (F := F) n, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  symm
  exact coeff_prod_expand_qExpSeries_eq_sum ((Fintype.card F : ℝ)⁻¹) (nilpNorm F)
    (nilpNorm_zero_zero (F := F))
    (fun m hm => nilpNorm_zero_of_pos (F := F) hm)
    (fun m r h => nilpNorm_eq_zero_of_lt (F := F) h)
    (fun m r hm hr hrm => nilpNorm_recurrence (F := F) hm hr hrm) n

end NilpotentRecurrence

end WeylTransferFiniteFields.Proofs.FeitFine
