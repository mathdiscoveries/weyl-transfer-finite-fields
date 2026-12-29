/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Forms over finite fields congruent to the identity

Three classification lemmas, each saying that a nondegenerate form over a
finite field has a basis that is orthonormal for it.

* `exists_congr_one_of_isSquare_det` (FO): odd characteristic, symmetric,
  with square determinant.
* `exists_congr_one_of_ringChar_eq_two` (F2): characteristic `2`, symmetric
  and not alternating.
* `exists_herm_congr_one` (FH): `|K| = q ^ 2`, Hermitian for `x ↦ x ^ q`.

All three come from one Gram-Schmidt argument (`Forms.exists_congr_one`) for
the form `B(x, y) = σ(x) ⬝ᵥ G y`, where `σ` is a ring endomorphism with
`σ ∘ σ = id` and `(G.map σ)ᵀ = G`. Each step takes `x` with `B(x, x) ≠ 0` in
the current subspace `W` and passes to `W ∩ x^⊥`, so the result is an
orthogonal basis with nonzero diagonal values `d i`. The last step rescales
basis vector `i` by `c⁻¹` where `σ c * c = d i`.
* (FH) Every nonzero `y` with `y ^ q = y` is a norm `μ ^ q * μ` (the units
  form a cyclic group of order `q ^ 2 - 1`). Anisotropic vectors exist since
  `t + t ^ q` is not identically zero.
* (F2) Every element is a square. If `W ∩ x^⊥` is nonzero and alternating,
  take `h,f` in it with `B(f,h) ≠ 0` and replace `x` by `x + h`. Then
  `x + μ f` is anisotropic in the new complement for `μ = B(x,x) / B(f,h)`.
* (FO) Each step but the last picks `x` with `B(x, x) = 1`, using
  `a s ^ 2 + b t ^ 2 = 1` on two orthogonal anisotropic vectors. So at most one
  diagonal value differs from `1`, and it equals `det G * det S ^ 2`, a square.

The helpers live in `WeylTransferFiniteFields.Proofs.Forms`; only the three
theorems are in `WeylTransferFiniteFields.Proofs`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix

namespace Forms

open Module Submodule

variable {K : Type} [Field K] {n : Type} [Fintype n]

section Form

variable (σ : K →+* K) (G : Matrix n n K)

/-- The form `B(x, y) = σ(x) ⬝ᵥ G y`, semilinear in `x` and linear in `y`. -/
def form (x y : n → K) : K := (fun i => σ (x i)) ⬝ᵥ (G *ᵥ y)

variable {σ G}

theorem form_add_left (x y z : n → K) :
    form σ G (x + y) z = form σ G x z + form σ G y z := by
  simp [form, dotProduct, add_mul, Finset.sum_add_distrib]

theorem form_smul_left (c : K) (x y : n → K) :
    form σ G (c • x) y = σ c * form σ G x y := by
  simp [form, dotProduct, mul_assoc, Finset.mul_sum]

theorem form_add_right (x y z : n → K) :
    form σ G x (y + z) = form σ G x y + form σ G x z := by
  simp [form, mulVec_add, dotProduct_add]

theorem form_smul_right (c : K) (x y : n → K) :
    form σ G x (c • y) = c * form σ G x y := by
  simp [form, mulVec_smul, dotProduct_smul]

theorem form_sub_right (x y z : n → K) :
    form σ G x (y - z) = form σ G x y - form σ G x z := by
  simp [form, mulVec_sub, dotProduct_sub]

theorem form_zero_left (y : n → K) : form σ G 0 y = 0 := by
  simp [form]

variable (σ G) in
/-- `y ↦ B(x, y)` as a linear functional. -/
def formL (x : n → K) : (n → K) →ₗ[K] K where
  toFun := form σ G x
  map_add' := form_add_right x
  map_smul' c y := form_smul_right c x y

theorem formL_apply (x y : n → K) : formL σ G x y = form σ G x y := rfl

theorem mem_ker_formL {x y : n → K} :
    y ∈ LinearMap.ker (formL σ G x) ↔ form σ G x y = 0 := LinearMap.mem_ker

/-- `B(y, x) = σ (B(x, y))` for a Hermitian `G`. -/
theorem form_swap (hσ : ∀ x, σ (σ x) = x) (hG : (G.map σ)ᵀ = G)
    (x y : n → K) : form σ G y x = σ (form σ G x y) := by
  have hG' : ∀ i j, σ (G i j) = G j i := fun i j => by
    simpa using congrFun (congrFun hG j) i
  simp only [form, dotProduct, mulVec, map_sum, map_mul, hσ, hG',
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    ring

/-- The entries of `S^* G S` are the values of `B` on the columns of `S`. -/
theorem congr_apply (S : Matrix n n K) (a b : n) :
    ((S.map σ)ᵀ * G * S) a b = form σ G (fun i => S i a) (fun i => S i b) := by
  simp only [form, mul_apply, dotProduct, mulVec, transpose_apply, map_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable (σ G) in
/-- `B` is nondegenerate on the subspace `W`. -/
def Nondeg (W : Submodule K (n → K)) : Prop :=
  ∀ w ∈ W, (∀ u ∈ W, form σ G u w = 0) → w = 0

theorem nondeg_top [DecidableEq n] (hdet : G.det ≠ 0) : Nondeg σ G ⊤ := by
  intro w _ hw
  refine eq_zero_of_mulVec_eq_zero hdet (funext fun i => ?_)
  have h := hw (Pi.single i 1) mem_top
  simp only [form, dotProduct, Pi.single_apply, apply_ite σ, map_one,
    map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  simpa using h

/-- Splitting off an anisotropic `x ∈ W` keeps the form nondegenerate. -/
theorem nondeg_inf_ker {W : Submodule K (n → K)} (hW : Nondeg σ G W)
    {x : n → K} (hx : x ∈ W) (hxx : form σ G x x ≠ 0) :
    Nondeg σ G (W ⊓ LinearMap.ker (formL σ G x)) := by
  intro w hw hw'
  obtain ⟨hwW, hwx⟩ := mem_inf.1 hw
  rw [mem_ker_formL] at hwx
  refine hW w hwW fun u hu => ?_
  set c := form σ G x u * (form σ G x x)⁻¹
  have hu' : u - c • x ∈ W ⊓ LinearMap.ker (formL σ G x) := by
    refine mem_inf.2 ⟨sub_mem hu (smul_mem _ _ hx), ?_⟩
    rw [mem_ker_formL, form_sub_right, form_smul_right,
      inv_mul_cancel_right₀ hxx, sub_self]
  have h := hw' _ hu'
  have hsplit : u = (u - c • x) + c • x := (sub_add_cancel u _).symm
  rw [hsplit, form_add_left, form_smul_left, h, hwx, mul_zero, add_zero]

/-- If `t + σ t ≠ 0` for some `t`, a nonzero nondegenerate subspace has an
anisotropic vector (polarisation). -/
theorem exists_form_self_ne_zero (hσ : ∀ x, σ (σ x) = x)
    (hG : (G.map σ)ᵀ = G) {t : K} (ht : t + σ t ≠ 0)
    {W : Submodule K (n → K)} (hW : Nondeg σ G W) (hW0 : W ≠ ⊥) :
    ∃ x ∈ W, form σ G x x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  refine hW0 ((Submodule.eq_bot_iff W).2 fun w hw => hW w hw fun u hu => ?_)
  by_contra ha
  set a := form σ G u w
  have h := hcon (u + (t * a⁻¹) • w) (add_mem hu (smul_mem _ _ hw))
  rw [form_add_left, form_add_right, form_add_right, form_smul_left,
    form_smul_left, form_smul_right, form_smul_right, hcon u hu,
    hcon w hw, form_swap hσ hG u w] at h
  apply ht
  have e : t * a⁻¹ * a = t := by field_simp
  rw [← e, map_mul, map_mul, map_inv₀]
  rw [map_mul, map_inv₀] at h
  linear_combination h

end Form

section GramSchmidt

variable {σ : K →+* K} {G : Matrix n n K}

variable (σ G) in
/-- `v` is an orthogonal family in `W` that spans `W`, with nonzero values
`B(v i, v i)`, at most one of which fails `R`. -/
structure OrthFamily (R : K → Prop) (W : Submodule K (n → K)) {k : ℕ}
    (v : Fin k → n → K) : Prop where
  mem : ∀ i, v i ∈ W
  orth : ∀ i j, i ≠ j → form σ G (v i) (v j) = 0
  ne_zero : ∀ i, form σ G (v i) (v i) ≠ 0
  atMostOne : ∀ i j, i ≠ j →
    R (form σ G (v i) (v i)) ∨ R (form σ G (v j) (v j))
  span : W ≤ span K (Set.range v)

/-- Gram-Schmidt: if every nonzero subspace satisfying `P` contains an
anisotropic `x` (whose value satisfies `R` unless `x` spans the subspace)
with `P` holding on `W ∩ x^⊥`, then every `W` with `P W` has an orthogonal
spanning family. -/
theorem exists_orthFamily (hσ : ∀ x, σ (σ x) = x) (hG : (G.map σ)ᵀ = G)
    (P : Submodule K (n → K) → Prop) (R : K → Prop)
    (hstep : ∀ W, P W → W ≠ ⊥ → ∃ x ∈ W, form σ G x x ≠ 0 ∧
      (R (form σ G x x) ∨ W ⊓ LinearMap.ker (formL σ G x) = ⊥) ∧
      P (W ⊓ LinearMap.ker (formL σ G x)))
    (W : Submodule K (n → K)) (hW : P W) :
    ∃ k, ∃ v : Fin k → n → K, OrthFamily σ G R W v := by
  suffices h : ∀ m, ∀ W : Submodule K (n → K), finrank K W = m → P W →
      ∃ k, ∃ v : Fin k → n → K, OrthFamily σ G R W v from h _ W rfl hW
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro W hm hW
  by_cases hW0 : W = ⊥
  · subst hW0
    exact ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, bot_le⟩⟩
  obtain ⟨x, hxW, hxx, hR, hP⟩ := hstep W hW hW0
  set W' := W ⊓ LinearMap.ker (formL σ G x) with hW'
  have hlt : W' < W := by
    refine lt_of_le_of_ne inf_le_left fun h => hxx ?_
    have hx : x ∈ W' := h ▸ hxW
    exact mem_ker_formL.1 (mem_inf.1 hx).2
  obtain ⟨k, v, hv⟩ :=
    ih _ (hm ▸ Submodule.finrank_lt_finrank_of_lt hlt) W' rfl hP
  have hvW : ∀ i, v i ∈ W := fun i => (mem_inf.1 (hv.mem i)).1
  have hxv : ∀ i, form σ G x (v i) = 0 := fun i =>
    mem_ker_formL.1 (mem_inf.1 (hv.mem i)).2
  have hvx : ∀ i, form σ G (v i) x = 0 := fun i => by
    rw [form_swap hσ hG, hxv, map_zero]
  refine ⟨k + 1, Fin.cons x v, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    induction i using Fin.cases with
    | zero => simpa using hxW
    | succ i => simpa using hvW i
  · intro i j hij
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact absurd rfl hij
    · simpa using hxv _
    · simpa using hvx _
    · simpa using hv.orth _ _ fun h => hij (by rw [h])
  · intro i
    induction i using Fin.cases with
    | zero => simpa using hxx
    | succ i => simpa using hv.ne_zero i
  · intro i j hij
    have hlast : ∀ j, R (form σ G x x) := fun j => by
      refine hR.resolve_right fun hbot => hv.ne_zero j ?_
      have hj : v j ∈ W' := hv.mem j
      rw [hbot, mem_bot] at hj
      rw [hj, form_zero_left]
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact absurd rfl hij
    · rename_i j
      exact Or.inl (by simpa using hlast j)
    · rename_i i
      exact Or.inr (by simpa using hlast i)
    · simpa using hv.atMostOne _ _ fun h => hij (by rw [h])
  · intro w hw
    rw [Fin.range_cons, mem_span_insert]
    set c := form σ G x w * (form σ G x x)⁻¹
    refine ⟨c, w - c • x, hv.span (mem_inf.2 ⟨sub_mem hw (smul_mem _ _ hxW),
      ?_⟩), (add_sub_cancel _ _).symm⟩
    rw [mem_ker_formL, form_sub_right, form_smul_right,
      inv_mul_cancel_right₀ hxx, sub_self]

/-- An orthogonal family with nonzero values is linearly independent. -/
theorem linearIndependent_of_orth {k : ℕ} {v : Fin k → n → K}
    (horth : ∀ i j, i ≠ j → form σ G (v i) (v j) = 0)
    (hne : ∀ i, form σ G (v i) (v i) ≠ 0) : LinearIndependent K v := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (formL σ G (v i)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · rw [map_smul, formL_apply, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_right (hne i)
  · intro j _ hji
    rw [map_smul, formL_apply, horth i j (Ne.symm hji), smul_zero]
  · exact fun h => absurd hi h

/-- An orthogonal spanning family of `n → K` gives `S` with `S^* G S`
diagonal. -/
theorem exists_diag [DecidableEq n] (hσ : ∀ x, σ (σ x) = x) (hG : (G.map σ)ᵀ = G)
    {R : K → Prop} {k : ℕ} {v : Fin k → n → K} (hv : OrthFamily σ G R ⊤ v) :
    ∃ S : Matrix n n K, ∃ d : n → K, (S.map σ)ᵀ * G * S = diagonal d ∧
      (∀ i, d i ≠ 0) ∧ (∀ i, σ (d i) = d i) ∧
      (∀ i j, i ≠ j → R (d i) ∨ R (d j)) := by
  have hli := linearIndependent_of_orth hv.orth hv.ne_zero
  have hk : Fintype.card n = k := by
    rw [← Module.finrank_fintype_fun_eq_card K,
      Module.finrank_eq_card_basis (Basis.mk hli hv.span), Fintype.card_fin]
  set e := Fintype.equivFinOfCardEq hk
  refine ⟨Matrix.of fun a b => v (e b) a,
    fun a => form σ G (v (e a)) (v (e a)), ?_, fun a => hv.ne_zero _,
    fun a => ?_, fun a b hab => hv.atMostOne _ _ (e.injective.ne hab)⟩
  · ext a b
    rw [congr_apply, diagonal_apply]
    split_ifs with h
    · subst h
      rfl
    · exact hv.orth _ _ (e.injective.ne h)
  · rw [← form_swap hσ hG]

/-- If `S^* G S = diagonal d` and each `d i` is a nonzero norm `σ c * c`,
rescaling the columns gives a congruence of `G` to `1`. -/
theorem exists_congr_one_of_diag [DecidableEq n] {S : Matrix n n K} {d : n → K}
    (hS : (S.map σ)ᵀ * G * S = diagonal d) (hd : ∀ i, d i ≠ 0)
    (hc : ∀ i, ∃ c, σ c * c = d i) :
    ∃ S' : Matrix n n K, IsUnit S'.det ∧ (S'.map σ)ᵀ * G * S' = 1 := by
  choose c hc using hc
  have hc0 : ∀ i, c i ≠ 0 := fun i h => hd i (by rw [← hc i, h, mul_zero])
  set D : Matrix n n K := diagonal fun i => (c i)⁻¹
  have key : ((S * D).map σ)ᵀ * G * (S * D) = 1 := by
    rw [Matrix.map_mul, transpose_mul, diagonal_map (map_zero σ),
      diagonal_transpose]
    rw [show diagonal (fun i => σ (c i)⁻¹) * (S.map σ)ᵀ * G * (S * D) =
        diagonal (fun i => σ (c i)⁻¹) * ((S.map σ)ᵀ * G * S) * D by
      simp only [Matrix.mul_assoc]]
    rw [hS, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have hci := hc0 i
    have hσc : σ (c i) ≠ 0 := (map_ne_zero σ).2 hci
    rw [← hc i, map_inv₀]
    field_simp
  exact ⟨S * D, isUnit_det_of_left_inverse key, key⟩

/-- The common core of the three classifications. -/
theorem exists_congr_one [DecidableEq n] (hσ : ∀ x, σ (σ x) = x) (hG : (G.map σ)ᵀ = G)
    (P : Submodule K (n → K) → Prop) (R : K → Prop) (hP : P ⊤)
    (hstep : ∀ W, P W → W ≠ ⊥ → ∃ x ∈ W, form σ G x x ≠ 0 ∧
      (R (form σ G x x) ∨ W ⊓ LinearMap.ker (formL σ G x) = ⊥) ∧
      P (W ⊓ LinearMap.ker (formL σ G x)))
    (hnorm : ∀ (S : Matrix n n K) (d : n → K),
      (S.map σ)ᵀ * G * S = diagonal d → (∀ i, d i ≠ 0) →
      (∀ i, σ (d i) = d i) → (∀ i j, i ≠ j → R (d i) ∨ R (d j)) →
      ∀ i, ∃ c, σ c * c = d i) :
    ∃ S : Matrix n n K, IsUnit S.det ∧ (S.map σ)ᵀ * G * S = 1 := by
  obtain ⟨k, v, hv⟩ := exists_orthFamily hσ hG P R hstep ⊤ hP
  obtain ⟨S, d, hS, hd0, hdσ, hdR⟩ := exists_diag hσ hG hv
  exact exists_congr_one_of_diag hS hd0 (hnorm S d hS hd0 hdσ hdR)

end GramSchmidt

section FiniteField

variable {F : Type} [Field F] [Fintype F]

open Polynomial in
/-- In a finite field of odd characteristic, `a s ^ 2 + b t ^ 2 = 1` has a
solution for all nonzero `a`, `b`. -/
theorem exists_mul_sq_add_mul_sq_eq_one (hp : ringChar F ≠ 2) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) : ∃ s t : F, a * s ^ 2 + b * t ^ 2 = 1 := by
  have hf : degree (C a * X ^ 2) = 2 := by
    rw [degree_C_mul_X_pow 2 ha]
    rfl
  have hg : degree (C b * X ^ 2 - C 1) = 2 := by
    rw [degree_sub_C (by rw [degree_C_mul_X_pow 2 hb]; exact zero_lt_two),
      degree_C_mul_X_pow 2 hb]
    rfl
  obtain ⟨s, t, h⟩ := FiniteField.exists_root_sum_quadratic hf hg
    (FiniteField.odd_card_of_char_ne_two hp)
  refine ⟨s, t, ?_⟩
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h
  linear_combination h

variable {q : ℕ}

theorem two_le_of_card_eq_sq (hq : Fintype.card F = q ^ 2) : 2 ≤ q := by
  have h : 1 < q ^ 2 := hq ▸ Fintype.one_lt_card
  by_contra hlt
  have hq1 : q ≤ 1 := by omega
  have : q ^ 2 ≤ 1 := by
    calc q ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hq1 2
      _ = 1 := one_pow 2
  omega

/-- `x ↦ x ^ q` is additive: `q` is a power of the characteristic. -/
theorem add_pow_of_card_eq_sq (hq : Fintype.card F = q ^ 2) (x y : F) :
    (x + y) ^ q = x ^ q + y ^ q := by
  obtain ⟨k, hp, hk⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have hdvd : q ∣ ringChar F ^ (k : ℕ) := by
    rw [← hk, hq]
    exact dvd_pow_self q two_ne_zero
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  exact add_pow_char_pow x y (ringChar F) j

/-- The conjugation `x ↦ x ^ q` of a field with `q ^ 2` elements. -/
def conj (hq : Fintype.card F = q ^ 2) : F →+* F where
  toFun x := x ^ q
  map_one' := one_pow q
  map_mul' x y := mul_pow x y q
  map_zero' := zero_pow (by have := two_le_of_card_eq_sq hq; omega)
  map_add' := add_pow_of_card_eq_sq hq

theorem conj_apply (hq : Fintype.card F = q ^ 2) (x : F) :
    conj hq x = x ^ q := rfl

theorem conj_conj (hq : Fintype.card F = q ^ 2) (x : F) :
    conj hq (conj hq x) = x := by
  rw [conj_apply, conj_apply, ← pow_mul, ← sq, ← hq, FiniteField.pow_card]

/-- The trace `t + t ^ q` is not identically zero: otherwise all `q ^ 2 - 1`
nonzero elements would be roots of `X ^ (q - 1) + 1`. -/
theorem exists_add_pow_ne_zero (hq : Fintype.card F = q ^ 2) :
    ∃ t : F, t + t ^ q ≠ 0 := by
  classical
  have hq2 := two_le_of_card_eq_sq hq
  by_contra hcon
  push Not at hcon
  have hsub : Finset.univ.erase (0 : F) ⊆
      (Polynomial.nthRoots (q - 1) (-1 : F)).toFinset := by
    intro t ht
    have ht0 : t ≠ 0 := Finset.ne_of_mem_erase ht
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]
    apply mul_left_cancel₀ ht0
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    linear_combination hcon t
  have h := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq] at h
  have h' : q ^ 2 ≤ q := by omega
  nlinarith

/-- Every nonzero `c` with `c ^ q = c` is a norm `μ ^ q * μ`: the units form a
cyclic group of order `(q + 1) (q - 1)`, and `c` lies in its subgroup of
order `q - 1`, the image of `μ ↦ μ ^ (q + 1)`. -/
theorem exists_pow_mul_self_eq (hq : Fintype.card F = q ^ 2) {c : F}
    (hc0 : c ≠ 0) (hc : c ^ q = c) : ∃ μ : F, μ ^ q * μ = c := by
  classical
  have hq2 := two_le_of_card_eq_sq hq
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  obtain ⟨k, hk⟩ : Units.mk0 c hc0 ∈ Submonoid.powers g := by
    rw [mem_powers_iff_mem_zpowers]
    exact hg _
  have hord : orderOf g = (q - 1) * (q + 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hq]
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  have hk : g ^ k = Units.mk0 c hc0 := hk
  have hc1 : c ^ (q - 1) = 1 := by
    apply mul_right_cancel₀ hc0
    rw [pow_sub_one_mul (by omega), hc, one_mul]
  have h1 : g ^ (k * (q - 1)) = 1 := by
    rw [pow_mul, hk]
    ext
    simp [hc1]
  obtain ⟨m, rfl⟩ : q + 1 ∣ k := by
    have h := orderOf_dvd_of_pow_eq_one h1
    rw [hord, mul_comm k] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by omega) h
  refine ⟨((g ^ m : Fˣ) : F), ?_⟩
  have hk' := congrArg Units.val hk
  rw [Units.val_mk0] at hk'
  rw [← hk', ← pow_succ, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]

end FiniteField

end Forms

open Forms in
/-- (FO) Over a finite field of odd characteristic, a symmetric matrix with
nonzero square determinant is congruent to the identity. -/
theorem exists_congr_one_of_isSquare_det {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : Type} [Fintype n] [DecidableEq n]
    (hp : ringChar F ≠ 2) (G : Matrix n n F) (hG : Gᵀ = G)
    (hdet0 : G.det ≠ 0) (hdet : IsSquare G.det) :
    ∃ S : Matrix n n F, IsUnit S.det ∧ Sᵀ * G * S = 1 := by
  have hσ : ∀ x : F, RingHom.id F (RingHom.id F x) = x := fun _ => rfl
  have hG' : (G.map (RingHom.id F))ᵀ = G := by simpa using hG
  have htr : (1 : F) + RingHom.id F 1 ≠ 0 := by
    rw [RingHom.id_apply, one_add_one_eq_two]
    exact Ring.two_ne_zero hp
  suffices h : ∃ S : Matrix n n F, IsUnit S.det ∧
      (S.map (RingHom.id F))ᵀ * G * S = 1 by simpa using h
  refine exists_congr_one hσ hG' (Nondeg (RingHom.id F) G) (· = 1)
    (nondeg_top hdet0) ?_ ?_
  · intro W hW hW0
    obtain ⟨x₁, hx₁W, hx₁⟩ := exists_form_self_ne_zero hσ hG' htr hW hW0
    have hW₁ := nondeg_inf_ker hW hx₁W hx₁
    by_cases hb : W ⊓ LinearMap.ker (formL (RingHom.id F) G x₁) = ⊥
    · exact ⟨x₁, hx₁W, hx₁, Or.inr hb, hW₁⟩
    obtain ⟨x₂, hx₂W₁, hx₂⟩ := exists_form_self_ne_zero hσ hG' htr hW₁ hb
    obtain ⟨hx₂W, hx₂k⟩ := Submodule.mem_inf.1 hx₂W₁
    have h12 := mem_ker_formL.1 hx₂k
    have h21 : form (RingHom.id F) G x₂ x₁ = 0 := by
      rw [form_swap hσ hG', h12, map_zero]
    obtain ⟨s, t, hst⟩ := exists_mul_sq_add_mul_sq_eq_one hp hx₁ hx₂
    have hval : form (RingHom.id F) G (s • x₁ + t • x₂) (s • x₁ + t • x₂) =
        1 := by
      simp only [form_add_left, form_add_right, form_smul_left,
        form_smul_right, h12, h21, RingHom.id_apply]
      linear_combination hst
    have hxW : s • x₁ + t • x₂ ∈ W :=
      add_mem (Submodule.smul_mem _ _ hx₁W) (Submodule.smul_mem _ _ hx₂W)
    have hne : form (RingHom.id F) G (s • x₁ + t • x₂) (s • x₁ + t • x₂) ≠
        0 := by
      rw [hval]
      exact one_ne_zero
    exact ⟨_, hxW, hne, Or.inl hval, nondeg_inf_ker hW hxW hne⟩
  · intro S d hS hd0 _ hdR i
    by_cases hi : d i = 1
    · exact ⟨1, by simp [hi]⟩
    have hj : ∀ j, j ≠ i → d j = 1 := fun j hji =>
      (hdR j i hji).resolve_right hi
    have hprod : ∏ j, d j = d i :=
      Finset.prod_eq_single i (fun j _ hji => hj j hji) (by simp)
    have hdet' := congrArg Matrix.det hS
    simp only [RingHom.coe_id, Matrix.map_id, det_mul, det_transpose,
      det_diagonal, hprod] at hdet'
    obtain ⟨r, hr⟩ := hdet
    exact ⟨S.det * r, by rw [RingHom.id_apply, ← hdet', hr]; ring⟩

open Forms in
/-- (F2) Over a finite field of characteristic 2, a nonalternating
nondegenerate symmetric matrix is congruent to the identity. -/
theorem exists_congr_one_of_ringChar_eq_two {F : Type} [Field F] [Fintype F]
    [DecidableEq F] {n : Type} [Fintype n] [DecidableEq n]
    (hp : ringChar F = 2) (G : Matrix n n F) (hG : Gᵀ = G)
    (hdet0 : G.det ≠ 0) (hna : ∃ x : n → F, x ⬝ᵥ (G *ᵥ x) ≠ 0) :
    ∃ S : Matrix n n F, IsUnit S.det ∧ Sᵀ * G * S = 1 := by
  have hσ : ∀ x : F, RingHom.id F (RingHom.id F x) = x := fun _ => rfl
  have hG' : (G.map (RingHom.id F))ᵀ = G := by simpa using hG
  have h2 : (2 : F) = 0 := by
    have : CharP F 2 := ringChar.of_eq hp
    exact_mod_cast CharP.cast_eq_zero F 2
  have swap : ∀ x y : n → F,
      form (RingHom.id F) G y x = form (RingHom.id F) G x y :=
    form_swap hσ hG'
  obtain ⟨x₀, hx₀⟩ := hna
  suffices h : ∃ S : Matrix n n F, IsUnit S.det ∧
      (S.map (RingHom.id F))ᵀ * G * S = 1 by simpa using h
  refine exists_congr_one hσ hG'
    (fun W => Nondeg (RingHom.id F) G W ∧
      (W = ⊥ ∨ ∃ x ∈ W, form (RingHom.id F) G x x ≠ 0))
    (fun _ => True) ⟨nondeg_top hdet0, Or.inr ⟨x₀, Submodule.mem_top, hx₀⟩⟩
    ?_ ?_
  · rintro W ⟨hW, hW'⟩ hW0
    obtain ⟨x, hxW, hxx⟩ := hW'.resolve_left hW0
    have hW₁ := nondeg_inf_ker hW hxW hxx
    by_cases hgood : W ⊓ LinearMap.ker (formL (RingHom.id F) G x) = ⊥ ∨
        ∃ y ∈ W ⊓ LinearMap.ker (formL (RingHom.id F) G x),
          form (RingHom.id F) G y y ≠ 0
    · exact ⟨x, hxW, hxx, Or.inl trivial, hW₁, hgood⟩
    -- The complement of `x` is alternating: use a hyperbolic pair in it.
    push Not at hgood
    obtain ⟨hne, halt⟩ := hgood
    obtain ⟨h, hh, hh0⟩ := (Submodule.ne_bot_iff _).1 hne
    obtain ⟨f, hf, hfh⟩ : ∃ f ∈ W ⊓ LinearMap.ker (formL (RingHom.id F) G x),
        form (RingHom.id F) G f h ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hh0 (hW₁ h hh hcon)
    obtain ⟨hhW, hhx⟩ := Submodule.mem_inf.1 hh
    obtain ⟨hfW, hfx⟩ := Submodule.mem_inf.1 hf
    rw [mem_ker_formL] at hhx hfx
    have hhh := halt h hh
    have hff := halt f hf
    have hhx' : form (RingHom.id F) G h x = 0 := by rw [swap, hhx]
    have hfx' : form (RingHom.id F) G f x = 0 := by rw [swap, hfx]
    have hhf : form (RingHom.id F) G h f = form (RingHom.id F) G f h := swap _ _
    set a := form (RingHom.id F) G x x
    set b := form (RingHom.id F) G f h
    have hμ : a * b⁻¹ * b = a := inv_mul_cancel_right₀ hfh a
    have hx'W : x + h ∈ W := add_mem hxW hhW
    have hval : form (RingHom.id F) G (x + h) (x + h) = a := by
      simp only [form_add_left, form_add_right, hhx, hhx', hhh]
      ring
    have hyW : x + (a * b⁻¹) • f ∈ W := add_mem hxW (Submodule.smul_mem _ _ hfW)
    have hxy : form (RingHom.id F) G (x + h) (x + (a * b⁻¹) • f) = 0 := by
      simp only [form_add_left, form_add_right, form_smul_right, hfx, hhx',
        hhf]
      linear_combination hμ + a * h2
    have hyy : form (RingHom.id F) G (x + (a * b⁻¹) • f)
        (x + (a * b⁻¹) • f) = a := by
      simp only [form_add_left, form_add_right, form_smul_left,
        form_smul_right, hfx, hfx', hff, RingHom.id_apply]
      ring
    have hne' : form (RingHom.id F) G (x + h) (x + h) ≠ 0 := by
      rw [hval]
      exact hxx
    exact ⟨x + h, hx'W, hne', Or.inl trivial, nondeg_inf_ker hW hx'W hne',
      Or.inr ⟨_, Submodule.mem_inf.2 ⟨hyW, mem_ker_formL.2 hxy⟩,
        by rw [hyy]; exact hxx⟩⟩
  · intro S d _ _ _ _ i
    obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two hp (d i)
    exact ⟨r, hr.symm⟩

open Forms in
/-- (FH) Over a field with `q ^ 2` elements, with conjugation `x ↦ x ^ q`, a
nondegenerate Hermitian matrix is congruent to the identity. -/
theorem exists_herm_congr_one {K : Type} [Field K] [Fintype K]
    [DecidableEq K] {n : Type} [Fintype n] [DecidableEq n] (q : ℕ)
    (hq : Fintype.card K = q ^ 2) (G : Matrix n n K)
    (hG : (G.map (fun x => x ^ q))ᵀ = G) (hdet0 : G.det ≠ 0) :
    ∃ S : Matrix n n K, IsUnit S.det ∧ (S.map (fun x => x ^ q))ᵀ * G * S = 1 := by
  have hfun : (fun x : K => x ^ q) = ⇑(conj hq) :=
    funext fun x => (conj_apply hq x).symm
  rw [hfun] at hG ⊢
  have hσ := conj_conj hq
  obtain ⟨t, ht⟩ := exists_add_pow_ne_zero hq
  rw [← conj_apply hq t] at ht
  refine exists_congr_one hσ hG (Nondeg (conj hq) G) (fun _ => True)
    (nondeg_top hdet0) ?_ ?_
  · intro W hW hW0
    obtain ⟨x, hxW, hxx⟩ := exists_form_self_ne_zero hσ hG ht hW hW0
    exact ⟨x, hxW, hxx, Or.inl trivial, nondeg_inf_ker hW hxW hxx⟩
  · intro S d _ hd0 hdσ _ i
    have hdi := hdσ i
    rw [conj_apply] at hdi
    obtain ⟨μ, hμ⟩ := exists_pow_mul_self_eq hq (hd0 i) hdi
    exact ⟨μ, by rw [conj_apply]; exact hμ⟩

end WeylTransferFiniteFields.Proofs
