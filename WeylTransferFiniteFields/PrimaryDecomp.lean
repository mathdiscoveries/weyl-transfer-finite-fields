/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.HenselTransfer
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Primary decomposition of commuting matrix pairs and finite-field zeta product

For any finite field `F` (`|F| = q`) and any `n : ℕ`:

* `IrrLe F n`: finite type of monic irreducible polynomials `P ∈ F[X]` with `P.natDegree ≤ n`;
* `monicPolyEquivExp`: unique factorization bijection between monic polynomials of
  degree `r ≤ n` and exponent maps `e : IrrLe F n → ℕ` with `∑ P, deg(P) * e(P) = r`;
* `coeff_prod_geomFactor_irrLe`: finite-field zeta product up to degree `n`,
  `coeff m (∏ P : IrrLe F n, geomFactor (a ^ deg P) (k * deg P)) = coeff m (geomFactor (q * a) k)`
  for all `m ≤ n` and `k ≥ 1`;
* `commutingCard_div_card_GL_eq_sum_primary`: grouping commuting pairs `(A, B) ∈ M_n(F)^2`
  by `A.charpoly = ∏ P, P ^ e P`, Cayley–Hamilton + coprime CRT gives a canonical
  block-diagonal `∏_P GL_{deg(P)*e(P)}(F)`-torsor transfer.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs.FeitFine

open Matrix Polynomial LinearMap Module Finset

section MonicIrreduciblesAndZeta

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Monic polynomials of exact degree `d` over `F` biject with `Fin d → F`. -/
noncomputable def monicEquivFun (d : ℕ) :
    {f : Polynomial F // f.Monic ∧ f.natDegree = d} ≃ (Fin d → F) where
  toFun f i := f.1.coeff i.val
  invFun c :=
    ⟨X ^ d + ∑ i : Fin d, C (c i) * X ^ i.val, by
      have hdeg_sum : (∑ i : Fin d, C (c i) * X ^ i.val).degree < (d : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ => ?_
        exact (Polynomial.degree_C_mul_X_pow_le i.val (c i)).trans_lt
          (WithBot.coe_lt_coe.mpr i.2)
      have hmon : (X ^ d + ∑ i : Fin d, C (c i) * X ^ i.val : Polynomial F).Monic := by
        rw [add_comm]
        exact (Polynomial.monic_X_pow d).add_of_right (by rwa [Polynomial.degree_X_pow])
      refine ⟨hmon, ?_⟩
      apply Polynomial.natDegree_eq_of_degree_eq_some
      rw [add_comm, Polynomial.degree_add_eq_right_of_degree_lt]
      · exact Polynomial.degree_X_pow d
      · rwa [Polynomial.degree_X_pow]⟩
  left_inv := fun ⟨f, hmon, hdeg⟩ => by
    apply Subtype.ext
    ext k
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul]
    by_cases hk : k < d
    · simp only [show k ≠ d by omega, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro i _ hi; simp [show k ≠ i.val from fun h => hi (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hkd : k = d
      · subst hkd
        have hsum0 : (∑ i : Fin k, f.coeff i.val * if k = i.val then (1 : F) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [show k ≠ i.val by omega]
        rw [hsum0, add_zero]; simp only [↓reduceIte]
        rw [← hdeg]; exact hmon.leadingCoeff.symm
      · have hsum0 : (∑ i : Fin d, f.coeff i.val * if k = i.val then (1 : F) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [show k ≠ i.val by omega]
        rw [hsum0, add_zero]; simp only [hkd, ↓reduceIte]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  right_inv c := by
    ext i
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul]
    simp only [show i.val ≠ d by omega, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [show i.val ≠ j.val from fun h => hj (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h

noncomputable instance instFintypeMonicEq (d : ℕ) :
    Fintype {f : Polynomial F // f.Monic ∧ f.natDegree = d} :=
  Fintype.ofEquiv (Fin d → F) (monicEquivFun F d).symm

omit [DecidableEq F] in
theorem card_monic_natDegree_eq (d : ℕ) :
    Fintype.card {f : Polynomial F // f.Monic ∧ f.natDegree = d} = Fintype.card F ^ d := by
  rw [Fintype.card_congr (monicEquivFun F d), Fintype.card_fun, Fintype.card_fin]

/-- Finite type of monic polynomials of degree `≤ n` over `F`. -/
abbrev MonicPolyLe (n : ℕ) :=
  {f : Polynomial F // f.Monic ∧ f.natDegree ≤ n}

noncomputable instance instFintypeMonicPolyLe (n : ℕ) : Fintype (MonicPolyLe F n) := by
  classical
  let e : MonicPolyLe F n ≃ Σ d : Fin (n + 1), {f : Polynomial F // f.Monic ∧ f.natDegree = d.1} :=
    { toFun := fun ⟨f, hm, hd⟩ => ⟨⟨f.natDegree, by omega⟩, ⟨f, hm, rfl⟩⟩
      invFun := fun ⟨d, ⟨f, hm, hd⟩⟩ => ⟨f, hm, by omega⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨d, hdlt⟩, ⟨f, hm, hd⟩⟩ => by
        dsimp only at hd
        subst hd
        rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Monic irreducible polynomials over `F` of degree `≤ n`. -/
abbrev IrrLe (n : ℕ) :=
  {P : Polynomial F // P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n}

noncomputable instance instFintypeIrrLe (n : ℕ) : Fintype (IrrLe F n) := by
  classical
  let e : IrrLe F n ≃ {f : MonicPolyLe F n // Irreducible f.1} :=
    { toFun := fun ⟨P, hm, hi, hd⟩ => ⟨⟨P, hm, hd⟩, hi⟩
      invFun := fun ⟨⟨P, hm, hd⟩, hi⟩ => ⟨P, hm, hi, hd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Two associated monic polynomials over a field are equal. -/
theorem eq_of_associated_of_monic {F : Type*} [Field F] {p q : Polynomial F}
    (hp : p.Monic) (hq : q.Monic) (h : Associated p q) : p = q := by
  obtain ⟨u, hu⟩ := h
  have hlc : (p * (u : Polynomial F)).leadingCoeff = q.leadingCoeff := congrArg leadingCoeff hu
  rw [Polynomial.leadingCoeff_mul, hp.leadingCoeff, one_mul, hq.leadingCoeff] at hlc
  have hdeg0 : (u : Polynomial F).natDegree = 0 := by
    obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    rw [← hc, Polynomial.natDegree_C]
  have hu1 : (u : Polynomial F) = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    have hc : (u : Polynomial F).coeff 0 = (u : Polynomial F).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg0]
    rw [hc, hlc, map_one]
  rw [hu1, mul_one] at hu
  exact hu

omit [DecidableEq F] in
theorem monic_prod_pow_irr {n : ℕ} (e : IrrLe F n → ℕ) :
    (∏ P : IrrLe F n, P.1 ^ e P).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun P _ => P.2.1.pow (e P)

omit [DecidableEq F] in
theorem natDegree_prod_pow_irr {n : ℕ} (e : IrrLe F n → ℕ) :
    (∏ P : IrrLe F n, P.1 ^ e P).natDegree = ∑ P : IrrLe F n, P.1.natDegree * e P := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun P _ => P.2.1.pow (e P))]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [P.2.1.natDegree_pow, mul_comm]

theorem isCoprime_monic_irr {F : Type*} [Field F] {P Q : Polynomial F}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q)
    (hPQ : P ≠ Q) : IsCoprime P Q := by
  classical
  set d := EuclideanDomain.gcd P Q
  have hdP : d ∣ P := EuclideanDomain.gcd_dvd_left P Q
  have hdQ : d ∣ Q := EuclideanDomain.gcd_dvd_right P Q
  obtain ⟨c, hc⟩ := hdP
  have hdu : IsUnit d := by
    rcases hPi.isUnit_or_isUnit hc with hu | hcU
    · exact hu
    · exfalso
      obtain ⟨u, rfl⟩ := hcU
      have hP_dvd_Q : P ∣ Q := dvd_trans ⟨(u⁻¹ : (Polynomial F)ˣ), by
        rw [hc, mul_assoc, Units.mul_inv, mul_one]⟩ hdQ
      obtain ⟨k, hk⟩ := hP_dvd_Q
      rcases hQi.isUnit_or_isUnit hk with hPu | hku
      · exact hPi.not_isUnit hPu
      · exact hPQ (eq_of_associated_of_monic hPm hQm ⟨hku.unit, hk.symm⟩)
  obtain ⟨u, hu⟩ := hdu
  refine ⟨(u⁻¹ : (Polynomial F)ˣ) * EuclideanDomain.gcdA P Q,
    (u⁻¹ : (Polynomial F)ˣ) * EuclideanDomain.gcdB P Q, ?_⟩
  have hbez : d = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
    EuclideanDomain.gcd_eq_gcd_ab P Q
  calc ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) * EuclideanDomain.gcdA P Q * P +
      ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) * EuclideanDomain.gcdB P Q * Q
      = ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) *
          (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) := by ring
    _ = ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) * d := by rw [← hbez]
    _ = ((u⁻¹ : (Polynomial F)ˣ) : Polynomial F) * (u : Polynomial F) := by rw [hu]
    _ = 1 := Units.inv_mul u

omit [Fintype F] [DecidableEq F] in
theorem isCoprime_irrLe_pow {n : ℕ} {P Q : IrrLe F n} (hPQ : P ≠ Q) (a b : ℕ) :
    IsCoprime (P.1 ^ a) (Q.1 ^ b) :=
  (isCoprime_monic_irr P.2.1 P.2.2.1 Q.2.1 Q.2.2.1 (fun h => hPQ (Subtype.ext h))).pow

/-- Existence of a factorization over `IrrLe F n` for monic polynomials of
degree `r ≤ n`. Uniqueness follows separately from `exp_inj_of_prod_pow_irr`. -/
theorem exists_exp_of_monic_natDegree_le {n : ℕ} :
    ∀ (r : ℕ), r ≤ n → ∀ f : Polynomial F, f.Monic → f.natDegree = r →
      ∃ e : IrrLe F n → ℕ, f = ∏ P : IrrLe F n, P.1 ^ e P := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hrn f hmon hdeg
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · refine ⟨fun _ => 0, ?_⟩
      simp [Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg]
    · have hf_not_unit : ¬ IsUnit f := by
        intro hu
        obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hu
        rw [← hc, Polynomial.natDegree_C] at hdeg
        omega
      have hf_ne : f ≠ 0 := hmon.ne_zero
      obtain ⟨g, hg_irr, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_not_unit hf_ne
      have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_irr.ne_zero
      let P : Polynomial F := C g.leadingCoeff⁻¹ * g
      have hP_mon : P.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hlc_ne]
      have hP_irr : Irreducible P := by
        have hu : IsUnit (C g.leadingCoeff⁻¹ : Polynomial F) :=
          Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
        exact (associated_unit_mul_left g (C g.leadingCoeff⁻¹) hu).symm.irreducible hg_irr
      have hP_dvd : P ∣ f := by
        obtain ⟨q, rfl⟩ := hg_dvd
        exact ⟨C g.leadingCoeff * q, by
          dsimp [P]
          rw [← mul_assoc, mul_comm (C g.leadingCoeff⁻¹ * g), ← mul_assoc, ← map_mul,
            mul_inv_cancel₀ hlc_ne, map_one, one_mul]⟩
      obtain ⟨q, hq⟩ := hP_dvd
      have hq_ne : q ≠ 0 := fun h0 => hf_ne (by rw [hq, h0, mul_zero])
      have hq_mon : q.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [Polynomial.leadingCoeff_mul, hP_mon.leadingCoeff, one_mul, hmon.leadingCoeff] at hlc
        exact hlc.symm
      have hdeg_add : P.natDegree + q.natDegree = r := by
        rw [← hdeg, hq, Polynomial.natDegree_mul hP_mon.ne_zero hq_ne]
      have hP_deg_pos : 0 < P.natDegree := by
        by_contra h0
        have hP0 : P.natDegree = 0 := by omega
        have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_mon hP0
        exact hP_irr.not_isUnit (hP1 ▸ isUnit_one)
      let P_idx : IrrLe F n := ⟨P, hP_mon, hP_irr, by omega⟩
      obtain ⟨e', he'⟩ := ih q.natDegree (by omega) (by omega) q hq_mon rfl
      refine ⟨Function.update e' P_idx (e' P_idx + 1), ?_⟩
      rw [hq, he']
      have hsplit : (∏ Q : IrrLe F n, Q.1 ^ Function.update e' P_idx (e' P_idx + 1) Q) =
          P_idx.1 ^ (e' P_idx + 1) *
            ∏ Q ∈ Finset.univ.erase P_idx, Q.1 ^ e' Q := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P_idx)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun Q hQ => ?_
        have hne : Q ≠ P_idx := (Finset.mem_erase.mp hQ).1
        simp [Function.update_of_ne hne]
      have hsplit' : (∏ Q : IrrLe F n, Q.1 ^ e' Q) =
          P_idx.1 ^ e' P_idx * ∏ Q ∈ Finset.univ.erase P_idx, Q.1 ^ e' Q := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P_idx)]
      rw [hsplit, hsplit', pow_succ', mul_assoc]
      dsimp only [P_idx, P]
      ring

theorem exp_inj_of_prod_pow_irr {n : ℕ} {e₁ e₂ : IrrLe F n → ℕ}
    (h : (∏ P : IrrLe F n, P.1 ^ e₁ P) = ∏ P : IrrLe F n, P.1 ^ e₂ P) : e₁ = e₂ := by
  classical
  funext P₀
  by_contra hne
  have haux : ∀ (a b : IrrLe F n → ℕ),
      (∏ P : IrrLe F n, P.1 ^ a P) = (∏ P : IrrLe F n, P.1 ^ b P) → a P₀ < b P₀ → False := by
    intro a b hab hlt
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ P₀)] at hab
    have hpow : P₀.1 ^ b P₀ = P₀.1 ^ a P₀ * P₀.1 ^ (b P₀ - a P₀) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    rw [hpow, mul_assoc] at hab
    have hcancel := mul_left_cancel₀ (pow_ne_zero (a P₀) P₀.2.1.ne_zero) hab
    have hdvd : P₀.1 ∣ ∏ Q ∈ Finset.univ.erase P₀, Q.1 ^ a Q := by
      rw [hcancel]
      have h1 : P₀.1 ∣ P₀.1 ^ (b P₀ - a P₀) := dvd_pow_self P₀.1 (by omega)
      exact dvd_mul_of_dvd_left h1 _
    have hcop : IsCoprime P₀.1 (∏ Q ∈ Finset.univ.erase P₀, Q.1 ^ a Q) := by
      refine IsCoprime.prod_right fun Q hQ => ?_
      have hPQ : P₀ ≠ Q := (Finset.mem_erase.mp hQ).1.symm
      simpa using isCoprime_irrLe_pow F hPQ 1 (a Q)
    exact P₀.2.2.1.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hdvd)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux e₁ e₂ h hlt
  · exact haux e₂ e₁ h.symm hgt

/-- Unique factorization bijection between monic polynomials of degree `r ≤ n` and
exponent maps `e : IrrLe F n → ℕ` with `∑ P, deg(P) * e(P) = r`. -/
noncomputable def monicPolyEquivExp (n r : ℕ) (hr : r ≤ n) :
    {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = r} ≃
      {f : Polynomial F // f.Monic ∧ f.natDegree = r} :=
  Equiv.ofBijective
    (fun e => ⟨∏ P : IrrLe F n, P.1 ^ e.1 P, monic_prod_pow_irr F e.1,
      (natDegree_prod_pow_irr F e.1).trans e.2⟩)
    ⟨fun e₁ e₂ h => Subtype.ext (exp_inj_of_prod_pow_irr F (congrArg Subtype.val h)),
     fun ⟨f, hmon, hdeg⟩ => by
       obtain ⟨e, he⟩ := exists_exp_of_monic_natDegree_le F r hr f hmon hdeg
       refine ⟨⟨e, ?_⟩, Subtype.ext he.symm⟩
       rw [← natDegree_prod_pow_irr F e, ← he, hdeg]⟩

noncomputable instance instFintypeExpEq (n : ℕ) :
    Fintype {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n} :=
  Fintype.ofEquiv _ (monicPolyEquivExp F n n le_rfl).symm

/-- Coefficient expansion of `∏ i ∈ s, f i` where each `f i` is supported on
multiples of `d i` (`coeff u (f i) = if d i ∣ u then c i (u / d i) else 0`). -/
theorem coeff_prod_of_supported_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (f : ι → PowerSeries ℝ) (c : ι → ℕ → ℝ) (d : ι → ℕ)
    (hd : ∀ i ∈ s, 0 < d i)
    (hf : ∀ i ∈ s, ∀ u, PowerSeries.coeff u (f i) = if d i ∣ u then c i (u / d i) else 0)
    (m : ℕ) :
    PowerSeries.coeff m (∏ i ∈ s, f i) =
      ∑ e ∈ (Fintype.piFinset fun i => if i ∈ s then Finset.range (m + 1) else {0}).filter
          (fun e => ∑ i ∈ s, d i * e i = m),
        ∏ i ∈ s, c i (e i) := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    cases m with
    | zero =>
      simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.sum_empty]
      simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, PowerSeries.coeff_mul]
    have hdx : 0 < d x := hd x (Finset.mem_insert_self x s)
    have hds : ∀ i ∈ s, 0 < d i := fun i hi => hd i (Finset.mem_insert_of_mem hi)
    have hfs : ∀ i ∈ s, ∀ u, PowerSeries.coeff u (f i) = if d i ∣ u then c i (u / d i) else 0 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun u v => PowerSeries.coeff u (f x) * PowerSeries.coeff v (∏ i ∈ s, f i)) m]
    have h1 : ∀ u ∈ Finset.range (m + 1),
        PowerSeries.coeff u (f x) * PowerSeries.coeff (m - u) (∏ i ∈ s, f i) =
        if d x ∣ u then
          c x (u / d x) *
            ∑ e ∈ (Fintype.piFinset fun i => if i ∈ s then Finset.range (m - u + 1) else {0}).filter
                (fun e => ∑ i ∈ s, d i * e i = m - u),
              ∏ i ∈ s, c i (e i)
        else 0 := by
      intro u _
      rw [hf x (Finset.mem_insert_self x s) u]
      split_ifs with hdvd
      · rw [ih hds hfs (m - u)]
      · simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, (ι → ℕ) => c x (p.1 / d x) * ∏ i ∈ s, c i (p.2 i))]
    refine Finset.sum_bij (fun p _ => Function.update p.2 x (p.1 / d x)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_filter,
        Fintype.mem_piFinset] at hp
      rcases hp with ⟨⟨hu_lt, hdvd⟩, ⟨he_pi, he_sum⟩⟩
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hix : i = x
        · subst hix
          simp only [Function.update_self, Finset.mem_insert_self, ↓reduceIte, Finset.mem_range]
          have : p.1 / d i ≤ p.1 := Nat.div_le_self p.1 (d i)
          omega
        · simp only [Function.update_of_ne hix, Finset.mem_insert, hix, false_or]
          have hi := he_pi i
          split_ifs with his
          · simp only [his, ↓reduceIte, Finset.mem_range] at hi ⊢
            omega
          · simpa [his] using hi
      · rw [Finset.sum_insert hx, Function.update_self]
        have hsum_s : (∑ i ∈ s, d i * Function.update p.2 x (p.1 / d x) i) =
            ∑ i ∈ s, d i * p.2 i :=
          Finset.sum_congr rfl fun i hi => by
            rw [Function.update_of_ne (by intro h; subst h; exact hx hi)]
        rw [hsum_s, he_sum, Nat.mul_div_cancel' hdvd]
        omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_filter,
        Fintype.mem_piFinset] at hp₁ hp₂
      have hdiv : p₁.1 / d x = p₂.1 / d x := by
        have := congrFun heq x
        simpa [Function.update_self] using this
      have hp1_eq : p₁.1 = p₂.1 := by
        rw [← Nat.mul_div_cancel' hp₁.1.2, ← Nat.mul_div_cancel' hp₂.1.2, hdiv]
      refine Sigma.ext hp1_eq (heq_of_eq ?_)
      funext i
      by_cases hix : i = x
      · subst hix
        have h1 := hp₁.2.1 i
        have h2 := hp₂.2.1 i
        simp only [hx, ↓reduceIte, Finset.mem_singleton] at h1 h2
        rw [h1, h2]
      · have := congrFun heq i
        simpa [Function.update_of_ne hix] using this
    · intro e he
      rw [Finset.mem_filter, Fintype.mem_piFinset] at he
      rcases he with ⟨he_pi, he_sum⟩
      rw [Finset.sum_insert hx] at he_sum
      let u := d x * e x
      let e' : ι → ℕ := Function.update e x 0
      refine ⟨⟨u, e'⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_filter,
          Fintype.mem_piFinset]
        dsimp only
        have hu_le : u ≤ m := by omega
        refine ⟨⟨by omega, dvd_mul_right (d x) (e x)⟩, ⟨fun i => ?_, ?_⟩⟩
        · by_cases hix : i = x
          · subst hix
            simp [e', hx]
          · simp only [e', Function.update_of_ne hix]
            by_cases his : i ∈ s
            · simp only [his, ↓reduceIte, Finset.mem_range]
              have hle_sum : d i * e i ≤ ∑ j ∈ s, d j * e j :=
                Finset.single_le_sum (f := fun j => d j * e j)
                  (fun _ _ => Nat.zero_le _) his
              have hdi_pos : 1 ≤ d i := hds i his
              have hei_le : e i ≤ d i * e i := Nat.le_mul_of_pos_left (e i) hdi_pos
              omega
            · have hi := he_pi i
              simp only [Finset.mem_insert, hix, his, or_self, ↓reduceIte] at hi
              simpa [his] using hi
        · have hsum_s : (∑ i ∈ s, d i * e' i) = ∑ i ∈ s, d i * e i :=
            Finset.sum_congr rfl fun i hi => by
              have hne : i ≠ x := by intro h; subst h; exact hx hi
              simp [e', Function.update_of_ne hne]
          rw [hsum_s]
          omega
      · funext i
        by_cases hix : i = x
        · subst hix
          simp only [Function.update_self, u]
          exact Nat.mul_div_cancel_left (e i) hdx
        · simp [e', Function.update_of_ne hix]
    · intro p _
      rw [Finset.prod_insert hx, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (by intro h; subst h; exact hx hi)]

/-- **Finite-field zeta identity up to degree `n`**: for every `a : ℝ`, `k ≥ 1`, and `m ≤ n`,
`coeff m (∏ P : IrrLe F n, geomFactor (a ^ P.1.natDegree) (k * P.1.natDegree))`
`= coeff m (geomFactor ((Fintype.card F : ℝ) * a) k)`. -/
theorem coeff_prod_geomFactor_irrLe (a : ℝ) {n k m : ℕ} (hk : 0 < k) (hm : m ≤ n) :
    PowerSeries.coeff m
        (∏ P : IrrLe F n, geomFactor (a ^ P.1.natDegree) (k * P.1.natDegree)) =
      PowerSeries.coeff m (geomFactor ((Fintype.card F : ℝ) * a) k) := by
  classical
  have hd_pos : ∀ P ∈ (Finset.univ : Finset (IrrLe F n)), 0 < k * P.1.natDegree := fun P _ =>
    Nat.mul_pos hk P.2.2.1.natDegree_pos
  have hf_supp : ∀ P ∈ (Finset.univ : Finset (IrrLe F n)), ∀ u,
      PowerSeries.coeff u (geomFactor (a ^ P.1.natDegree) (k * P.1.natDegree)) =
        if k * P.1.natDegree ∣ u then
          (a ^ P.1.natDegree) ^ (u / (k * P.1.natDegree))
        else 0 := fun P hP u => coeff_geomFactor _ (hd_pos P hP) u
  rw [coeff_prod_of_supported_mul Finset.univ _ _ _ hd_pos hf_supp m,
    coeff_geomFactor ((Fintype.card F : ℝ) * a) hk m]
  simp only [Finset.mem_univ, ↓reduceIte]
  split_ifs with hk_dvd
  · obtain ⟨r, rfl⟩ := hk_dvd
    rw [Nat.mul_div_cancel_left r hk]
    have hrn : r ≤ n := by
      have : r ≤ k * r := Nat.le_mul_of_pos_left r hk
      omega
    -- Every `e` in the filtered piFinset satisfies `∑ P, deg(P) * e P = r`
    have hterm : ∀ e ∈ (Fintype.piFinset fun _ : IrrLe F n => Finset.range (k * r + 1)).filter
        (fun e => ∑ P : IrrLe F n, k * P.1.natDegree * e P = k * r),
        (∏ P : IrrLe F n, (a ^ P.1.natDegree) ^ e P) = a ^ r := by
      intro e he
      rw [Finset.mem_filter] at he
      have hsum : ∑ P : IrrLe F n, P.1.natDegree * e P = r := by
        have hmul : k * ∑ P : IrrLe F n, P.1.natDegree * e P = k * r := by
          rw [Finset.mul_sum]
          simpa [mul_assoc] using he.2
        exact mul_left_cancel₀ hk.ne' hmul
      simp_rw [← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum, hsum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    -- Count elements of the filtered piFinset via `monicPolyEquivExp F n r hrn`!
    let S := (Fintype.piFinset fun _ : IrrLe F n => Finset.range (k * r + 1)).filter
      (fun e => ∑ P : IrrLe F n, k * P.1.natDegree * e P = k * r)
    have hcardS : S.card = Fintype.card F ^ r := by
      let _ : Fintype {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = r} :=
        Fintype.ofEquiv _ (monicPolyEquivExp F n r hrn).symm
      rw [← card_monic_natDegree_eq F r, ← Fintype.card_congr (monicPolyEquivExp F n r hrn)]
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨e, he⟩ => ⟨e, by
            rw [Finset.mem_filter] at he
            have hmul : k * ∑ P : IrrLe F n, P.1.natDegree * e P = k * r := by
              rw [Finset.mul_sum]
              simpa [mul_assoc] using he.2
            exact mul_left_cancel₀ hk.ne' hmul⟩
          invFun := fun ⟨e, he⟩ => ⟨e, by
            rw [Finset.mem_filter, Fintype.mem_piFinset]
            refine ⟨fun P => ?_, ?_⟩
            · rw [Finset.mem_range]
              have hle : P.1.natDegree * e P ≤ ∑ Q : IrrLe F n, Q.1.natDegree * e Q :=
                Finset.single_le_sum (f := fun Q : IrrLe F n => Q.1.natDegree * e Q)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ P)
              have hpos : 1 ≤ P.1.natDegree := P.2.2.1.natDegree_pos
              have heP : e P ≤ P.1.natDegree * e P := Nat.le_mul_of_pos_left (e P) hpos
              have hrle : r ≤ k * r := Nat.le_mul_of_pos_left r hk
              omega
            · have : ∑ P : IrrLe F n, k * P.1.natDegree * e P =
                  k * ∑ P : IrrLe F n, P.1.natDegree * e P := by
                rw [Finset.mul_sum]; simp [mul_assoc]
              rw [this, he]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcardS, Nat.cast_pow, mul_pow]
  · refine Finset.sum_eq_zero fun e he => ?_
    exfalso
    rw [Finset.mem_filter] at he
    apply hk_dvd
    refine ⟨∑ P : IrrLe F n, P.1.natDegree * e P, ?_⟩
    rw [← he.2, Finset.mul_sum]
    simp [mul_assoc]

end MonicIrreduciblesAndZeta

section CharpolyAndBlockDecomp

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- If `P` is monic irreducible and `(aeval A P) ^ e = 0` on `Fin m`, then
`A.charpoly = P ^ k` for some `k` with `P.natDegree * k = m`. -/
theorem charpoly_eq_pow_of_aeval_pow_eq_zero {P : Polynomial F} (hP_mon : P.Monic)
    (hP_irr : Irreducible P) {m e : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (hPA : (Polynomial.aeval A P) ^ e = 0) :
    ∃ k : ℕ, A.charpoly = P ^ k ∧ P.natDegree * k = m := by
  classical
  have hcm : A.charpoly.Monic := Matrix.charpoly_monic A
  have hcd : A.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨exp, hexp⟩ := exists_exp_of_monic_natDegree_le F m le_rfl A.charpoly hcm hcd
  -- Show `exp Q = 0` for every `Q ≠ P`
  have hzero : ∀ Q : IrrLe F m, Q.1 ≠ P → exp Q = 0 := by
    intro Q hQP
    by_contra hne
    have hQ_dvd : Q.1 ∣ A.charpoly := by
      rw [hexp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ Q)]
      exact dvd_mul_of_dvd_left (dvd_pow_self Q.1 hne) _
    -- Pass to the field `L = AdjoinRoot Q.1`, where `α = root Q.1` is an eigenvalue of `A.map ι`!
    have : Fact (Irreducible Q.1) := ⟨Q.2.2.1⟩
    let L := AdjoinRoot Q.1
    let ι : F →+* L := AdjoinRoot.of Q.1
    let α : L := AdjoinRoot.root Q.1
    have hroot : (A.map ι).charpoly.eval α = 0 := by
      rw [Matrix.charpoly_map]
      obtain ⟨r, hr⟩ := hQ_dvd
      rw [hr, Polynomial.map_mul, Polynomial.eval_mul]
      have hQα : (Q.1.map ι).eval α = 0 := by
        rw [Polynomial.eval_map]
        exact AdjoinRoot.eval₂_root Q.1
      rw [hQα, zero_mul]
    -- `det (α • 1 - A.map ι) = 0`, so `∃ v ≠ 0, (A.map ι) *ᵥ v = α • v`
    have hdet0 : (Matrix.scalar (Fin m) α - A.map ι).det = 0 := by
      have heval_det : (A.map ι).charpoly.eval α = (Matrix.scalar (Fin m) α - A.map ι).det := by
        change (Polynomial.evalRingHom α) (Matrix.charmatrix (A.map ι)).det = _
        rw [RingHom.map_det]
        congr 1
        ext i j
        simp [RingHom.mapMatrix_apply, Matrix.charmatrix, Matrix.scalar_apply,
          Matrix.diagonal_apply]
        split_ifs <;> simp
      rw [← heval_det, hroot]
    have hex_v : ∃ v : Fin m → L, v ≠ 0 ∧ (A.map ι) *ᵥ v = α • v := by
      have hnot_inj : ¬ Function.Injective (Matrix.scalar (Fin m) α - A.map ι).mulVec := by
        intro hinj
        have hu : IsUnit (Matrix.scalar (Fin m) α - A.map ι).det :=
          (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
        rw [hdet0] at hu
        exact not_isUnit_zero hu
      have hne_bot : LinearMap.ker (Matrix.toLin' (Matrix.scalar (Fin m) α - A.map ι)) ≠ ⊥ := by
        intro hbot
        exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      refine ⟨v, hv_ne, ?_⟩
      have h0 : (Matrix.scalar (Fin m) α - A.map ι) *ᵥ v = 0 := LinearMap.mem_ker.mp hv_ker
      rw [Matrix.sub_mulVec, sub_eq_zero] at h0
      simpa [Matrix.scalar_apply] using h0.symm
    obtain ⟨v, hv_ne, hv_eig⟩ := hex_v
    -- For any `f : Polynomial F`, `(aeval A f).map ι *ᵥ v = (f.eval₂ ι α) • v`
    have heig_poly : ∀ f : Polynomial F,
        (Polynomial.aeval A f).map ι *ᵥ v = (f.eval₂ ι α) • v := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p q ihp ihq =>
        rw [map_add, Matrix.map_add _ (map_add ι), Matrix.add_mulVec, ihp, ihq,
          Polynomial.eval₂_add, add_smul]
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
          Polynomial.eval₂_X]
        have hpow_eig : ∀ j, (A ^ j).map ι *ᵥ v = (α ^ j) • v := by
          intro j
          induction j with
          | zero => simp
          | succ j ihj =>
            rw [pow_succ', Matrix.map_mul, ← Matrix.mulVec_mulVec, ihj, Matrix.mulVec_smul,
              hv_eig, smul_smul, pow_succ', mul_comm]
        rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hpow_eig k]
        have hsc : (algebraMap F (Matrix (Fin m) (Fin m) F) c).map ι =
            Matrix.scalar (Fin m) (ι c) := by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply]
          · simp [Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply, hij]
        rw [hsc, Matrix.mulVec_smul, Matrix.scalar_apply]
        simp [smul_smul, mul_comm]
    have hPe_v := heig_poly (P ^ e)
    rw [map_pow, hPA, Matrix.map_zero _ (map_zero ι), Matrix.zero_mulVec,
      Polynomial.eval₂_pow] at hPe_v
    have hPα_pow : (P.eval₂ ι α) ^ e = 0 := by
      by_contra hne0
      exact hv_ne ((smul_eq_zero.mp hPe_v.symm).resolve_left hne0)
    have hPα : P.eval₂ ι α = 0 := eq_zero_of_pow_eq_zero hPα_pow
    -- Therefore `Q.1 ∣ P`!
    have hQ_dvd_P : Q.1 ∣ P := by
      have hmk : AdjoinRoot.mk Q.1 P = 0 := by
        rw [← AdjoinRoot.aeval_eq]
        exact hPα
      exact (AdjoinRoot.mk_eq_zero).mp hmk
    obtain ⟨u, hu⟩ := hQ_dvd_P
    rcases hP_irr.isUnit_or_isUnit hu with hQu | huU
    · exact Q.2.2.1.not_isUnit hQu
    · exact hQP (eq_of_associated_of_monic Q.2.1 hP_mon ⟨huU.unit, hu.symm⟩)
  -- Now `A.charpoly = P ^ k`!
  by_cases hPdeg : P.natDegree ≤ m
  · let P_idx : IrrLe F m := ⟨P, hP_mon, hP_irr, hPdeg⟩
    refine ⟨exp P_idx, ?_, ?_⟩
    · rw [hexp, Finset.prod_eq_single P_idx]
      · intro Q _ hQ
        rw [hzero Q (fun h => hQ (Subtype.ext h)), pow_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [← hcd, hexp, natDegree_prod_pow_irr]
      rw [Finset.sum_eq_single P_idx]
      · intro Q _ hQ
        rw [hzero Q (fun h => hQ (Subtype.ext h)), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  · -- If `P.natDegree > m`, then `exp Q = 0` for ALL `Q : IrrLe F m`, so `A.charpoly = 1`, `m = 0`!
    refine ⟨0, ?_, ?_⟩
    · rw [hexp, pow_zero]
      refine Finset.prod_eq_one fun Q _ => ?_
      rw [hzero Q (fun h => hPdeg (h ▸ Q.2.2.2)), pow_zero]
    · rw [← hcd, hexp, natDegree_prod_pow_irr, mul_zero]
      symm
      refine Finset.sum_eq_zero fun Q _ => ?_
      rw [hzero Q (fun h => hPdeg (h ▸ Q.2.2.2)), mul_zero]

/-- Block-diagonal matrix on `Σ i : ι, Fin (d i)`. -/
def blkMatrix {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (M : ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) F) :
    Matrix (Σ i : ι, Fin (d i)) (Σ i : ι, Fin (d i)) F :=
  fun ⟨i, a⟩ ⟨j, b⟩ => if h : i = j then M i a (h ▸ b) else 0

omit [Fintype F] [DecidableEq F] in
theorem blkMatrix_one {ι : Type*} [DecidableEq ι] {d : ι → ℕ} :
    blkMatrix (F := F) (fun i : ι => (1 : Matrix (Fin (d i)) (Fin (d i)) F)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  unfold blkMatrix
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · simp [hij]

omit [Fintype F] [DecidableEq F] in
theorem blkMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (M N : ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) F) :
    blkMatrix M * blkMatrix N = blkMatrix (fun i => M i * N i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_sigma, blkMatrix]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  · intro k _ hki
    refine Finset.sum_eq_zero fun c _ => ?_
    have hik : i ≠ k := hki.symm
    simp [hik]
  · intro h; exact absurd (Finset.mem_univ _) h

omit [Fintype F] [DecidableEq F] in
theorem blkMatrix_add {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (M N : ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) F) :
    blkMatrix M + blkMatrix N = blkMatrix (fun i => M i + N i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, blkMatrix]
  split_ifs <;> simp

omit [Fintype F] [DecidableEq F] in
theorem blkMatrix_zero {ι : Type*} [DecidableEq ι] {d : ι → ℕ} :
    blkMatrix (F := F) (fun i : ι => (0 : Matrix (Fin (d i)) (Fin (d i)) F)) = 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [blkMatrix]

omit [Fintype F] [DecidableEq F] in
theorem blkMatrix_injective {ι : Type*} [DecidableEq ι] {d : ι → ℕ} :
    Function.Injective (blkMatrix (F := F) (ι := ι) (d := d)) := by
  intro M N h
  funext i
  ext a b
  have := congrFun (congrFun h ⟨i, a⟩) ⟨i, b⟩
  simpa [blkMatrix] using this

omit [Fintype F] [DecidableEq F] in
theorem blkMatrix_aeval {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (M : ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) F) (f : Polynomial F) :
    Polynomial.aeval (blkMatrix M) f = blkMatrix (fun i => Polynomial.aeval (M i) f) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq, blkMatrix_add]
    congr 1; funext i; rw [map_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have hpow : blkMatrix M ^ k = blkMatrix (fun i => M i ^ k) := by
      induction k with
      | zero => exact blkMatrix_one.symm
      | succ k ihk => rw [pow_succ, ihk, blkMatrix_mul]; rfl
    have hsc : algebraMap F (Matrix (Σ i : ι, Fin (d i)) (Σ i : ι, Fin (d i)) F) c =
        blkMatrix (fun i => algebraMap F (Matrix (Fin (d i)) (Fin (d i)) F) c) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      by_cases hij : i = j
      · subst hij
        by_cases hab : a = b
        · subst hab; simp [blkMatrix, Algebra.algebraMap_eq_smul_one]
        · simp [blkMatrix, Algebra.algebraMap_eq_smul_one, hab]
      · simp [blkMatrix, Algebra.algebraMap_eq_smul_one, hij]
    rw [hpow, hsc, blkMatrix_mul]
    congr 1; funext i
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]

omit [Fintype F] [DecidableEq F] in
/-- Characteristic polynomial of a block-diagonal matrix is the product of block charpolys. -/
theorem charpoly_blkMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (M : ∀ i : ι, Matrix (Fin (d i)) (Fin (d i)) F) :
    (blkMatrix M).charpoly = ∏ i : ι, (M i).charpoly := by
  -- Prove for any `s : Finset ι` by induction using `charpoly_reindex` + `charpoly_fromBlocks_zero₁₂`
  have hsub : ∀ s : Finset ι,
      (blkMatrix (fun i : {i // i ∈ s} => M i.1)).charpoly = ∏ i ∈ s, (M i).charpoly := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      have : IsEmpty (Σ i : {i // i ∈ (∅ : Finset ι)}, Fin (d i.1)) :=
        ⟨fun ⟨⟨_, h⟩, _⟩ => Finset.notMem_empty _ h⟩
      rw [Matrix.charpoly, Matrix.det_isEmpty]
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, ← ih]
      let e : (Σ i : {i // i ∈ insert x s}, Fin (d i.1)) ≃
          (Fin (d x) ⊕ Σ i : {i // i ∈ s}, Fin (d i.1)) :=
        { toFun := fun ⟨⟨i, hi⟩, a⟩ =>
            if hix : i = x then Sum.inl (hix ▸ a)
            else Sum.inr ⟨⟨i, (Finset.mem_insert.mp hi).resolve_left hix⟩, a⟩
          invFun := fun
            | Sum.inl a => ⟨⟨x, Finset.mem_insert_self x s⟩, a⟩
            | Sum.inr ⟨⟨i, hi⟩, a⟩ => ⟨⟨i, Finset.mem_insert_of_mem hi⟩, a⟩
          left_inv := fun ⟨⟨i, hi⟩, a⟩ => by
            by_cases hix : i = x
            · subst hix; simp
            · simp [hix]
          right_inv := fun
            | Sum.inl a => by simp
            | Sum.inr ⟨⟨i, hi⟩, a⟩ => by
              have hix : i ≠ x := fun h => hx (h ▸ hi)
              simp [hix] }
      have hre : Matrix.reindex e e (blkMatrix (fun i : {i // i ∈ insert x s} => M i.1)) =
          Matrix.fromBlocks (M x) 0 0 (blkMatrix (fun i : {i // i ∈ s} => M i.1)) := by
        ext p q
        cases p with
        | inl a =>
          cases q with
          | inl b => simp [Matrix.reindex_apply, e, blkMatrix]
          | inr q =>
            have hne : x ≠ q.1.1 := fun h => hx (h ▸ q.1.2)
            simp [Matrix.reindex_apply, e, blkMatrix, hne]
        | inr p =>
          cases q with
          | inl b =>
            have hne : p.1.1 ≠ x := fun h => hx (h ▸ p.1.2)
            simp [Matrix.reindex_apply, e, blkMatrix, hne]
          | inr q =>
            rcases p with ⟨⟨i, hi⟩, a⟩
            rcases q with ⟨⟨j, hj⟩, b⟩
            simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
              e, Equiv.coe_fn_symm_mk, blkMatrix]
            by_cases hij : i = j
            · subst hij
              simp
            · have h1 : (⟨i, Finset.mem_insert_of_mem hi⟩ : {k // k ∈ insert x s}) ≠
                  ⟨j, Finset.mem_insert_of_mem hj⟩ := fun h => hij (congrArg Subtype.val h)
              have h2 : (⟨i, hi⟩ : {k // k ∈ s}) ≠ ⟨j, hj⟩ :=
                fun h => hij (congrArg Subtype.val h)
              simp [h1, h2]
      rw [← Matrix.charpoly_reindex e, hre, Matrix.charpoly_fromBlocks_zero₁₂]
  have htop := hsub Finset.univ
  let eTop : (Σ i : {i // i ∈ (Finset.univ : Finset ι)}, Fin (d i.1)) ≃ Σ i : ι, Fin (d i) :=
    { toFun := fun ⟨i, a⟩ => ⟨i.1, a⟩
      invFun := fun ⟨i, a⟩ => ⟨⟨i, Finset.mem_univ i⟩, a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hre : Matrix.reindex eTop eTop (blkMatrix (fun i : {i // i ∈ (Finset.univ : Finset ι)} => M i.1)) =
      blkMatrix M := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, eTop, Equiv.coe_fn_symm_mk, blkMatrix]
    by_cases hij : i = j
    · subst hij; simp
    · have : (⟨i, Finset.mem_univ i⟩ : {k // k ∈ Finset.univ}) ≠ ⟨j, Finset.mem_univ j⟩ :=
        fun h => hij (congrArg Subtype.val h)
      simp [hij, this]
  rw [← hre, Matrix.charpoly_reindex eTop, htop]

omit [Fintype F] [DecidableEq F] in
/-- Clean CRT existence for any vector killed by `aeval A (∏ i ∈ s, g i)`. -/
theorem coprime_ker_exists {α ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (A : Matrix ι ι F) (s : Finset α) (g : α → Polynomial F)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (g i) (g j)) :
    ∀ v : ι → F, Polynomial.aeval A (∏ i ∈ s, g i) *ᵥ v = 0 →
      ∃ w : α → (ι → F),
        (∀ i ∈ s, Polynomial.aeval A (g i) *ᵥ w i = 0) ∧
        v = ∑ i ∈ s, w i := by
  induction s using Finset.induction_on with
  | empty =>
    intro v hv
    rw [Finset.prod_empty, map_one, Matrix.one_mulVec] at hv
    exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by rw [Finset.sum_empty, hv]⟩
  | insert a s ha ih =>
    intro v hv
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (g i) (g j) :=
      fun i hi j hj => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    have hcop_as : IsCoprime (g a) (∏ i ∈ s, g i) :=
      IsCoprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (by intro h; subst h; exact ha hi)
    obtain ⟨u, r, hur⟩ := hcop_as
    let va := Polynomial.aeval A (r * ∏ i ∈ s, g i) *ᵥ v
    let vs := Polynomial.aeval A (u * g a) *ᵥ v
    have hv_split : v = va + vs := by
      have h1 : Polynomial.aeval A (u * g a + r * ∏ i ∈ s, g i) = 1 := by
        rw [hur, map_one]
      have h2 := congrArg (· *ᵥ v) h1
      rw [map_add, Matrix.add_mulVec, Matrix.one_mulVec, add_comm] at h2
      exact h2.symm
    have hva_ker : Polynomial.aeval A (g a) *ᵥ va = 0 := by
      dsimp [va]
      rw [Matrix.mulVec_mulVec, ← map_mul]
      have hre : g a * (r * ∏ i ∈ s, g i) = r * ∏ i ∈ insert a s, g i := by
        rw [Finset.prod_insert ha]; ring
      rw [hre, map_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have hvs_ker : Polynomial.aeval A (∏ i ∈ s, g i) *ᵥ vs = 0 := by
      dsimp [vs]
      rw [Matrix.mulVec_mulVec, ← map_mul]
      have hre : (∏ i ∈ s, g i) * (u * g a) = u * ∏ i ∈ insert a s, g i := by
        rw [Finset.prod_insert ha]; ring
      rw [hre, map_mul, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    obtain ⟨ws, hws_ker, hws_sum⟩ := ih hcop_s vs hvs_ker
    refine ⟨Function.update ws a va, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa [Function.update_self] using hva_ker
      · have hne : i ≠ a := by intro h; subst h; exact ha his
        simpa [Function.update_of_ne hne] using hws_ker i his
    · rw [Finset.sum_insert ha, Function.update_self, hv_split, hws_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := by intro h; subst h; exact ha hi
      rw [Function.update_of_ne hne]

omit [Fintype F] [DecidableEq F] in
/-- Coprime CRT kernel decomposition: if `aeval A (∏ i ∈ s, g i) = 0` for pairwise coprime
polynomials `g i` on `s`, then `V = ⨁ i ∈ s, ker (toLin' (aeval A (g i)))`. -/
theorem coprime_ker_directSum {α ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (A : Matrix ι ι F) (s : Finset α) (g : α → Polynomial F)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (g i) (g j))
    (hprod : Polynomial.aeval A (∏ i ∈ s, g i) = 0) :
    (∀ v : ι → F, ∃ w : α → (ι → F),
      (∀ i ∈ s, Polynomial.aeval A (g i) *ᵥ w i = 0) ∧
      v = ∑ i ∈ s, w i) ∧
    (∀ w : α → (ι → F),
      (∀ i ∈ s, Polynomial.aeval A (g i) *ᵥ w i = 0) →
      (∑ i ∈ s, w i = 0) → ∀ i ∈ s, w i = 0) := by
  refine ⟨fun v => coprime_ker_exists A s g hcop v (by rw [hprod, Matrix.zero_mulVec]), ?_⟩
  intro w hw hsum i hi
  have hcop_i : IsCoprime (g i) (∏ j ∈ s.erase i, g j) :=
    IsCoprime.prod_right fun j hj =>
      hcop i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  obtain ⟨u, r, hur⟩ := hcop_i
  have h1 : Polynomial.aeval A (u * g i + r * ∏ j ∈ s.erase i, g j) = 1 := by
    rw [hur, map_one]
  have hwi : w i = Polynomial.aeval A (r * ∏ j ∈ s.erase i, g j) *ᵥ w i := by
    have h2 := congrArg (· *ᵥ w i) h1
    rw [map_add, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hw i hi, Matrix.mulVec_zero,
      zero_add, Matrix.one_mulVec] at h2
    exact h2.symm
  have hkill : ∀ j ∈ s.erase i,
      Polynomial.aeval A (r * ∏ k ∈ s.erase i, g k) *ᵥ w j = 0 := by
    intro j hj
    have hre : r * ∏ k ∈ s.erase i, g k = (r * ∏ k ∈ (s.erase i).erase j, g k) * g j := by
      rw [← Finset.mul_prod_erase (s.erase i) g hj]; ring
    rw [hre, map_mul, ← Matrix.mulVec_mulVec, hw j (Finset.mem_of_mem_erase hj),
      Matrix.mulVec_zero]
  have hsum_zero : Polynomial.aeval A (r * ∏ k ∈ s.erase i, g k) *ᵥ (∑ j ∈ s, w j) = 0 := by
    rw [hsum, Matrix.mulVec_zero]
  rw [Matrix.mulVec_sum, ← Finset.add_sum_erase s _ hi] at hsum_zero
  have hrest : (∑ j ∈ s.erase i, Polynomial.aeval A (r * ∏ k ∈ s.erase i, g k) *ᵥ w j) = 0 :=
    Finset.sum_eq_zero hkill
  rw [hrest, add_zero] at hsum_zero
  rw [hwi, hsum_zero]

omit [Fintype F] [DecidableEq F] in
private lemma matrix_eq_conj_reindex_of_linEquiv {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (eAll : (ι₁ → F) ≃ₗ[F] (ι₂ → F)) (eIdx : ι₁ ≃ ι₂)
    (X : Matrix ι₂ ι₂ F) (Y : Matrix ι₁ ι₁ F)
    (hXY : ∀ v : ι₁ → F, Matrix.toLin' X (eAll v) = eAll (Matrix.toLin' Y v)) :
    let gLin : (ι₂ → F) ≃ₗ[F] (ι₂ → F) := (LinearEquiv.funCongrLeft F F eIdx).trans eAll
    let gM : Matrix ι₂ ι₂ F := Matrix.toLin'.symm gLin.toLinearMap
    let gMinv : Matrix ι₂ ι₂ F := Matrix.toLin'.symm gLin.symm.toLinearMap
    gM * Matrix.reindex eIdx eIdx Y * gMinv = X := by
  intro gLin gM gMinv
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro v
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.comp_apply]
  have hgM_app : ∀ u, Matrix.toLin' gM u = gLin u := fun u => by simp [gM]
  have hgMinv_app : ∀ u, Matrix.toLin' gMinv u = gLin.symm u := fun u => by simp [gMinv]
  rw [hgM_app, hgMinv_app]
  have hlin_re : ∀ w : ι₂ → F,
      Matrix.toLin' (Matrix.reindex eIdx eIdx Y) w ∘ eIdx = Matrix.toLin' Y (w ∘ eIdx) := by
    intro w
    ext p
    simp only [Function.comp_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    calc ∑ q : ι₂, Y p (eIdx.symm q) * w q
        = ∑ r : ι₁, Y p (eIdx.symm (eIdx r)) * w (eIdx r) := (Equiv.sum_comp eIdx _).symm
      _ = ∑ r : ι₁, Y p r * w (eIdx r) := by simp
  have hsymm_app : gLin.symm v = eAll.symm v ∘ eIdx.symm := rfl
  have hto_app : ∀ w : ι₂ → F, gLin w = eAll (w ∘ eIdx) := fun _ => rfl
  rw [hsymm_app, hto_app, hlin_re]
  have hcomp : (eAll.symm v ∘ eIdx.symm) ∘ eIdx = eAll.symm v := by ext p; simp
  rw [hcomp, ← hXY (eAll.symm v), eAll.apply_symm_apply]

private abbrev PrimaryIdx (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n}) :=
  Σ P : IrrLe F n, Fin (P.1.natDegree * e.1 P)

private abbrev PrimaryTarget (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n}) :=
  {AB : Matrix (PrimaryIdx F n e) (PrimaryIdx F n e) F ×
      Matrix (PrimaryIdx F n e) (PrimaryIdx F n e) F //
    AB.1 * AB.2 = AB.2 * AB.1 ∧ AB.1.charpoly = ∏ P : IrrLe F n, P.1 ^ e.1 P}

private abbrev PrimaryTup (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n}) :=
  ∀ P : IrrLe F n, PrimCommSet F P.1 (e.1 P)

private abbrev PrimaryGProd (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n}) :=
  ∀ P : IrrLe F n, GL (Fin (P.1.natDegree * e.1 P)) F

private noncomputable def primaryBlkGL (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n}) :
    PrimaryGProd F n e →* GL (PrimaryIdx F n e) F := by
  classical
  exact
    { toFun := fun h =>
        ⟨blkMatrix (fun P => (h P).val), blkMatrix (fun P => (h P)⁻¹.val),
          by rw [blkMatrix_mul]; simp [blkMatrix_one],
          by rw [blkMatrix_mul]; simp [blkMatrix_one]⟩
      map_one' := by apply Units.ext; exact blkMatrix_one
      map_mul' := fun h₁ h₂ => by
        apply Units.ext
        change blkMatrix (fun P => (h₁ P).val * (h₂ P).val) =
          blkMatrix (fun P => (h₁ P).val) * blkMatrix (fun P => (h₂ P).val)
        exact (blkMatrix_mul _ _).symm }

private noncomputable def primaryConjMap (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n}) :
    GL (PrimaryIdx F n e) F × PrimaryTup F n e → PrimaryTarget F n e := by
  classical
  exact fun ⟨g, t⟩ =>
    ⟨(g.val * blkMatrix (fun P => (t P).1.1) * g⁻¹.val,
      g.val * blkMatrix (fun P => (t P).1.2) * g⁻¹.val), by
      refine ⟨?_, ?_⟩
      · have hcomm_blk : blkMatrix (fun P => (t P).1.1) * blkMatrix (fun P => (t P).1.2) =
            blkMatrix (fun P => (t P).1.2) * blkMatrix (fun P => (t P).1.1) := by
          rw [blkMatrix_mul, blkMatrix_mul]
          congr 1; funext P; exact (t P).2.1
        rw [gl_conj_mul_conj, gl_conj_mul_conj, hcomm_blk]
      · have hch_conj : (g.val * blkMatrix (fun P => (t P).1.1) * g⁻¹.val).charpoly =
            (blkMatrix (fun P => (t P).1.1)).charpoly := by
          rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        rw [hch_conj, charpoly_blkMatrix]
        refine Finset.prod_congr rfl fun P _ => ?_
        obtain ⟨k, hk_ch, hk_deg⟩ :=
          charpoly_eq_pow_of_aeval_pow_eq_zero P.2.1 P.2.2.1 (t P).1.1 (t P).2.2
        have hk_eq : k = e.1 P := mul_left_cancel₀ P.2.2.1.natDegree_pos.ne' hk_deg
        rw [hk_ch, hk_eq]⟩

private lemma primary_surj (n : ℕ)
    (e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n}) :
    Function.Surjective (primaryConjMap F n e) := by
  classical
  let d : IrrLe F n → ℕ := fun P => P.1.natDegree * e.1 P
  let ι := PrimaryIdx F n e
  rintro ⟨⟨A, B⟩, hAB, hch⟩
  have hCH : Polynomial.aeval A (∏ P : IrrLe F n, P.1 ^ e.1 P) = 0 := by
    rw [← hch]
    exact Matrix.aeval_self_charpoly A
  let Vsub : IrrLe F n → Submodule F (ι → F) := fun P =>
    LinearMap.ker (Matrix.toLin' (Polynomial.aeval A (P.1 ^ e.1 P)))
  have hcop : ∀ P ∈ (Finset.univ : Finset (IrrLe F n)),
      ∀ Q ∈ (Finset.univ : Finset (IrrLe F n)), P ≠ Q →
      IsCoprime (P.1 ^ e.1 P) (Q.1 ^ e.1 Q) :=
    fun P _ Q _ hPQ => isCoprime_irrLe_pow F hPQ (e.1 P) (e.1 Q)
  have hA_inv : ∀ P, ∀ v ∈ Vsub P, Matrix.toLin' A v ∈ Vsub P := by
    intro P v hv
    have hv' : Polynomial.aeval A (P.1 ^ e.1 P) *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    change Polynomial.aeval A (P.1 ^ e.1 P) *ᵥ (A *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, aeval_intw (rfl : A * A = A * A) (P.1 ^ e.1 P),
      ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
  have hB_inv : ∀ P, ∀ v ∈ Vsub P, Matrix.toLin' B v ∈ Vsub P := by
    intro P v hv
    have hv' : Polynomial.aeval A (P.1 ^ e.1 P) *ᵥ v = 0 := LinearMap.mem_ker.mp hv
    change Polynomial.aeval A (P.1 ^ e.1 P) *ᵥ (B *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, aeval_intw hAB (P.1 ^ e.1 P),
      ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
  let sumMap : (∀ P : IrrLe F n, Vsub P) →ₗ[F] (ι → F) :=
    { toFun := fun w => ∑ P : IrrLe F n, (w P : ι → F)
      map_add' := fun w₁ w₂ => by simp [Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.smul_sum] }
  have hsum_bij : Function.Bijective sumMap := by
    constructor
    · intro w₁ w₂ heq
      have h0 : ∑ P : IrrLe F n, ((w₁ P : ι → F) - (w₂ P : ι → F)) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]; exact heq
      have hker_diff : ∀ P ∈ Finset.univ,
          Polynomial.aeval A (P.1 ^ e.1 P) *ᵥ ((w₁ P : ι → F) - (w₂ P : ι → F)) = 0 := by
        intro P _
        have h1 : Polynomial.aeval A (P.1 ^ e.1 P) *ᵥ (w₁ P : ι → F) = 0 :=
          LinearMap.mem_ker.mp (w₁ P).2
        have h2 : Polynomial.aeval A (P.1 ^ e.1 P) *ᵥ (w₂ P : ι → F) = 0 :=
          LinearMap.mem_ker.mp (w₂ P).2
        rw [Matrix.mulVec_sub, h1, h2, sub_self]
      have huniq := (coprime_ker_directSum A Finset.univ (fun P => P.1 ^ e.1 P) hcop hCH).2
        (fun P => (w₁ P : ι → F) - (w₂ P : ι → F)) hker_diff h0
      funext P
      apply Subtype.ext
      exact sub_eq_zero.mp (huniq P (Finset.mem_univ P))
    · intro v
      obtain ⟨w, hw_ker, hw_sum⟩ := coprime_ker_exists A Finset.univ (fun P => P.1 ^ e.1 P)
        hcop v (by rw [hCH, Matrix.zero_mulVec])
      refine ⟨fun P => ⟨w P, hw_ker P (Finset.mem_univ P)⟩, hw_sum.symm⟩
  let eSum : (∀ P : IrrLe F n, Vsub P) ≃ₗ[F] (ι → F) := LinearEquiv.ofBijective sumMap hsum_bij
  let m : IrrLe F n → ℕ := fun P => Module.finrank F (Vsub P)
  let bV : ∀ P : IrrLe F n, Vsub P ≃ₗ[F] (Fin (m P) → F) :=
    fun P => (Module.finBasis F (Vsub P)).equivFun
  let A_sub : ∀ P : IrrLe F n, Matrix (Fin (m P)) (Fin (m P)) F := fun P =>
    Matrix.toLin'.symm ((bV P).conj ((Matrix.toLin' A).restrict (hA_inv P)))
  let B_sub : ∀ P : IrrLe F n, Matrix (Fin (m P)) (Fin (m P)) F := fun P =>
    Matrix.toLin'.symm ((bV P).conj ((Matrix.toLin' B).restrict (hB_inv P)))
  have hA_sub_pow : ∀ P : IrrLe F n, (Polynomial.aeval (A_sub P) P.1) ^ e.1 P = 0 := by
    intro P
    rw [← map_pow]
    apply Matrix.toLin'.injective
    rw [map_zero]
    apply LinearMap.ext; intro v
    have hpoly_sub : ∀ f : Polynomial F,
        (((bV P).symm (Matrix.toLin' (Polynomial.aeval (A_sub P) f) v) : Vsub P) : ι → F) =
          Polynomial.aeval A f *ᵥ (((bV P).symm v : Vsub P) : ι → F) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p q ihp ihq =>
        rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, Submodule.coe_add,
          Matrix.add_mulVec, ihp, ihq]
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul (Polynomial.aeval (A_sub P)), map_pow (Polynomial.aeval (A_sub P)),
          Polynomial.aeval_C, Polynomial.aeval_X,
          map_mul (Polynomial.aeval A), map_pow (Polynomial.aeval A),
          Polynomial.aeval_C, Polynomial.aeval_X]
        have hpow_sub : ∀ j (w : Fin (m P) → F),
            (((bV P).symm (Matrix.toLin' (A_sub P ^ j) w) : Vsub P) : ι → F) =
              (A ^ j) *ᵥ (((bV P).symm w : Vsub P) : ι → F) := by
          intro j
          induction j with
          | zero => intro w; simp [Matrix.toLin'_one]
          | succ j ihj =>
            intro w
            rw [pow_succ', pow_succ', Matrix.toLin'_mul, LinearMap.comp_apply,
              ← Matrix.mulVec_mulVec, ← ihj w]
            have hstep : ∀ u : Fin (m P) → F,
                (((bV P).symm (Matrix.toLin' (A_sub P) u) : Vsub P) : ι → F) =
                  A *ᵥ (((bV P).symm u : Vsub P) : ι → F) := by
              intro u
              simp [A_sub, LinearEquiv.conj_apply]
            exact hstep _
        rw [Matrix.toLin'_mul, LinearMap.comp_apply, ← Matrix.mulVec_mulVec, ← hpow_sub k v]
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
    have hv0 := hpoly_sub (P.1 ^ e.1 P)
    have hker_v : Polynomial.aeval A (P.1 ^ e.1 P) *ᵥ (((bV P).symm v : Vsub P) : ι → F) = 0 :=
      LinearMap.mem_ker.mp ((bV P).symm v).2
    rw [hker_v] at hv0
    have hsub0 : (bV P).symm (Matrix.toLin' (Polynomial.aeval (A_sub P) (P.1 ^ e.1 P)) v) = 0 :=
      Subtype.ext hv0
    have := congrArg (bV P) hsub0
    simpa using this
  let ι_m := Σ P : IrrLe F n, Fin (m P)
  let eAll : (ι_m → F) ≃ₗ[F] (ι → F) :=
    { toFun := fun f => eSum (fun P => (bV P).symm (fun i => f ⟨P, i⟩))
      invFun := fun v ⟨P, i⟩ => bV P (eSum.symm v P) i
      map_add' := fun f₁ f₂ => by
        have : (fun P => (bV P).symm (fun i => (f₁ + f₂) ⟨P, i⟩)) =
            (fun P => (bV P).symm (fun i => f₁ ⟨P, i⟩)) +
            (fun P => (bV P).symm (fun i => f₂ ⟨P, i⟩)) := by
          funext P; exact map_add (bV P).symm _ _
        rw [this, map_add]
      map_smul' := fun c f => by
        have : (fun P => (bV P).symm (fun i => (c • f) ⟨P, i⟩)) =
            c • (fun P => (bV P).symm (fun i => f ⟨P, i⟩)) := by
          funext P; exact map_smul (bV P).symm _ _
        rw [this, map_smul]; rfl
      left_inv := fun f => by
        ext ⟨P, i⟩
        simp [eSum.symm_apply_apply]
      right_inv := fun v => by
        dsimp only
        have : (fun P => (bV P).symm (fun i => bV P (eSum.symm v P) i)) = eSum.symm v := by
          funext P; exact (bV P).symm_apply_apply _
        rw [this, eSum.apply_symm_apply] }
  have hblk_mulVec : ∀ (M : ∀ P : IrrLe F n, Matrix (Fin (m P)) (Fin (m P)) F)
      (v : ι_m → F) (P : IrrLe F n),
      (fun i => (blkMatrix M *ᵥ v) ⟨P, i⟩) = Matrix.toLin' (M P) (fun i => v ⟨P, i⟩) := by
    intro M v P
    ext a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, blkMatrix, Matrix.toLin'_apply]
    rw [Finset.sum_eq_single P]
    · simp
    · intro Q _ hQP
      refine Finset.sum_eq_zero fun b _ => ?_
      have hPQ : P ≠ Q := hQP.symm
      simp [hPQ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hA_conj_m : ∀ v : ι_m → F,
      Matrix.toLin' A (eAll v) = eAll (Matrix.toLin' (blkMatrix A_sub) v) := by
    intro v
    change A *ᵥ (∑ P : IrrLe F n, (((bV P).symm (fun i => v ⟨P, i⟩) : Vsub P) : ι → F)) =
      ∑ P : IrrLe F n, (((bV P).symm (fun i => (blkMatrix A_sub *ᵥ v) ⟨P, i⟩) : Vsub P) : ι → F)
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [hblk_mulVec A_sub v P]
    simp [A_sub, LinearEquiv.conj_apply]
  have hB_conj_m : ∀ v : ι_m → F,
      Matrix.toLin' B (eAll v) = eAll (Matrix.toLin' (blkMatrix B_sub) v) := by
    intro v
    change B *ᵥ (∑ P : IrrLe F n, (((bV P).symm (fun i => v ⟨P, i⟩) : Vsub P) : ι → F)) =
      ∑ P : IrrLe F n, (((bV P).symm (fun i => (blkMatrix B_sub *ᵥ v) ⟨P, i⟩) : Vsub P) : ι → F)
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [hblk_mulVec B_sub v P]
    simp [B_sub, LinearEquiv.conj_apply]
  have hk_ex : ∀ P : IrrLe F n, ∃ k : ℕ, (A_sub P).charpoly = P.1 ^ k ∧ P.1.natDegree * k = m P :=
    fun P => charpoly_eq_pow_of_aeval_pow_eq_zero P.2.1 P.2.2.1 (A_sub P) (hA_sub_pow P)
  choose k_sub hk_ch hk_deg using hk_ex
  have hch_eq : A.charpoly = (blkMatrix A_sub).charpoly := by
    have hcard_m : Fintype.card ι_m = Fintype.card ι := by
      have hfr := eAll.finrank_eq
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hfr
      exact hfr
    let eIdxM : ι_m ≃ ι := Fintype.equivOfCardEq hcard_m
    let pLin : (ι → F) ≃ₗ[F] (ι → F) := (LinearEquiv.funCongrLeft F F eIdxM).trans eAll
    let pM : Matrix ι ι F := Matrix.toLin'.symm pLin.toLinearMap
    let pMinv : Matrix ι ι F := Matrix.toLin'.symm pLin.symm.toLinearMap
    have hp2 : pMinv * pM = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      apply LinearMap.ext; intro v; simp [pM, pMinv]
    have hA_eq : pM * Matrix.reindex eIdxM eIdxM (blkMatrix A_sub) * pMinv = A :=
      matrix_eq_conj_reindex_of_linEquiv eAll eIdxM A (blkMatrix A_sub) hA_conj_m
    rw [← hA_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hp2, Matrix.one_mul,
      Matrix.charpoly_reindex eIdxM]
  rw [hch_eq, charpoly_blkMatrix] at hch
  have hprod_k : (∏ P : IrrLe F n, P.1 ^ k_sub P) = ∏ P : IrrLe F n, P.1 ^ e.1 P := by
    rw [← hch]
    exact Finset.prod_congr rfl fun P _ => (hk_ch P).symm
  have hk_eq : k_sub = e.1 := exp_inj_of_prod_pow_irr F hprod_k
  have hm_eq : ∀ P : IrrLe F n, m P = d P := fun P => by
    rw [← hk_deg P, hk_eq]
  let eM : ι_m ≃ ι := Equiv.sigmaCongrRight fun P => finCongr (hm_eq P)
  let gLin : (ι → F) ≃ₗ[F] (ι → F) := (LinearEquiv.funCongrLeft F F eM).trans eAll
  let gM : Matrix ι ι F := Matrix.toLin'.symm gLin.toLinearMap
  let gMinv : Matrix ι ι F := Matrix.toLin'.symm gLin.symm.toLinearMap
  have hg1 : gM * gMinv = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext; intro v; simp [gM, gMinv]
  have hg2 : gMinv * gM = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext; intro v; simp [gM, gMinv]
  let g : GL ι F := ⟨gM, gMinv, hg1, hg2⟩
  let t : PrimaryTup F n e := fun P =>
    let rP := Matrix.reindexAlgEquiv F F (finCongr (hm_eq P))
    ⟨(rP (A_sub P), rP (B_sub P)), by
      refine ⟨?_, ?_⟩
      · have hcomm_sub : A_sub P * B_sub P = B_sub P * A_sub P := by
          apply Matrix.toLin'.injective
          rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
          apply LinearMap.ext; intro v
          have h1 := LinearMap.congr_fun (congrArg Matrix.toLin' hAB)
            (((bV P).symm v : Vsub P) : ι → F)
          have hA_app : ∀ u, (((bV P).symm (Matrix.toLin' (A_sub P) u) : Vsub P) : ι → F) =
              A *ᵥ (((bV P).symm u : Vsub P) : ι → F) := fun u => by
            simp [A_sub, LinearEquiv.conj_apply]
          have hB_app : ∀ u, (((bV P).symm (Matrix.toLin' (B_sub P) u) : Vsub P) : ι → F) =
              B *ᵥ (((bV P).symm u : Vsub P) : ι → F) := fun u => by
            simp [B_sub, LinearEquiv.conj_apply]
          apply (bV P).symm.injective
          apply Subtype.ext
          rw [LinearMap.comp_apply, LinearMap.comp_apply, hA_app, hB_app, hB_app, hA_app]
          simpa [Matrix.toLin'_mul, LinearMap.comp_apply] using h1
        change rP (A_sub P) * rP (B_sub P) = rP (B_sub P) * rP (A_sub P)
        rw [← map_mul rP, ← map_mul rP, hcomm_sub]
      · have h1 : Polynomial.aeval (rP (A_sub P)) P.1 = rP (Polynomial.aeval (A_sub P) P.1) := by
          rw [Polynomial.aeval_algHom_apply]
        rw [h1, ← map_pow, hA_sub_pow P, map_zero]⟩
  refine ⟨(g, t), ?_⟩
  have hre_blk : ∀ (M : ∀ P : IrrLe F n, Matrix (Fin (m P)) (Fin (m P)) F),
      Matrix.reindex eM eM (blkMatrix M) =
        blkMatrix (fun P => Matrix.reindex (finCongr (hm_eq P)) (finCongr (hm_eq P)) (M P)) := by
    intro M
    ext ⟨P, a⟩ ⟨Q, b⟩
    have hsymm : ∀ (R : IrrLe F n) (c : Fin (d R)),
        eM.symm ⟨R, c⟩ = ⟨R, (finCongr (hm_eq R)).symm c⟩ := fun _ _ => rfl
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hsymm, hsymm]
    by_cases hPQ : P = Q
    · subst hPQ; simp [blkMatrix]
    · simp [blkMatrix, hPQ]
  have hA_fin : g.val * blkMatrix (fun P => (t P).1.1) * g⁻¹.val = A := by
    have hreA : blkMatrix (fun P => (t P).1.1) = Matrix.reindex eM eM (blkMatrix A_sub) :=
      (hre_blk A_sub).symm
    rw [hreA]
    exact matrix_eq_conj_reindex_of_linEquiv eAll eM A (blkMatrix A_sub) hA_conj_m
  have hB_fin : g.val * blkMatrix (fun P => (t P).1.2) * g⁻¹.val = B := by
    have hreB : blkMatrix (fun P => (t P).1.2) = Matrix.reindex eM eM (blkMatrix B_sub) :=
      (hre_blk B_sub).symm
    rw [hreB]
    exact matrix_eq_conj_reindex_of_linEquiv eAll eM B (blkMatrix B_sub) hB_conj_m
  apply Subtype.ext
  exact Prod.ext hA_fin hB_fin

private lemma primary_intertwine_blk (n : ℕ)
    (e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n})
    (t₁ t₂ : PrimaryTup F n e) (H : GL (PrimaryIdx F n e) F)
    (hHA : blkMatrix (fun P => (t₁ P).1.1) * H.val = H.val * blkMatrix (fun P => (t₂ P).1.1)) :
    ∃ h : PrimaryGProd F n e, primaryBlkGL F n e h = H := by
  classical
  let d : IrrLe F n → ℕ := fun P => P.1.natDegree * e.1 P
  let ι := PrimaryIdx F n e
  have hoff : ∀ (s₁ s₂ : PrimaryTup F n e) (M : Matrix ι ι F),
      blkMatrix (fun P => (s₁ P).1.1) * M = M * blkMatrix (fun P => (s₂ P).1.1) →
      ∀ (P Q : IrrLe F n), P ≠ Q → ∀ (a : Fin (d P)) (b : Fin (d Q)),
        M ⟨P, a⟩ ⟨Q, b⟩ = 0 := by
    intro s₁ s₂ M hMA P Q hPQ a b
    have hpoly : ∀ f : Polynomial F,
        Polynomial.aeval (blkMatrix (fun R => (s₁ R).1.1)) f * M =
          M * Polynomial.aeval (blkMatrix (fun R => (s₂ R).1.1)) f :=
      aeval_intw hMA
    obtain ⟨u, r, hur⟩ := isCoprime_irrLe_pow F hPQ (e.1 P) (e.1 Q)
    have h1 : M = Polynomial.aeval (blkMatrix (fun R => (s₁ R).1.1)) (u * P.1 ^ e.1 P) * M +
        Polynomial.aeval (blkMatrix (fun R => (s₁ R).1.1)) r * M *
          Polynomial.aeval (blkMatrix (fun R => (s₂ R).1.1)) (Q.1 ^ e.1 Q) := by
      have hid : Polynomial.aeval (blkMatrix (fun R => (s₁ R).1.1))
          (u * P.1 ^ e.1 P + r * Q.1 ^ e.1 Q) * M = M := by
        rw [hur, map_one, one_mul]
      rw [map_add, add_mul] at hid
      have hterm_eq : Polynomial.aeval (blkMatrix (fun R => (s₁ R).1.1)) (r * Q.1 ^ e.1 Q) * M =
          Polynomial.aeval (blkMatrix (fun R => (s₁ R).1.1)) r * M *
            Polynomial.aeval (blkMatrix (fun R => (s₂ R).1.1)) (Q.1 ^ e.1 Q) := by
        rw [map_mul, mul_assoc, hpoly (Q.1 ^ e.1 Q), ← mul_assoc]
      rw [hterm_eq] at hid
      exact hid.symm
    have hentry := congrFun (congrFun h1 ⟨P, a⟩) ⟨Q, b⟩
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply] at hentry
    have hterm1 : (∑ x : ι,
        Polynomial.aeval (blkMatrix (fun R => (s₁ R).1.1)) (u * P.1 ^ e.1 P) ⟨P, a⟩ x *
          M x ⟨Q, b⟩) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [blkMatrix_aeval (fun R => (s₁ R).1.1) (u * P.1 ^ e.1 P)]
      have hP0 : Polynomial.aeval (s₁ P).1.1 (u * P.1 ^ e.1 P) = 0 := by
        rw [map_mul, map_pow, (s₁ P).2.2, mul_zero]
      rcases x with ⟨R, c⟩
      by_cases hPR : P = R
      · subst hPR; simp [blkMatrix, hP0]
      · simp [blkMatrix, hPR]
    have hterm2 : (∑ x : ι,
        (Polynomial.aeval (blkMatrix (fun R => (s₁ R).1.1)) r * M) ⟨P, a⟩ x *
          Polynomial.aeval (blkMatrix (fun R => (s₂ R).1.1)) (Q.1 ^ e.1 Q) x ⟨Q, b⟩) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [blkMatrix_aeval (fun R => (s₂ R).1.1) (Q.1 ^ e.1 Q)]
      have hQ0 : Polynomial.aeval (s₂ Q).1.1 (Q.1 ^ e.1 Q) = 0 := by
        rw [map_pow, (s₂ Q).2.2]
      rcases x with ⟨R, c⟩
      by_cases hRQ : R = Q
      · subst hRQ; simp [blkMatrix, hQ0]
      · simp [blkMatrix, hRQ]
    rw [hterm1, hterm2, add_zero] at hentry
    exact hentry
  have hHA_inv : blkMatrix (fun P => (t₂ P).1.1) * H⁻¹.val =
      H⁻¹.val * blkMatrix (fun P => (t₁ P).1.1) := by
    calc blkMatrix (fun P => (t₂ P).1.1) * H⁻¹.val
        = H⁻¹.val * (H.val * blkMatrix (fun P => (t₂ P).1.1)) * H⁻¹.val := by simp
      _ = H⁻¹.val * (blkMatrix (fun P => (t₁ P).1.1) * H.val) * H⁻¹.val := by rw [hHA]
      _ = H⁻¹.val * blkMatrix (fun P => (t₁ P).1.1) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hH_off := hoff t₁ t₂ H.val hHA
  have hHinv_off := hoff t₂ t₁ H⁻¹.val hHA_inv
  let hVal : ∀ P : IrrLe F n, Matrix (Fin (d P)) (Fin (d P)) F :=
    fun P a b => H.val ⟨P, a⟩ ⟨P, b⟩
  let hInvVal : ∀ P : IrrLe F n, Matrix (Fin (d P)) (Fin (d P)) F :=
    fun P a b => H⁻¹.val ⟨P, a⟩ ⟨P, b⟩
  have hH_eq : blkMatrix hVal = H.val := by
    ext ⟨P, a⟩ ⟨Q, b⟩
    by_cases hPQ : P = Q
    · subst hPQ; simp [blkMatrix, hVal]
    · simp [blkMatrix, hPQ, hH_off P Q hPQ a b]
  have hHinv_eq : blkMatrix hInvVal = H⁻¹.val := by
    ext ⟨P, a⟩ ⟨Q, b⟩
    by_cases hPQ : P = Q
    · subst hPQ; simp [blkMatrix, hInvVal]
    · simp [blkMatrix, hPQ, hHinv_off P Q hPQ a b]
  have hmul1 : ∀ P, hVal P * hInvVal P = 1 := by
    have hblk : blkMatrix (fun P => hVal P * hInvVal P) =
        blkMatrix (fun P => (1 : Matrix (Fin (d P)) (Fin (d P)) F)) := by
      rw [← blkMatrix_mul, hH_eq, hHinv_eq, Units.mul_inv, blkMatrix_one]
    exact fun P => congrFun (blkMatrix_injective hblk) P
  have hmul2 : ∀ P, hInvVal P * hVal P = 1 := by
    have hblk : blkMatrix (fun P => hInvVal P * hVal P) =
        blkMatrix (fun P => (1 : Matrix (Fin (d P)) (Fin (d P)) F)) := by
      rw [← blkMatrix_mul, hHinv_eq, hH_eq, Units.inv_mul, blkMatrix_one]
    exact fun P => congrFun (blkMatrix_injective hblk) P
  refine ⟨fun P => ⟨hVal P, hInvVal P, hmul1 P, hmul2 P⟩, ?_⟩
  apply Units.ext
  exact hH_eq

private lemma primary_fiber_card (n : ℕ)
    (e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n}) :
    Nat.card (PrimaryTarget F n e) *
        (∏ P : IrrLe F n, Fintype.card (GL (Fin (P.1.natDegree * e.1 P)) F)) =
      Nat.card (GL (PrimaryIdx F n e) F) *
        ∏ P : IrrLe F n, primCommCount F P.1 (e.1 P) := by
  classical
  have : Finite (PrimaryIdx F n e) := inferInstance
  have : Finite (GL (PrimaryIdx F n e) F) := inferInstance
  have : Finite (PrimaryTarget F n e) := Subtype.finite
  have : Finite (PrimaryTup F n e) := Pi.finite
  have : Finite (PrimaryGProd F n e) := Pi.finite
  let _ : Fintype (PrimaryTarget F n e) := Fintype.ofFinite _
  let _ : Fintype (GL (PrimaryIdx F n e) F) := Fintype.ofFinite _
  let _ : Fintype (PrimaryTup F n e) := Fintype.ofFinite _
  let _ : Fintype (PrimaryGProd F n e) := Fintype.ofFinite _
  let Φ := primaryConjMap F n e
  let blkGL := primaryBlkGL F n e
  have hΦ_fiber : ∀ w : PrimaryTarget F n e,
      Fintype.card {x : GL (PrimaryIdx F n e) F × PrimaryTup F n e // Φ x = w} =
        Fintype.card (PrimaryGProd F n e) := by
    intro w
    obtain ⟨⟨g₀, t₀⟩, rfl⟩ := primary_surj (F := F) n e w
    let act : PrimaryGProd F n e →
        {x : GL (PrimaryIdx F n e) F × PrimaryTup F n e // Φ x = Φ (g₀, t₀)} := fun h =>
      let t₁ : PrimaryTup F n e := fun P =>
        ⟨((h P)⁻¹.val * (t₀ P).1.1 * (h P).val, (h P)⁻¹.val * (t₀ P).1.2 * (h P).val), by
          refine ⟨?_, ?_⟩
          · have h1 := gl_conj_mul_conj (h P)⁻¹ (t₀ P).1.1 (t₀ P).1.2
            have h2 := gl_conj_mul_conj (h P)⁻¹ (t₀ P).1.2 (t₀ P).1.1
            rw [inv_inv] at h1 h2
            rw [h1, (t₀ P).2.1, ← h2]
          · have h1 := gl_conj_aeval (h P)⁻¹ (t₀ P).1.1 (P.1 ^ e.1 P)
            rw [inv_inv, map_pow, map_pow, (t₀ P).2.2, Matrix.mul_zero, Matrix.zero_mul] at h1
            exact h1⟩
      ⟨(g₀ * blkGL h, t₁), by
        apply Subtype.ext
        apply Prod.ext
        · have hA_intw : blkMatrix (fun P => (t₀ P).1.1) * (blkGL h).val =
              (blkGL h).val * blkMatrix (fun P => (t₁ P).1.1) := by
            change blkMatrix (fun P => (t₀ P).1.1) * blkMatrix (fun P => (h P).val) =
              blkMatrix (fun P => (h P).val) * blkMatrix (fun P => (t₁ P).1.1)
            rw [blkMatrix_mul, blkMatrix_mul]
            congr 1; funext P; simp [t₁, Matrix.mul_assoc]
          exact gl_conj_eq_of_intw g₀ (blkGL h) hA_intw
        · have hB_intw : blkMatrix (fun P => (t₀ P).1.2) * (blkGL h).val =
              (blkGL h).val * blkMatrix (fun P => (t₁ P).1.2) := by
            change blkMatrix (fun P => (t₀ P).1.2) * blkMatrix (fun P => (h P).val) =
              blkMatrix (fun P => (h P).val) * blkMatrix (fun P => (t₁ P).1.2)
            rw [blkMatrix_mul, blkMatrix_mul]
            congr 1; funext P; simp [t₁, Matrix.mul_assoc]
          exact gl_conj_eq_of_intw g₀ (blkGL h) hB_intw⟩
    symm
    refine Fintype.card_of_bijective (f := act) ⟨?_, ?_⟩
    · intro h₁ h₂ hh
      have heq1 : g₀ * blkGL h₁ = g₀ * blkGL h₂ := congrArg (fun x => x.1.1) hh
      have heq2 : blkMatrix (fun P => (h₁ P).val) = blkMatrix (fun P => (h₂ P).val) :=
        congrArg Units.val (mul_left_cancel heq1)
      funext P
      exact Units.ext (congrFun (blkMatrix_injective heq2) P)
    · rintro ⟨⟨g, t⟩, hy⟩
      have hy_prod :
          g.val * blkMatrix (fun P => (t P).1.1) * g⁻¹.val =
            g₀.val * blkMatrix (fun P => (t₀ P).1.1) * g₀⁻¹.val ∧
          g.val * blkMatrix (fun P => (t P).1.2) * g⁻¹.val =
            g₀.val * blkMatrix (fun P => (t₀ P).1.2) * g₀⁻¹.val :=
        Prod.mk.inj (congrArg Subtype.val hy)
      obtain ⟨hyA, hyB⟩ := hy_prod
      have kA := gl_intw_of_conj_eq g g₀ hyA
      have kB := gl_intw_of_conj_eq g g₀ hyB
      obtain ⟨h, hh⟩ := primary_intertwine_blk (F := F) n e t₀ t (g₀⁻¹ * g) kA
      refine ⟨h, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change g₀ * blkGL h = g
        rw [hh, mul_inv_cancel_left]
      · funext P
        apply Subtype.ext
        apply Prod.ext
        · have hA_blk : blkMatrix (fun Q => (t₀ Q).1.1 * (h Q).val) =
              blkMatrix (fun Q => (h Q).val * (t Q).1.1) := by
            rw [← blkMatrix_mul, ← blkMatrix_mul]
            have hh' : (g₀⁻¹ * g).val = blkMatrix (fun Q => (h Q).val) :=
              (congrArg Units.val hh).symm
            rw [← hh']; exact kA
          have hAP := congrFun (blkMatrix_injective hA_blk) P
          calc (h P)⁻¹.val * (t₀ P).1.1 * (h P).val
              = (h P)⁻¹.val * ((t₀ P).1.1 * (h P).val) := by rw [Matrix.mul_assoc]
            _ = (h P)⁻¹.val * ((h P).val * (t P).1.1) := by rw [hAP]
            _ = (t P).1.1 := by simp
        · have hB_blk : blkMatrix (fun Q => (t₀ Q).1.2 * (h Q).val) =
              blkMatrix (fun Q => (h Q).val * (t Q).1.2) := by
            rw [← blkMatrix_mul, ← blkMatrix_mul]
            have hh' : (g₀⁻¹ * g).val = blkMatrix (fun Q => (h Q).val) :=
              (congrArg Units.val hh).symm
            rw [← hh']; exact kB
          have hBP := congrFun (blkMatrix_injective hB_blk) P
          calc (h P)⁻¹.val * (t₀ P).1.2 * (h P).val
              = (h P)⁻¹.val * ((t₀ P).1.2 * (h P).val) := by rw [Matrix.mul_assoc]
            _ = (h P)⁻¹.val * ((h P).val * (t P).1.2) := by rw [hBP]
            _ = (t P).1.2 := by simp
  have hcount : Fintype.card (GL (PrimaryIdx F n e) F × PrimaryTup F n e) =
      Fintype.card (PrimaryTarget F n e) * Fintype.card (PrimaryGProd F n e) := by
    rw [Fintype.card_eq_sum_ones, ← Fintype.sum_fiberwise Φ (fun _ => 1)]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun w _ => hΦ_fiber w, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [Fintype.card_prod] at hcount
  have hcard_tup : Fintype.card (PrimaryTup F n e) =
      ∏ P : IrrLe F n, primCommCount F P.1 (e.1 P) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_pi]
    refine Finset.prod_congr rfl fun P _ => ?_
    unfold primCommCount
    rw [Nat.card_eq_fintype_card]
  have hcard_gprod : Fintype.card (PrimaryGProd F n e) =
      ∏ P : IrrLe F n, Fintype.card (GL (Fin (P.1.natDegree * e.1 P)) F) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_pi]
    refine Finset.prod_congr rfl fun P _ => Nat.card_eq_fintype_card
  rw [hcard_tup, hcard_gprod] at hcount
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hcount.symm

/-- **Primary decomposition of commuting pairs**:
`C_n(F) / |GL_n(F)| = ∑_{e : ∑ deg(P)*e(P) = n} ∏_P (primCommCount F P (e P) / |GL_{deg(P)*e(P)}(F)|)`. -/
theorem commutingCard_div_card_GL_eq_sum_primary (n : ℕ) :
    (Fintype.card {AB : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F //
        AB.1 * AB.2 = AB.2 * AB.1} : ℝ) / (Fintype.card (GL (Fin n) F) : ℝ) =
      ∑ e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n},
        ∏ P : IrrLe F n,
          (primCommCount F P.1 (e.1 P) : ℝ) /
            (Fintype.card (GL (Fin (P.1.natDegree * e.1 P)) F) : ℝ) := by
  classical
  let CommN := {AB : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F //
    AB.1 * AB.2 = AB.2 * AB.1}
  let eqExp := monicPolyEquivExp F n n le_rfl
  let charExp : CommN → {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n} :=
    fun AB => eqExp.symm ⟨AB.1.1.charpoly, Matrix.charpoly_monic AB.1.1, by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]⟩
  have hpart : Fintype.card CommN =
      ∑ e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n},
        Fintype.card {AB : CommN // charExp AB = e} := by
    rw [Fintype.card_eq_sum_ones, ← Fintype.sum_fiberwise charExp (fun _ => 1)]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hfiber_e : ∀ e : {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n},
      Fintype.card {AB : CommN // charExp AB = e} *
          (∏ P : IrrLe F n, Fintype.card (GL (Fin (P.1.natDegree * e.1 P)) F)) =
        Fintype.card (GL (Fin n) F) *
          ∏ P : IrrLe F n, primCommCount F P.1 (e.1 P) := by
    intro e
    have hcard_ι : Fintype.card (PrimaryIdx F n e) = n := by
      rw [Fintype.card_sigma]
      simpa using e.2
    let eIdx : PrimaryIdx F n e ≃ Fin n := Fintype.equivFinOfCardEq hcard_ι
    have htarget_card :
        Fintype.card {AB : CommN // charExp AB = e} =
          Fintype.card (PrimaryTarget F n e) := by
      let re : Matrix (PrimaryIdx F n e) (PrimaryIdx F n e) F ≃+* Matrix (Fin n) (Fin n) F :=
        (Matrix.reindexAlgEquiv F F eIdx).toRingEquiv
      refine Fintype.card_congr
        { toFun := fun ⟨⟨⟨A, B⟩, hAB⟩, hce⟩ =>
            ⟨(re.symm A, re.symm B), by
              refine ⟨by rw [← map_mul, ← map_mul, hAB], ?_⟩
              have hch : A.charpoly = ∏ P : IrrLe F n, P.1 ^ e.1 P := by
                have h1 := congrArg (fun x => (eqExp x).1) hce
                dsimp only [charExp] at h1
                rw [eqExp.apply_symm_apply] at h1
                exact h1
              exact (Matrix.charpoly_reindex eIdx.symm A).trans hch⟩
          invFun := fun ⟨⟨A, B⟩, hAB, hch⟩ =>
            ⟨⟨(re A, re B), by rw [← map_mul, ← map_mul, hAB]⟩, by
              apply eqExp.injective
              apply Subtype.ext
              dsimp only [charExp]
              rw [eqExp.apply_symm_apply]
              exact (Matrix.charpoly_reindex eIdx A).trans hch⟩
          left_inv := fun ⟨⟨⟨A, B⟩, _⟩, _⟩ => by
            apply Subtype.ext; apply Subtype.ext
            exact Prod.ext (re.apply_symm_apply A) (re.apply_symm_apply B)
          right_inv := fun ⟨⟨A, B⟩, _, _⟩ => by
            apply Subtype.ext
            exact Prod.ext (re.symm_apply_apply A) (re.symm_apply_apply B) }
    rw [htarget_card, ← gl_card_congr (F := F) eIdx, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact primary_fiber_card (F := F) n e
  rw [hpart, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hGLn_ne : (Fintype.card (GL (Fin n) F) : ℝ) ≠ 0 := by
    exact_mod_cast (card_GL_field_pos (F := F) n).ne'
  have hprodGL_ne :
      (∏ P : IrrLe F n, (Fintype.card (GL (Fin (P.1.natDegree * e.1 P)) F) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun P _ => by
      exact_mod_cast (card_GL_field_pos (F := F) _).ne'
  rw [Finset.prod_div_distrib, div_eq_div_iff hGLn_ne hprodGL_ne]
  have hcast := congrArg (fun x : ℕ => (x : ℝ)) (hfiber_e e)
  push_cast at hcast
  rw [mul_comm (∏ P : IrrLe F n, (primCommCount F P.1 (e.1 P) : ℝ))]
  exact hcast

end CharpolyAndBlockDecomp

end WeylTransferFiniteFields.Proofs.FeitFine
