/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Euler `q`-exponential product and power-series helpers for Feit–Fine

Elementary formal power-series identities over `ℝ` used to prove the
Feit–Fine (1960) generating-series product unconditionally:

* `geomFactor a d = (1 - C a * X ^ d)⁻¹` and its explicit coefficient formula;
* coefficient nonnegativity, monotonicity, degree-truncation congruence, and
  dropping high-degree factors for finite products of power series;
* For `0 ≤ u < 1`, Euler's `q`-exponential identity via `PowerSeries.rescale` gives
  `coeff m (∏ j < N, (1 - u ^ j * X)⁻¹) = ∏ r < m, ((1 - u ^ (N + r)) / (1 - u ^ (r + 1)))`,
  converging as `N → ∞` to `qPochInv u m = ∏ r < m, (1 - u ^ (r + 1))⁻¹`.
* Let `u : ℝ` and `a : ℕ → ℕ → ℝ` satisfy `a 0 0 = 1`, `a n 0 = 0` for `n > 0`
  and `a n r = 0` for `n < r`. If for `0 < r ≤ n` we have
  `a n r = ∑ t ≤ r, qPochInv u (r - t) * a (n - r) t`, then
  `coeff n (∏ k < n, expand (k + 1) (qExpSeries u)) = ∑ r ≤ n, a n r`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs.FeitFine

open PowerSeries Filter Topology Finset

/-! ## Geometric factors `(1 - a X ^ d)⁻¹` -/

/-- The geometric power-series factor `(1 - C a * X ^ d)⁻¹` over `ℝ`. -/
noncomputable def geomFactor (a : ℝ) (d : ℕ) : PowerSeries ℝ :=
  (1 - C a * X ^ d)⁻¹

theorem constantCoeff_one_sub_C_mul_X_pow (a : ℝ) {d : ℕ} (hd : 0 < d) :
    constantCoeff (1 - C a * X ^ d : PowerSeries ℝ) = 1 := by
  rw [map_sub, map_one, map_mul, constantCoeff_C, map_pow, constantCoeff_X,
    zero_pow hd.ne', mul_zero, sub_zero]

theorem geomFactor_eq_mk (a : ℝ) {d : ℕ} (hd : 0 < d) :
    geomFactor a d = PowerSeries.mk (fun n => if d ∣ n then a ^ (n / d) else 0) := by
  unfold geomFactor
  have hc : constantCoeff (1 - C a * X ^ d : PowerSeries ℝ) ≠ 0 := by
    rw [constantCoeff_one_sub_C_mul_X_pow a hd]
    exact one_ne_zero
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc]
  ext n
  rw [mul_comm, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hdn : d ∣ n
  · obtain ⟨k, rfl⟩ := hdn
    cases k with
    | zero =>
      have hnd : ¬ d ≤ 0 := by omega
      simp [hnd]
    | succ k =>
      have hle : d ≤ d * (k + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos k)
      have hne : d * (k + 1) ≠ 0 := Nat.mul_ne_zero hd.ne' (Nat.succ_ne_zero k)
      have hsub : d * (k + 1) - d = d * k := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
      have hdvd : d ∣ d * k := dvd_mul_right d k
      simp [hle, hne, hsub, hdvd, Nat.mul_div_cancel_left _ hd, pow_succ']
  · have hne : n ≠ 0 := fun h0 => hdn (h0 ▸ dvd_zero d)
    simp only [hdn, ↓reduceIte, hne]
    by_cases hle : d ≤ n
    · have hnd : ¬ d ∣ n - d := fun h => hdn ((Nat.dvd_sub_iff_left hle dvd_rfl).mp h)
      simp [hle, hnd]
    · simp [hle]

theorem coeff_geomFactor (a : ℝ) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    coeff n (geomFactor a d) = if d ∣ n then a ^ (n / d) else 0 := by
  rw [geomFactor_eq_mk a hd, PowerSeries.coeff_mk]

theorem constantCoeff_geomFactor (a : ℝ) {d : ℕ} (hd : 0 < d) :
    constantCoeff (geomFactor a d) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_geomFactor a hd 0]
  simp

theorem coeff_geomFactor_nonneg {a : ℝ} (ha : 0 ≤ a) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    0 ≤ coeff n (geomFactor a d) := by
  rw [coeff_geomFactor a hd n]
  split_ifs
  · exact pow_nonneg ha _
  · exact le_rfl

theorem coeff_geomFactor_eq_zero_of_lt (a : ℝ) {d n : ℕ} (hn0 : 0 < n) (hnd : n < d) :
    coeff n (geomFactor a d) = 0 := by
  rw [coeff_geomFactor a (lt_trans hn0 hnd) n]
  have hndvd : ¬ d ∣ n := Nat.not_dvd_of_pos_of_lt hn0 hnd
  simp [hndvd]

theorem rescale_geomFactor_one (u a : ℝ) :
    PowerSeries.rescale u (geomFactor a 1) = geomFactor (u * a) 1 := by
  ext n
  rw [PowerSeries.coeff_rescale, coeff_geomFactor a one_pos, coeff_geomFactor (u * a) one_pos]
  simp [mul_pow]

theorem expand_geomFactor (a : ℝ) {d : ℕ} (hd : 0 < d) :
    PowerSeries.expand d hd.ne' (geomFactor a 1) = geomFactor a d := by
  ext n
  rw [PowerSeries.coeff_expand, coeff_geomFactor a hd]
  split_ifs with h
  · rw [coeff_geomFactor a one_pos]
    simp
  · rfl

/-! ## Nonnegativity, monotonicity, and truncation for finite products -/

theorem coeff_mul_nonneg {f g : PowerSeries ℝ}
    (hf : ∀ k, 0 ≤ coeff k f) (hg : ∀ k, 0 ≤ coeff k g) (n : ℕ) :
    0 ≤ coeff n (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

theorem coeff_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ)
    (hf : ∀ i ∈ s, ∀ k, 0 ≤ coeff k (f i)) (n : ℕ) :
    0 ≤ coeff n (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeff_mul_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) n

theorem constantCoeff_prod_eq_one {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ)
    (hf0 : ∀ i ∈ s, constantCoeff (f i) = 1) :
    constantCoeff (∏ i ∈ s, f i) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one hf0

theorem coeff_le_coeff_mul_of_one {f g : PowerSeries ℝ}
    (hf : ∀ k, 0 ≤ coeff k f) (hg : ∀ k, 0 ≤ coeff k g) (hg0 : constantCoeff g = 1) (n : ℕ) :
    coeff n f ≤ coeff n (f * g) := by
  rw [PowerSeries.coeff_mul]
  have hmem : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (Nat.add_zero n)
  calc
    coeff n f = coeff n f * coeff 0 g := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_one]
    _ ≤ ∑ p ∈ Finset.antidiagonal n, coeff p.1 f * coeff p.2 g :=
      Finset.single_le_sum (fun p _ => mul_nonneg (hf p.1) (hg p.2)) hmem

theorem coeff_prod_mono {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → PowerSeries ℝ)
    (hf : ∀ i ∈ t, ∀ k, 0 ≤ coeff k (f i))
    (hf0 : ∀ i ∈ t, constantCoeff (f i) = 1) (n : ℕ) :
    coeff n (∏ i ∈ s, f i) ≤ coeff n (∏ i ∈ t, f i) := by
  rw [← Finset.prod_sdiff hst, mul_comm]
  exact coeff_le_coeff_mul_of_one
    (coeff_prod_nonneg s f fun i hi => hf i (hst hi))
    (coeff_prod_nonneg (t \ s) f fun i hi => hf i (Finset.sdiff_subset hi))
    (constantCoeff_prod_eq_one (t \ s) f fun i hi => hf0 i (Finset.sdiff_subset hi)) n

theorem coeff_mul_eq_of_eq_le {f₁ f₂ g₁ g₂ : PowerSeries ℝ} {n : ℕ}
    (hf : ∀ k ≤ n, coeff k f₁ = coeff k f₂) (hg : ∀ k ≤ n, coeff k g₁ = coeff k g₂) :
    coeff n (f₁ * g₁) = coeff n (f₂ * g₂) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hadd : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

theorem coeff_prod_eq_of_eq_le {ι : Type*} (s : Finset ι) (f g : ι → PowerSeries ℝ) {n : ℕ}
    (h : ∀ i ∈ s, ∀ k ≤ n, coeff k (f i) = coeff k (g i)) :
    coeff n (∏ i ∈ s, f i) = coeff n (∏ i ∈ s, g i) := by
  classical
  have hle : ∀ m ≤ n, coeff m (∏ i ∈ s, f i) = coeff m (∏ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty => intro m _; simp
    | insert a s ha ih =>
      intro m hm
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact coeff_mul_eq_of_eq_le
        (fun k hk => h a (Finset.mem_insert_self a s) k (le_trans hk hm))
        (fun k hk => ih (fun i hi j hj => h i (Finset.mem_insert_of_mem hi) j hj) k (le_trans hk hm))
  exact hle n le_rfl

theorem coeff_mul_eq_left_of_const_one {f g : PowerSeries ℝ} {n : ℕ}
    (hg0 : constantCoeff g = 1) (hg : ∀ k, 0 < k → k ≤ n → coeff k g = 0) :
    coeff n (f * g) = coeff n f := by
  have h1 : ∀ k ≤ n, coeff k g = coeff k (1 : PowerSeries ℝ) := by
    intro k hk
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0, map_one]
    | succ k =>
      rw [hg (k + 1) (Nat.succ_pos k) hk, PowerSeries.coeff_one]
      simp
  simpa using coeff_mul_eq_of_eq_le (f₁ := f) (f₂ := f) (g₁ := g) (g₂ := 1) (fun _ _ => rfl) h1

theorem coeff_prod_filter_eq_of_gt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℝ) {n : ℕ} (p : ι → Prop) [DecidablePred p]
    (h : ∀ i ∈ s, ¬ p i → constantCoeff (f i) = 1 ∧ ∀ k, 0 < k → k ≤ n → coeff k (f i) = 0) :
    coeff n (∏ i ∈ s, f i) = coeff n (∏ i ∈ s.filter p, f i) := by
  have hsub : s.filter p ⊆ s := Finset.filter_subset p s
  rw [← Finset.prod_sdiff hsub, mul_comm]
  have hrest : ∀ m ≤ n, coeff m (∏ i ∈ s \ s.filter p, f i) = coeff m (1 : PowerSeries ℝ) := by
    intro m hm
    have h1 : ∀ i ∈ s \ s.filter p, ∀ k ≤ m, coeff k (f i) = coeff k (1 : PowerSeries ℝ) := by
      intro i hi k hk
      have his : i ∈ s := (Finset.mem_sdiff.mp hi).1
      have hnp : ¬ p i := by
        intro hp
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨his, hp⟩)
      obtain ⟨h0, hpos⟩ := h i his hnp
      cases k with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, h0, map_one]
      | succ k =>
        rw [hpos (k + 1) (Nat.succ_pos k) (le_trans hk hm), PowerSeries.coeff_one]
        simp
    have heq := coeff_prod_eq_of_eq_le (s \ s.filter p) f (fun _ => 1) h1
    simpa using heq
  simpa using coeff_mul_eq_of_eq_le (f₁ := ∏ i ∈ s.filter p, f i) (f₂ := ∏ i ∈ s.filter p, f i)
    (g₁ := ∏ i ∈ s \ s.filter p, f i) (g₂ := 1) (fun _ _ => rfl) hrest

/-! ## Euler's `q`-exponential product identity -/

/-- Inverse `q`-Pochhammer symbol `∏_{r=1}^m (1 - u^r)⁻¹`. -/
noncomputable def qPochInv (u : ℝ) (m : ℕ) : ℝ :=
  ∏ r ∈ Finset.range m, (1 - u ^ (r + 1))⁻¹

/-- The `q`-exponential formal power series `∑_{m ≥ 0} qPochInv u m * X^m`. -/
noncomputable def qExpSeries (u : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (qPochInv u)

/-- Finite partial product `∏_{j=0}^{N-1} (1 - u^j X)⁻¹`. -/
noncomputable def qExpPartial (u : ℝ) (N : ℕ) : PowerSeries ℝ :=
  ∏ j ∈ Finset.range N, geomFactor (u ^ j) 1

theorem qPochInv_zero (u : ℝ) : qPochInv u 0 = 1 := by
  simp [qPochInv]

theorem qPochInv_succ (u : ℝ) (m : ℕ) :
    qPochInv u (m + 1) = qPochInv u m * (1 - u ^ (m + 1))⁻¹ := by
  unfold qPochInv
  rw [Finset.prod_range_succ]

theorem qPochInv_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (m : ℕ) :
    0 ≤ qPochInv u m := by
  unfold qPochInv
  refine Finset.prod_nonneg fun r _ => inv_nonneg.mpr ?_
  have hlt : u ^ (r + 1) < 1 := pow_lt_one₀ hu0 hu1 (Nat.succ_ne_zero r)
  linarith

theorem qExpPartial_functional_eq (u : ℝ) (N : ℕ) :
    (1 - X) * qExpPartial u N = (1 - C (u ^ N) * X) * PowerSeries.rescale u (qExpPartial u N) := by
  unfold qExpPartial
  rw [map_prod]
  have hresc : ∀ j : ℕ, PowerSeries.rescale u (geomFactor (u ^ j) 1) = geomFactor (u ^ (j + 1)) 1 := by
    intro j
    rw [rescale_geomFactor_one, pow_succ']
  simp_rw [hresc]
  cases N with
  | zero =>
    simp
  | succ N =>
    have hL : ∏ j ∈ Finset.range (N + 1), geomFactor (u ^ j) 1 =
        geomFactor 1 1 * ∏ j ∈ Finset.range N, geomFactor (u ^ (j + 1)) 1 := by
      rw [Finset.prod_range_succ']
      simp [mul_comm]
    have hR : ∏ j ∈ Finset.range (N + 1), geomFactor (u ^ (j + 1)) 1 =
        (∏ j ∈ Finset.range N, geomFactor (u ^ (j + 1)) 1) * geomFactor (u ^ (N + 1)) 1 := by
      rw [Finset.prod_range_succ]
    have hc1 : constantCoeff (1 - X : PowerSeries ℝ) ≠ 0 := by simp
    have hcN : constantCoeff (1 - C (u ^ (N + 1)) * X : PowerSeries ℝ) ≠ 0 := by simp
    have hmul1 : (1 - X : PowerSeries ℝ) * geomFactor 1 1 = 1 := by
      unfold geomFactor
      rw [map_one, one_mul, pow_one]
      exact PowerSeries.mul_inv_cancel (1 - X : PowerSeries ℝ) hc1
    have hmulN : (1 - C (u ^ (N + 1)) * X : PowerSeries ℝ) * geomFactor (u ^ (N + 1)) 1 = 1 := by
      unfold geomFactor
      rw [pow_one]
      exact PowerSeries.mul_inv_cancel (1 - C (u ^ (N + 1)) * X : PowerSeries ℝ) hcN
    rw [hL, ← mul_assoc, hmul1, one_mul, hR, mul_comm (∏ j ∈ Finset.range N, _),
      ← mul_assoc, hmulN, one_mul]

theorem coeff_qExpPartial_zero (u : ℝ) (N : ℕ) : coeff 0 (qExpPartial u N) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact constantCoeff_prod_eq_one _ _ fun j _ => constantCoeff_geomFactor (u ^ j) one_pos

theorem coeff_qExpPartial_succ (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (N m : ℕ) :
    coeff (m + 1) (qExpPartial u N) =
      ((1 - u ^ (N + m)) / (1 - u ^ (m + 1))) * coeff m (qExpPartial u N) := by
  have hfeq := congrArg (PowerSeries.coeff (m + 1)) (qExpPartial_functional_eq u N)
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul] at hfeq
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_rescale] at hfeq
  have hne : (1 : ℝ) - u ^ (m + 1) ≠ 0 := by
    have hlt : u ^ (m + 1) < 1 := pow_lt_one₀ hu0 hu1 (Nat.succ_ne_zero m)
    linarith
  have hpow : u ^ N * u ^ m = u ^ (N + m) := (pow_add u N m).symm
  have hlin : (1 - u ^ (m + 1)) * coeff (m + 1) (qExpPartial u N) =
      (1 - u ^ (N + m)) * coeff m (qExpPartial u N) := by
    rw [← hpow]
    linarith
  rw [div_mul_eq_mul_div, eq_div_iff hne]
  linarith

theorem coeff_qExpPartial (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (N m : ℕ) :
    coeff m (qExpPartial u N) =
      ∏ r ∈ Finset.range m, ((1 - u ^ (N + r)) / (1 - u ^ (r + 1))) := by
  induction m with
  | zero => simp [coeff_qExpPartial_zero]
  | succ m ih =>
    rw [coeff_qExpPartial_succ u hu0 hu1 N m, ih, Finset.prod_range_succ, mul_comm]

theorem tendsto_coeff_qExpPartial (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (m : ℕ) :
    Tendsto (fun N => coeff m (qExpPartial u N)) atTop (nhds (qPochInv u m)) := by
  have hfun : (fun N => coeff m (qExpPartial u N)) =
      fun N => ∏ r ∈ Finset.range m, ((1 - u ^ (N + r)) / (1 - u ^ (r + 1))) :=
    funext fun N => coeff_qExpPartial u hu0 hu1 N m
  rw [hfun]
  unfold qPochInv
  have hlim : ∀ r ∈ Finset.range m,
      Tendsto (fun N => (1 - u ^ (N + r)) / (1 - u ^ (r + 1))) atTop
        (nhds ((1 - u ^ (r + 1))⁻¹)) := by
    intro r _
    have hpow : Tendsto (fun N => u ^ (N + r)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N => u ^ N) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hu0 hu1
      simpa [pow_add, zero_mul] using h1.mul_const (u ^ r)
    have hsub : Tendsto (fun N => 1 - u ^ (N + r)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hpow
    simpa [one_div] using hsub.div_const (1 - u ^ (r + 1))
  exact tendsto_finsetProd (Finset.range m) hlim

theorem tendsto_coeff_qExpPartial_expand (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    {d : ℕ} (hd : 0 < d) (m : ℕ) :
    Tendsto (fun N => coeff m (∏ j ∈ Finset.range N, geomFactor (u ^ j) d)) atTop
      (nhds (coeff m (PowerSeries.expand d hd.ne' (qExpSeries u)))) := by
  have hprod : ∀ N, ∏ j ∈ Finset.range N, geomFactor (u ^ j) d =
      PowerSeries.expand d hd.ne' (qExpPartial u N) := by
    intro N
    unfold qExpPartial
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => (expand_geomFactor (u ^ j) hd).symm
  simp_rw [hprod, PowerSeries.coeff_expand]
  split_ifs with h
  · simpa [qExpSeries] using tendsto_coeff_qExpPartial u hu0 hu1 (m / d)
  · exact tendsto_const_nhds

/-! ## Bivariate recurrence linking nilpotent counts to `∏_{k=1}^M E(u; X^k)` -/

/-- Bivariate coefficient table for `G_M(x, z) = ∏_{k=1}^M E(u; x^k z)`:
`bivarQ u M n r` is `[x^n z^r] G_M(x, z)`. -/
noncomputable def bivarQ (u : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, n, r => if n = 0 ∧ r = 0 then 1 else 0
  | M + 1, n, r =>
      if r ≤ n then
        ∑ t ∈ Finset.range (r + 1), qPochInv u (r - t) * bivarQ u M (n - r) t
      else 0

theorem bivarQ_eq_zero_of_lt (u : ℝ) (M n r : ℕ) (h : n < r) : bivarQ u M n r = 0 := by
  cases M with
  | zero =>
    unfold bivarQ
    have : ¬ (n = 0 ∧ r = 0) := by omega
    simp [this]
  | succ M =>
    unfold bivarQ
    have : ¬ r ≤ n := by omega
    simp [this]

theorem bivarQ_zero_zero (u : ℝ) (M : ℕ) : bivarQ u M 0 0 = 1 := by
  induction M with
  | zero => simp [bivarQ]
  | succ M ih => simp [bivarQ, qPochInv_zero, ih]

theorem bivarQ_zero_of_pos (u : ℝ) (M n : ℕ) (hn : 0 < n) : bivarQ u M n 0 = 0 := by
  induction M with
  | zero =>
    unfold bivarQ
    simp [hn.ne']
  | succ M ih =>
    simp [bivarQ, qPochInv_zero, ih]

/-- Uniqueness of the nilpotent recurrence: if `a n r` satisfies the nilpotent
recurrence, then `bivarQ u M n r = a n r` for every `M ≥ n`. -/
theorem bivarQ_eq_of_recurrence (u : ℝ) (a : ℕ → ℕ → ℝ)
    (ha0 : a 0 0 = 1)
    (han0 : ∀ n, 0 < n → a n 0 = 0)
    (hagt : ∀ n r, n < r → a n r = 0)
    (harec : ∀ n r, 0 < n → 0 < r → r ≤ n →
      a n r = ∑ t ∈ Finset.range (r + 1), qPochInv u (r - t) * a (n - r) t) :
    ∀ n M r, n ≤ M → bivarQ u M n r = a n r := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M r hM
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [bivarQ_zero_zero, ha0]
      · rw [bivarQ_eq_zero_of_lt u M 0 r hr, hagt 0 r hr]
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [bivarQ_zero_of_pos u M n hn, han0 n hn]
      · by_cases hrn : r ≤ n
        · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
          unfold bivarQ
          simp only [hrn, ↓reduceIte]
          rw [harec n r hn hr hrn]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [ih (n - r) (by omega) M' t (by omega)]
        · have hlt : n < r := by omega
          rw [bivarQ_eq_zero_of_lt u M n r hlt, hagt n r hlt]

/-- Shifted product identity: for any shift `c : ℕ`, count `M : ℕ`, and degree `n : ℕ`,
`coeff n (∏ k < M, expand (c + k + 1) (qExpSeries u)) = ∑ r ≤ n, if c * r ≤ n then bivarQ u M (n - c * r) r else 0`. -/
theorem coeff_prod_expand_qExpSeries_shift (u : ℝ) :
    ∀ M c n,
      coeff n (∏ k ∈ Finset.range M,
          PowerSeries.expand (c + k + 1) (Nat.succ_ne_zero _) (qExpSeries u)) =
        ∑ r ∈ Finset.range (n + 1), if c * r ≤ n then bivarQ u M (n - c * r) r else 0 := by
  intro M
  induction M with
  | zero =>
    intro c n
    rw [Finset.prod_range_zero, PowerSeries.coeff_one]
    cases n with
    | zero => simp [bivarQ]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hcr
      · unfold bivarQ
        have hne : ¬ (n + 1 - c * r = 0 ∧ r = 0) := by
          rintro ⟨h1, rfl⟩
          simp at h1
        simp [hne]
      · rfl
  | succ M ih =>
    intro c n
    rw [Finset.prod_range_succ']
    have hshift : (∏ k ∈ Finset.range M,
        PowerSeries.expand (c + (k + 1) + 1) (Nat.succ_ne_zero _) (qExpSeries u)) =
      ∏ k ∈ Finset.range M,
        PowerSeries.expand ((c + 1) + k + 1) (Nat.succ_ne_zero _) (qExpSeries u) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      ext m
      have heq : c + (k + 1) + 1 = (c + 1) + k + 1 := by omega
      rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand, heq]
    rw [hshift, mul_comm, PowerSeries.coeff_mul]
    simp only [Nat.add_zero]
    -- Rewrite LHS using `coeff_expand` on the first factor and `ih (c + 1)` on the second.
    have hL :
        (∑ p ∈ Finset.antidiagonal n,
          coeff p.1 (PowerSeries.expand (c + 1) (Nat.succ_ne_zero c) (qExpSeries u)) *
          coeff p.2 (∏ k ∈ Finset.range M,
            PowerSeries.expand ((c + 1) + k + 1) (Nat.succ_ne_zero _) (qExpSeries u))) =
        ∑ s ∈ Finset.range (n + 1),
          if (c + 1) * s ≤ n then
            qPochInv u s *
              ∑ t ∈ Finset.range (n - (c + 1) * s + 1),
                if (c + 1) * t ≤ n - (c + 1) * s then
                  bivarQ u M (n - (c + 1) * s - (c + 1) * t) t
                else 0
          else 0 := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        coeff i (PowerSeries.expand (c + 1) (Nat.succ_ne_zero c) (qExpSeries u)) *
        coeff j (∏ k ∈ Finset.range M,
          PowerSeries.expand ((c + 1) + k + 1) (Nat.succ_ne_zero _) (qExpSeries u)))]
      -- Group the outer sum over `i ≤ n` by `i = (c + 1) * s`
      have h1 : ∀ i ∈ Finset.range (n + 1),
          coeff i (PowerSeries.expand (c + 1) (Nat.succ_ne_zero c) (qExpSeries u)) *
            coeff (n - i) (∏ k ∈ Finset.range M,
              PowerSeries.expand ((c + 1) + k + 1) (Nat.succ_ne_zero _) (qExpSeries u)) =
          if (c + 1) ∣ i then
            qPochInv u (i / (c + 1)) *
              ∑ t ∈ Finset.range (n - i + 1),
                if (c + 1) * t ≤ n - i then bivarQ u M (n - i - (c + 1) * t) t else 0
          else 0 := by
        intro i _
        rw [PowerSeries.coeff_expand]
        split_ifs with hd
        · rw [ih (c + 1) (n - i), qExpSeries, PowerSeries.coeff_mk]
        · simp
      rw [Finset.sum_congr rfl h1]
      symm
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ => (c + 1) * s) ?_ ?_ ?_ ?_
      · intro s hs
        rw [Finset.mem_filter, Finset.mem_range] at hs ⊢
        exact ⟨by omega, dvd_mul_right (c + 1) s⟩
      · intro s₁ _ s₂ _ h
        exact mul_left_cancel₀ (Nat.succ_ne_zero c) h
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨s, rfl⟩ := hi.2
        refine ⟨s, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range]
        have hsle : s ≤ (c + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos c)
        exact ⟨by omega, by omega⟩
      · intro s _
        rw [Nat.mul_div_cancel_left s (Nat.succ_pos c)]
    rw [hL]
    -- Expand both sides as double sums over `(s, t)` with `(c + 1) * (s + t) ≤ n`
    have hL2 :
        (∑ s ∈ Finset.range (n + 1),
          if (c + 1) * s ≤ n then
            qPochInv u s *
              ∑ t ∈ Finset.range (n - (c + 1) * s + 1),
                if (c + 1) * t ≤ n - (c + 1) * s then
                  bivarQ u M (n - (c + 1) * s - (c + 1) * t) t
                else 0
          else 0) =
        ∑ s ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (n + 1),
          if (c + 1) * (s + t) ≤ n then
            qPochInv u s * bivarQ u M (n - (c + 1) * (s + t)) t
          else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : (c + 1) * s ≤ n
      · simp only [hs, ↓reduceIte, Finset.mul_sum]
        have hsub : Finset.range (n - (c + 1) * s + 1) ⊆ Finset.range (n + 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun t _ => ?_
          have hcond : (c + 1) * t ≤ n - (c + 1) * s ↔ (c + 1) * (s + t) ≤ n := by
            rw [Nat.mul_add]; omega
          by_cases ht : (c + 1) * t ≤ n - (c + 1) * s
          · have hst : (c + 1) * (s + t) ≤ n := hcond.mp ht
            have hsub2 : n - (c + 1) * s - (c + 1) * t = n - (c + 1) * (s + t) := by
              rw [Nat.mul_add, Nat.sub_sub]
            simp [ht, hst, hsub2]
          · have hst : ¬ (c + 1) * (s + t) ≤ n := fun h => ht (hcond.mpr h)
            simp [ht, hst]
        · intro t _ htnot
          rw [Finset.mem_range] at htnot
          have hst : ¬ (c + 1) * (s + t) ≤ n := by
            have h1 : t ≤ (c + 1) * t := Nat.le_mul_of_pos_left t (Nat.succ_pos c)
            rw [Nat.mul_add]; omega
          simp [hst]
      · simp only [hs, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun t _ => ?_
        have hst : ¬ (c + 1) * (s + t) ≤ n := by rw [Nat.mul_add]; omega
        simp [hst]
    rw [hL2]
    -- Now rewrite RHS as the exact same double sum via `r = s + t`
    have hR :
        (∑ r ∈ Finset.range (n + 1), if c * r ≤ n then bivarQ u (M + 1) (n - c * r) r else 0) =
        ∑ r ∈ Finset.range (n + 1), ∑ t ∈ Finset.range (r + 1),
          if (c + 1) * r ≤ n then
            qPochInv u (r - t) * bivarQ u M (n - (c + 1) * r) t
          else 0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hcr : c * r ≤ n
      · simp only [hcr, ↓reduceIte]
        conv_lhs => unfold bivarQ
        have hcond : r ≤ n - c * r ↔ (c + 1) * r ≤ n := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        by_cases hrn : r ≤ n - c * r
        · have h1 : (c + 1) * r ≤ n := hcond.mp hrn
          have hsub : n - c * r - r = n - (c + 1) * r := by
            rw [Nat.add_mul, Nat.one_mul, Nat.sub_sub]
          simp only [hrn, h1, hsub, ↓reduceIte]
        · have h1 : ¬ (c + 1) * r ≤ n := fun h => hrn (hcond.mpr h)
          simp [hrn, h1]
      · have h1 : ¬ (c + 1) * r ≤ n := by rw [Nat.add_mul, Nat.one_mul]; omega
        simp [hcr, h1]
    rw [hR]
    -- Biject pairs `(s, t)` with `(c + 1) * (s + t) ≤ n` to `(r, t)` with `r = s + t` and `t ≤ r`
    rw [← Finset.sum_product']
    trans (∑ q ∈ (Finset.range (n + 1)).sigma (fun r => Finset.range (r + 1)),
      if (c + 1) * q.1 ≤ n then
        qPochInv u (q.1 - q.2) * bivarQ u M (n - (c + 1) * q.1) q.2
      else 0)
    · rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
        dsimp only
        have hsum : p.1 + p.2 ≤ (c + 1) * (p.1 + p.2) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
        exact ⟨⟨by omega, by omega⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        have ht : p₁.2 = p₂.2 := by simpa using congrArg Sigma.snd h
        have hr : p₁.1 + p₁.2 = p₂.1 + p₂.2 := by simpa using congrArg Sigma.fst h
        exact Prod.ext (by omega) ht
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
        refine ⟨(q.1 - q.2, q.2), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          dsimp only
          have hst : q.1 - q.2 + q.2 = q.1 := Nat.sub_add_cancel (by omega)
          exact ⟨⟨by omega, by omega⟩, by rw [hst]; exact hq.2⟩
        · ext
          · exact Nat.sub_add_cancel (by omega)
          · rfl
      · intro p _
        simp
    · exact Finset.sum_sigma _ _ _

/-- Main specialization at `c = 0`, `M = n`: for any recurrence solution `a`,
`coeff n (∏ k < n, expand (k + 1) (qExpSeries u)) = ∑ r ≤ n, a n r`. -/
theorem coeff_prod_expand_qExpSeries_eq_sum (u : ℝ) (a : ℕ → ℕ → ℝ)
    (ha0 : a 0 0 = 1)
    (han0 : ∀ n, 0 < n → a n 0 = 0)
    (hagt : ∀ n r, n < r → a n r = 0)
    (harec : ∀ n r, 0 < n → 0 < r → r ≤ n →
      a n r = ∑ t ∈ Finset.range (r + 1), qPochInv u (r - t) * a (n - r) t) (n : ℕ) :
    coeff n (∏ k ∈ Finset.range n,
        PowerSeries.expand (k + 1) (Nat.succ_ne_zero k) (qExpSeries u)) =
      ∑ r ∈ Finset.range (n + 1), a n r := by
  have h := coeff_prod_expand_qExpSeries_shift u n 0 n
  simp only [Nat.zero_add, zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact bivarQ_eq_of_recurrence u a ha0 han0 hagt harec n n r le_rfl

/-- For `0 ≤ u < 1` and `d > 0`, as `J → ∞` the coefficients of
`∏ k < M, ∏ j < J, (1 - u ^ j * X ^ (d * (k + 1)))⁻¹` tend to those of
`∏ k < M, expand (d * (k + 1)) (qExpSeries u)`. -/
theorem tendsto_coeff_nilp_double_prod (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    {d : ℕ} (hd : 0 < d) (M n : ℕ) :
    Tendsto
      (fun J => coeff n (∏ k ∈ Finset.range M,
        ∏ j ∈ Finset.range J, geomFactor (u ^ j) (d * (k + 1))))
      atTop
      (nhds (coeff n (∏ k ∈ Finset.range M,
        PowerSeries.expand (d * (k + 1)) (Nat.mul_ne_zero hd.ne' (Nat.succ_ne_zero k))
          (qExpSeries u)))) := by
  have hgen : ∀ m, Tendsto
      (fun J => coeff m (∏ k ∈ Finset.range M,
        ∏ j ∈ Finset.range J, geomFactor (u ^ j) (d * (k + 1))))
      atTop
      (nhds (coeff m (∏ k ∈ Finset.range M,
        PowerSeries.expand (d * (k + 1)) (Nat.mul_ne_zero hd.ne' (Nat.succ_ne_zero k))
          (qExpSeries u)))) := by
    induction M with
    | zero =>
      intro m
      simp only [Finset.prod_range_zero]
      exact tendsto_const_nhds
    | succ M ih =>
      intro m
      simp_rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
      refine tendsto_finsetSum _ fun p _ => ?_
      exact (ih p.1).mul (tendsto_coeff_qExpPartial_expand u hu0 hu1
        (Nat.mul_pos hd (Nat.succ_pos M)) p.2)
  exact hgen n

end WeylTransferFiniteFields.Proofs.FeitFine
