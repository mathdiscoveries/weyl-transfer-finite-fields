/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The substitution `x = u ^ p` on power series

Generic facts behind the series transfers (Corollaries 13 and 14, Proposition 23):

* `coeff_transfer` takes `p > 0` and `a,b,g,g' : ℕ → ℕ` with `g,g'` everywhere positive.
  Suppose `a` vanishes off multiples of `p`, `a 0 / g 0 = b 0 / g' 0` in `ℝ` and
  `a (p * m) * g' m = g (p * m) * b m` for `m ≥ 1`. Then in `ℝ` the ratio
  `a n / g n` equals `b (n / p) / g' (n / p)` if `p ∣ n` and zero otherwise.
* `expand_inv`, `expand_factor`: `expand p` (the substitution `x ↦ x ^ p`)
  commutes with inverses of series with nonzero constant term and sends the
  factor `(1 - a x ^ (k + 1))⁻¹` to `(1 - a x ^ (p (k + 1)))⁻¹`;
* `tendsto_expand_iff`: the finite partial products of a family converge
  coefficientwise to `S` exactly when the partial products of the expanded
  family converge coefficientwise to the expansion of `S`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs.Series

open PowerSeries Filter Topology

/-- If `a n = 0` off multiples of `p`, `a 0 / g 0 = b 0 / g' 0`, and
`a (p m) * g' m = g (p m) * b m` for `m ≥ 1`, with all `g`, `g'` positive,
then `a n / g n = [p ∣ n] · b (n / p) / g' (n / p)` for every `n`. -/
theorem coeff_transfer (p : ℕ) (hp : 0 < p) (a b g g' : ℕ → ℕ)
    (hg : ∀ n, 0 < g n) (hg' : ∀ m, 0 < g' m)
    (hzero : ∀ n, ¬ p ∣ n → a n = 0)
    (h0 : (a 0 : ℝ) / g 0 = (b 0 : ℝ) / g' 0)
    (htr : ∀ m, 0 < m → a (p * m) * g' m = g (p * m) * b m) (n : ℕ) :
    (a n : ℝ) / g n =
      if p ∣ n then (b (n / p) : ℝ) / g' (n / p) else 0 := by
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left m hp]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simpa using h0
    · have hgm : (g (p * m) : ℝ) ≠ 0 := by exact_mod_cast (hg _).ne'
      have hg'm : (g' m : ℝ) ≠ 0 := by exact_mod_cast (hg' _).ne'
      have hq : (a (p * m) : ℝ) * g' m = g (p * m) * b m := by
        exact_mod_cast htr m hm
      rw [div_eq_div_iff hgm hg'm, hq, mul_comm]
  · rw [hzero n hdvd]
    simp

/-- `expand p` commutes with inverses of series with nonzero constant term. -/
theorem expand_inv (p : ℕ) (hp : p ≠ 0) (φ : PowerSeries ℝ)
    (h : constantCoeff φ ≠ 0) : expand p hp φ⁻¹ = (expand p hp φ)⁻¹ := by
  have hc : constantCoeff (expand p hp φ) ≠ 0 := by
    rwa [constantCoeff_expand]
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc, ← map_mul,
    PowerSeries.inv_mul_cancel φ h, map_one]

theorem constantCoeff_factor (a : ℝ) (k : ℕ) :
    constantCoeff (1 - C a * X ^ (k + 1) : PowerSeries ℝ) = 1 := by
  rw [map_sub, map_one, map_mul, constantCoeff_C, map_pow, constantCoeff_X,
    zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero]

/-- `expand p` sends `(1 - a x ^ (k + 1))⁻¹` to `(1 - a x ^ (p (k + 1)))⁻¹`. -/
theorem expand_factor (p : ℕ) (hp : p ≠ 0) (a : ℝ) (k : ℕ) :
    expand p hp ((1 - C a * X ^ (k + 1))⁻¹) =
      (1 - C a * X ^ (p * (k + 1)))⁻¹ := by
  rw [expand_inv p hp (1 - C a * X ^ (k + 1))
    (by rw [constantCoeff_factor]; exact one_ne_zero)]
  congr 1
  rw [map_sub, map_one, map_mul, expand_C, map_pow, expand_X, ← pow_mul]

/-- Coefficientwise convergence of partial products is unchanged by the
substitution `x = u ^ p`. -/
theorem tendsto_expand_iff {ι : Type} (p : ℕ) (hp : p ≠ 0)
    (f : ι → PowerSeries ℝ) (S : PowerSeries ℝ) :
    (∀ n : ℕ, Tendsto (fun s : Finset ι => coeff n (∏ i ∈ s, expand p hp (f i)))
        atTop (𝓝 (coeff n (expand p hp S)))) ↔
      ∀ n : ℕ, Tendsto (fun s : Finset ι => coeff n (∏ i ∈ s, f i)) atTop
        (𝓝 (coeff n S)) := by
  have key : ∀ s : Finset ι,
      ∏ i ∈ s, expand p hp (f i) = expand p hp (∏ i ∈ s, f i) :=
    fun s => (map_prod (expand p hp) f s).symm
  simp only [key]
  constructor
  · intro h m
    have hm := h (p * m)
    simp only [coeff_expand_mul] at hm
    exact hm
  · intro h n
    simp only [coeff_expand]
    by_cases hd : p ∣ n
    · simp only [hd, ↓reduceIte]
      exact h (n / p)
    · simp only [hd, ↓reduceIte]
      exact tendsto_const_nhds

end WeylTransferFiniteFields.Proofs.Series
