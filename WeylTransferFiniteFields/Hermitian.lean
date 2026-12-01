/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.TwoByTwo
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The Hermitian `2 × 2` count in characteristic `2`

Direct proof of Corollary 12. Let `K` have `q ^ 2`
elements, `ringChar K = 2`, `A^* = (A.map (· ^ q))ᵀ` and `N x = x * x ^ q`.
* `A * A^* - A^* * A = 1` iff `A 1 1 = A 0 0` and `N (A 0 1) - N (A 1 0) = 1`
  (if the diagonal is not constant, the off-diagonal equations force
  `N (A 0 1) = N (A 1 0)`).
* Every value `y ≠ 0` with `y ^ q = y` has exactly `q + 1` preimages under
  `N` (each fibre has at most `q + 1` points by root counting, and the
  `q ^ 2 - 1` nonzero points fill at most `q - 1` fibres).
* Hence `#{(b, c) : N b - N c = 1} = (q + 1) + (q ^ 2 - q - 1) (q + 1)
  = q (q ^ 2 - 1)` and `H_2 = q ^ 2 * q (q ^ 2 - 1)`.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs

open Matrix Finset

variable {K : Type} [Field K] [Fintype K]

/-- If `|K| = q ^ 2` and `ringChar K = 2` then `q` is a power of `2`. -/
theorem exists_two_pow_of_card_eq_sq {q : ℕ} (hq : Fintype.card K = q ^ 2)
    (hp : ringChar K = 2) : ∃ k, q = 2 ^ k := by
  have : CharP K 2 := ringChar.of_eq hp
  obtain ⟨n, -, hn⟩ := FiniteField.card K 2
  have hdvd : q ∣ 2 ^ (n : ℕ) := by
    rw [← hn, hq]
    exact dvd_pow_self q two_ne_zero
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  exact ⟨k, hk⟩

/-- `x ↦ x ^ q` is additive. -/
theorem sub_pow_q {q : ℕ} (hq : Fintype.card K = q ^ 2) (hp : ringChar K = 2)
    (x y : K) : (x - y) ^ q = x ^ q - y ^ q := by
  have : CharP K 2 := ringChar.of_eq hp
  obtain ⟨k, rfl⟩ := exists_two_pow_of_card_eq_sq hq hp
  rw [sub_pow_char_pow]

/-- The norm `x * x ^ q` is fixed by `y ↦ y ^ q`. -/
theorem norm_pow_q {q : ℕ} (hq : Fintype.card K = q ^ 2) (x : K) :
    (x * x ^ q) ^ q = x * x ^ q := by
  rw [mul_pow, ← pow_mul, ← sq, ← hq, FiniteField.pow_card, mul_comm]

/-- `q ≥ 2`. -/
theorem two_le_of_card_eq_sq {q : ℕ} (hq : Fintype.card K = q ^ 2) :
    2 ≤ q := by
  have h : 1 < q ^ 2 := hq ▸ Fintype.one_lt_card
  by_contra hlt
  simp only [not_le] at hlt
  interval_cases q <;> simp at h

/-- In characteristic `2`, `A * A^* - A^* * A = 1` for a `2 × 2` matrix iff
its diagonal is constant and `N (A 0 1) - N (A 1 0) = 1`. -/
theorem herm_weyl_two_iff {q : ℕ} (hq : Fintype.card K = q ^ 2)
    (hp : ringChar K = 2) (A : Matrix (Fin 2) (Fin 2) K) :
    A * (A.map (fun x => x ^ q))ᵀ - (A.map (fun x => x ^ q))ᵀ * A = 1 ↔
      A 1 1 = A 0 0 ∧ A 0 1 * A 0 1 ^ q - A 1 0 * A 1 0 ^ q = 1 := by
  have h2 := two_eq_zero_of_ringChar hp
  constructor
  · intro h
    have E00 := congrFun (congrFun h 0) 0
    have E01 := congrFun (congrFun h 0) 1
    have E10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at E00 E01 E10
    refine ⟨?_, by linear_combination E00⟩
    by_contra hne
    have hα : A 0 0 - A 1 1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hγ : A 0 0 ^ q - A 1 1 ^ q ≠ 0 := by
      rw [← sub_pow_q hq hp]
      exact pow_ne_zero _ hα
    have key : (A 0 1 * A 0 1 ^ q - A 1 0 * A 1 0 ^ q) *
        ((A 0 0 - A 1 1) * (A 0 0 ^ q - A 1 1 ^ q)) = 0 := by
      linear_combination (-(A 1 0 * (A 0 0 ^ q - A 1 1 ^ q))) * E01 +
        (-(A 0 1 * (A 0 0 ^ q - A 1 1 ^ q))) * E10
    rcases mul_eq_zero.1 key with h0 | h0
    · exact one_ne_zero (show (1 : K) = 0 by linear_combination h0 - E00)
    · exact mul_ne_zero hα hγ h0
  · rintro ⟨hd, hN⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination hN
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hd]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hd]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hd]
      linear_combination (-1 : K) * hN - h2

/-- The solutions are parametrised by the diagonal entry and the pair
`(A 0 1, A 1 0)`. -/
def hermWeylTwoEquiv {q : ℕ} (hq : Fintype.card K = q ^ 2)
    (hp : ringChar K = 2) :
    {A : Matrix (Fin 2) (Fin 2) K //
        A * (A.map (fun x => x ^ q))ᵀ - (A.map (fun x => x ^ q))ᵀ * A = 1} ≃
      K × {bc : K × K // bc.1 * bc.1 ^ q - bc.2 * bc.2 ^ q = 1} where
  toFun A := (A.1 0 0, ⟨(A.1 0 1, A.1 1 0), ((herm_weyl_two_iff hq hp _).1 A.2).2⟩)
  invFun x := ⟨!![x.1, x.2.1.1; x.2.1.2, x.1],
    (herm_weyl_two_iff hq hp _).2 ⟨by simp, by simpa using x.2.2⟩⟩
  left_inv A := by
    obtain ⟨hd, -⟩ := (herm_weyl_two_iff hq hp A.1).1 A.2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd]
  right_inv x := by
    obtain ⟨a, ⟨b, c⟩, h⟩ := x
    simp

variable [DecidableEq K]

/-- The number of `c` with `c * c ^ q = y`. -/
def normFibre (q : ℕ) (y : K) : ℕ :=
  (univ.filter (fun c : K => c * c ^ q = y)).card

/-- Every norm fibre has at most `q + 1` points. -/
theorem normFibre_le (q : ℕ) (y : K) : normFibre q y ≤ q + 1 := by
  have hsub : univ.filter (fun c : K => c * c ^ q = y) ⊆
      (Polynomial.nthRoots (q + 1) y).toFinset := by
    intro c hc
    rw [mem_filter] at hc
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega), pow_succ']
    exact hc.2
  exact (card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

/-- The fixed points `y ≠ 0`, `y ^ q = y` of the `q`-power map. -/
def fixedUnits (q : ℕ) : Finset K := univ.filter (fun y : K => y ≠ 0 ∧ y ^ q = y)

theorem card_fixedUnits_le {q : ℕ} (hq : Fintype.card K = q ^ 2) :
    (fixedUnits q : Finset K).card ≤ q - 1 := by
  have hq2 := two_le_of_card_eq_sq hq
  have hsub : (fixedUnits q : Finset K) ⊆
      (Polynomial.nthRoots (q - 1) (1 : K)).toFinset := by
    intro y hy
    simp only [fixedUnits, mem_filter, mem_univ, true_and] at hy
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]
    apply mul_right_cancel₀ hy.1
    rw [pow_sub_one_mul (by omega), hy.2, one_mul]
  exact (card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

/-- The nonzero points are partitioned by their norms, which lie in
`fixedUnits q`. -/
theorem sum_normFibre {q : ℕ} (hq : Fintype.card K = q ^ 2) :
    ∑ y ∈ (fixedUnits q : Finset K), normFibre q y = q ^ 2 - 1 := by
  have hq2 := two_le_of_card_eq_sq hq
  have hmaps : ∀ x ∈ univ.filter (fun x : K => x ≠ 0),
      x * x ^ q ∈ (fixedUnits q : Finset K) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [fixedUnits, mem_filter, mem_univ, true_and]
    exact ⟨mul_ne_zero hx (pow_ne_zero _ hx), norm_pow_q hq x⟩
  have hcard := card_eq_sum_card_fiberwise hmaps
  have hs : (univ.filter (fun x : K => x ≠ 0)).card = q ^ 2 - 1 := by
    rw [filter_ne' univ (0 : K), card_erase_of_mem (mem_univ _), card_univ, hq]
  rw [hs] at hcard
  rw [hcard]
  apply sum_congr rfl
  intro y hy
  simp only [fixedUnits, mem_filter, mem_univ, true_and] at hy
  unfold normFibre
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro x _
  constructor
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    apply hy.1
    rw [← h]
    simp
  · exact fun h => h.2

/-- Every `y ≠ 0` with `y ^ q = y` has exactly `q + 1` norm preimages. -/
theorem normFibre_eq {q : ℕ} (hq : Fintype.card K = q ^ 2) {y : K}
    (hy : y ∈ fixedUnits q) : normFibre q y = q + 1 := by
  have hq2 := two_le_of_card_eq_sq hq
  have hle : ∀ y ∈ (fixedUnits q : Finset K), normFibre q y ≤ q + 1 :=
    fun y _ => normFibre_le q y
  have hS := card_fixedUnits_le (K := K) hq
  have hsq : (q - 1) * (q + 1) = q ^ 2 - 1 := by
    have h := Nat.mul_self_sub_mul_self_eq q 1
    rw [Nat.mul_one, ← sq] at h
    rw [h, mul_comm]
  have hge : ∑ y ∈ (fixedUnits q : Finset K), (q + 1) ≤
      ∑ y ∈ (fixedUnits q : Finset K), normFibre q y := by
    rw [sum_const, smul_eq_mul, sum_normFibre hq, ← hsq]
    exact Nat.mul_le_mul_right _ hS
  have heq := le_antisymm (sum_le_sum hle) hge
  exact (sum_eq_sum_iff_of_le hle).1 heq y hy

/-- `#{(b, c) : N b - N c = 1} = q (q ^ 2 - 1)`. -/
theorem card_norm_diff_eq_one {q : ℕ} (hq : Fintype.card K = q ^ 2)
    (hp : ringChar K = 2) :
    (Fintype.card {bc : K × K // bc.1 * bc.1 ^ q - bc.2 * bc.2 ^ q = 1} : ℤ) =
      (q : ℤ) * ((q : ℤ) ^ 2 - 1) := by
  have hq2 := two_le_of_card_eq_sq hq
  have hq0 : q ≠ 0 := by omega
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun b c : K => b * b ^ q - c * c ^ q = 1)), Fintype.card_sigma]
  have hterm : ∀ b : K, Fintype.card {c : K // b * b ^ q - c * c ^ q = 1} =
      if b * b ^ q = 1 then 1 else q + 1 := by
    intro b
    rw [Fintype.card_subtype]
    have hf : univ.filter (fun c : K => b * b ^ q - c * c ^ q = 1) =
        univ.filter (fun c : K => c * c ^ q = b * b ^ q - 1) := by
      apply filter_congr
      intro c _
      constructor <;> intro h <;> linear_combination (-1 : K) * h
    rw [hf]
    split_ifs with hb
    · rw [hb, sub_self, card_eq_one]
      refine ⟨0, ?_⟩
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact (pow_eq_zero_iff hq0).1 h
      · rintro rfl
        simp [hq0]
    · apply normFibre_eq hq
      simp only [fixedUnits, mem_filter, mem_univ, true_and]
      refine ⟨sub_ne_zero.2 hb, ?_⟩
      rw [sub_pow_q hq hp, one_pow, norm_pow_q hq]
  simp_rw [hterm]
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  have h1 : (univ.filter (fun b : K => b * b ^ q = 1)).card = q + 1 := by
    apply normFibre_eq hq
    simp [fixedUnits]
  have hsplit := card_filter_add_card_filter_not
    (s := (univ : Finset K)) (fun b : K => b * b ^ q = 1)
  rw [card_univ, hq, h1] at hsplit
  rw [h1]
  have hz : ((univ.filter (fun b : K => ¬ b * b ^ q = 1)).card : ℤ) =
      (q : ℤ) ^ 2 - (q + 1) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hsplit
    push_cast at this
    linear_combination this
  push_cast
  rw [hz]
  ring

/-- Corollary 12 for `p = 2`: `H_2(q) = q ^ 3 (q ^ 2 - 1)`. -/
theorem card_herm_weyl_two (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (q : ℕ) (hq : Fintype.card K = q ^ 2) (hp : ringChar K = 2) :
    (Fintype.card {A : Matrix (Fin 2) (Fin 2) K //
        A * (A.map (fun x => x ^ q))ᵀ - (A.map (fun x => x ^ q))ᵀ * A = 1} :
        ℤ) = (q : ℤ) ^ 3 * ((q : ℤ) ^ 2 - 1) := by
  rw [Fintype.card_congr (hermWeylTwoEquiv hq hp), Fintype.card_prod]
  push_cast
  rw [card_norm_diff_eq_one hq hp, hq]
  push_cast
  ring

end WeylTransferFiniteFields.Proofs
