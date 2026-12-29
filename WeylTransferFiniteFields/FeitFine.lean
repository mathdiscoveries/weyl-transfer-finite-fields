/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeylTransferFiniteFields.PrimaryDecomp

@[expose] public section

/-!
# Unconditional pure-kernel proof of the Feit–Fine (1960) generating-series product

Combines the four elementary modules:
1. `QSeries`: Euler `q`-exponential product and nilpotent bivariate recurrence;
2. `NilpotentPairs`: image-filtration recurrence for commuting pairs whose first matrix is nilpotent;
3. `HenselTransfer`: Hensel lift `K[T]/(T^e) ≃ₐ[F] F[X]/(P^e)` and `GL_e(K)`-torsor;
4. `PrimaryDecomp`: Cayley–Hamilton + CRT primary decomposition and finite-field zeta identity.

Proves unconditionally for every finite field `F`:

```
  ∀ n : ℕ,
    Tendsto (fun s : Finset (ℕ × ℕ) =>
        PowerSeries.coeff n (∏ ij ∈ s,
          (1 - C ((Fintype.card F : ℝ) ^ ((1 : ℤ) - ij.2)) * X ^ (ij.1 + 1))⁻¹))
      atTop
      (nhds ((Fintype.card {CD : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F //
        CD.1 * CD.2 = CD.2 * CD.1} : ℝ) / (Fintype.card (GL (Fin n) F) : ℝ)))
```

which directly discharges `FeitFineHyp F` and makes Corollary 13
(`weylSeries_isProdExpansion_unconditional`) unconditional in pure-kernel Lean 4.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields.Proofs.FeitFine

open Matrix LinearMap Module Finset PowerSeries Filter Topology

section FeitFineMain

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Product of `tendsto` on coefficients `≤ n` over a finite set of power series. -/
theorem tendsto_coeff_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → PowerSeries ℝ) (g : ι → PowerSeries ℝ) (n : ℕ)
    (h : ∀ i ∈ s, ∀ m ≤ n, Tendsto (fun J => PowerSeries.coeff m (f i J)) atTop
      (nhds (PowerSeries.coeff m (g i)))) :
    ∀ m ≤ n, Tendsto (fun J => PowerSeries.coeff m (∏ i ∈ s, f i J)) atTop
      (nhds (PowerSeries.coeff m (∏ i ∈ s, g i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m _
    simp only [Finset.prod_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    intro m hm
    simp_rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
    refine tendsto_finsetSum _ fun p hp => ?_
    have hadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    exact (h a (Finset.mem_insert_self a s) p.1 (by omega)).mul
      (ih (fun i hi k hk => h i (Finset.mem_insert_of_mem hi) k hk) p.2 (by omega))

/-- For any `M ≥ e`, dropping factors `k ≥ e` in `∏ k < M, expand (k + 1) (qExpSeries u)`
does not change the `e`-th coefficient. -/
theorem coeff_prod_expand_qExpSeries_eq_of_ge (u : ℝ) {e M : ℕ} (hM : e ≤ M) :
    PowerSeries.coeff e (∏ k ∈ Finset.range M,
        PowerSeries.expand (k + 1) (Nat.succ_ne_zero k) (qExpSeries u)) =
      PowerSeries.coeff e (∏ k ∈ Finset.range e,
        PowerSeries.expand (k + 1) (Nat.succ_ne_zero k) (qExpSeries u)) := by
  have hfilt : (Finset.range M).filter (fun k => k < e) = Finset.range e := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← hfilt]
  exact coeff_prod_filter_eq_of_gt (Finset.range M) _ (fun k => k < e) fun k _ hge => by
    have hke : e ≤ k := by omega
    refine ⟨?_, ?_⟩
    · rw [PowerSeries.constantCoeff_expand, qExpSeries, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_mk, qPochInv_zero]
    · intro m hm0 hme
      rw [PowerSeries.coeff_expand]
      have hndvd : ¬ (k + 1) ∣ m := Nat.not_dvd_of_pos_of_lt hm0 (by omega)
      simp [hndvd]

/-- Local Euler factor at a monic irreducible `P : IrrLe F n` truncated to `k < n`. -/
noncomputable def localNilpSeries (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (P : IrrLe F n) : PowerSeries ℝ :=
  ∏ k ∈ Finset.range n,
    PowerSeries.expand (P.1.natDegree * (k + 1))
      (Nat.mul_ne_zero P.2.2.1.natDegree_pos.ne' (Nat.succ_ne_zero k))
      (qExpSeries (((Fintype.card F : ℝ) ^ P.1.natDegree)⁻¹))

theorem localNilpSeries_eq_expand {n : ℕ} (P : IrrLe F n) :
    localNilpSeries F P =
      PowerSeries.expand P.1.natDegree P.2.2.1.natDegree_pos.ne'
        (∏ k ∈ Finset.range n,
          PowerSeries.expand (k + 1) (Nat.succ_ne_zero k)
            (qExpSeries (((Fintype.card F : ℝ) ^ P.1.natDegree)⁻¹))) := by
  unfold localNilpSeries
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  ext m
  rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand]
  by_cases hd : P.1.natDegree ∣ m
  · obtain ⟨r, rfl⟩ := hd
    have hpos := P.2.2.1.natDegree_pos
    rw [Nat.mul_div_cancel_left r hpos, PowerSeries.coeff_expand]
    have hdvd_iff : P.1.natDegree * (k + 1) ∣ P.1.natDegree * r ↔ (k + 1) ∣ r :=
      mul_dvd_mul_iff_left hpos.ne'
    by_cases hkr : (k + 1) ∣ r
    · have hm : P.1.natDegree * (k + 1) ∣ P.1.natDegree * r := hdvd_iff.mpr hkr
      simp only [dvd_mul_right, hm, hkr, ↓reduceIte]
      rw [Nat.mul_div_mul_left r (k + 1) hpos]
    · have hm : ¬ P.1.natDegree * (k + 1) ∣ P.1.natDegree * r := fun h => hkr (hdvd_iff.mp h)
      simp [hm, hkr]
  · have hm : ¬ P.1.natDegree * (k + 1) ∣ m := fun h => hd (dvd_trans (dvd_mul_right _ _) h)
    simp [hd, hm]

/-- For `e ≤ n`, the `(deg(P) * e)`-th coefficient of `localNilpSeries F P` equals
`primCommCount F P e / |GL_{deg(P) * e}(F)|`. -/
theorem coeff_localNilpSeries_mul {n : ℕ} (P : IrrLe F n) {e : ℕ} (he : e ≤ n) :
    PowerSeries.coeff (P.1.natDegree * e) (localNilpSeries F P) =
      (primCommCount F P.1 e : ℝ) / (Fintype.card (GL (Fin (P.1.natDegree * e)) F) : ℝ) := by
  classical
  have hpos := P.2.2.1.natDegree_pos
  rw [localNilpSeries_eq_expand, PowerSeries.coeff_expand]
  simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left e hpos]
  rw [coeff_prod_expand_qExpSeries_eq_of_ge _ he]
  let _ : Fact (Irreducible P.1) := ⟨P.2.2.1⟩
  let K := AdjoinRoot P.1
  let _ : Fintype K := Fintype.ofEquiv (Fin P.1.natDegree → F)
    (AdjoinRoot.powerBasisAux' P.2.1).equivFun.toEquiv.symm
  let _ : DecidableEq K := Classical.decEq _
  have hcardK : (Fintype.card K : ℝ) = (Fintype.card F : ℝ) ^ P.1.natDegree := by
    have hnat : Fintype.card K = Fintype.card F ^ P.1.natDegree := by
      rw [← Nat.card_eq_fintype_card]
      exact card_adjoinRoot_monic P.2.1
    exact_mod_cast hnat
  rw [← hcardK, ← nilpCommTotal_div_card_GL (F := K) e]
  have htr := primCommCount_mul_card_GL (F := F) P.2.1 P.2.2.1 e
  have hGLK_ne : (Fintype.card (GL (Fin e) K) : ℝ) ≠ 0 := by
    exact_mod_cast (card_GL_field_pos (F := K) e).ne'
  have hGLF_ne : (Fintype.card (GL (Fin (P.1.natDegree * e)) F) : ℝ) ≠ 0 := by
    exact_mod_cast (card_GL_field_pos (F := F) (P.1.natDegree * e)).ne'
  rw [div_eq_div_iff hGLK_ne hGLF_ne]
  have hcast : (primCommCount F P.1 e : ℝ) * (Fintype.card (GL (Fin e) K) : ℝ) =
      (Fintype.card (GL (Fin (P.1.natDegree * e)) F) : ℝ) * (nilpCommTotal K e : ℝ) := by
    exact_mod_cast htr
  linarith

/-- Product of `localNilpSeries F P` over `P : IrrLe F n` has `n`-th coefficient equal to
`C_n(F) / |GL_n(F)|`. -/
theorem coeff_prod_localNilpSeries (n : ℕ) :
    PowerSeries.coeff n (∏ P : IrrLe F n, localNilpSeries F P) =
      (Fintype.card {AB : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F //
          AB.1 * AB.2 = AB.2 * AB.1} : ℝ) / (Fintype.card (GL (Fin n) F) : ℝ) := by
  classical
  let inner (P : IrrLe F n) : PowerSeries ℝ :=
    ∏ k ∈ Finset.range n,
      PowerSeries.expand (k + 1) (Nat.succ_ne_zero k)
        (qExpSeries (((Fintype.card F : ℝ) ^ P.1.natDegree)⁻¹))
  have hd_pos : ∀ P ∈ (Finset.univ : Finset (IrrLe F n)), 0 < P.1.natDegree :=
    fun P _ => P.2.2.1.natDegree_pos
  have hf_supp : ∀ P ∈ (Finset.univ : Finset (IrrLe F n)), ∀ u,
      PowerSeries.coeff u (localNilpSeries F P) =
        if P.1.natDegree ∣ u then
          PowerSeries.coeff (u / P.1.natDegree) (inner P)
        else 0 := by
    intro P _ u
    rw [localNilpSeries_eq_expand, PowerSeries.coeff_expand]
  rw [coeff_prod_of_supported_mul Finset.univ (localNilpSeries F)
    (fun P m => PowerSeries.coeff m (inner P)) (fun P => P.1.natDegree) hd_pos hf_supp n]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [commutingCard_div_card_GL_eq_sum_primary (F := F) n]
  let S := (Fintype.piFinset fun _ : IrrLe F n => Finset.range (n + 1)).filter
    (fun e => ∑ P : IrrLe F n, P.1.natDegree * e P = n)
  let ExpN := {e : IrrLe F n → ℕ // ∑ P : IrrLe F n, P.1.natDegree * e P = n}
  refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro e₁ _ e₂ _ h; exact congrArg Subtype.val h
  · intro ⟨e, he⟩ _
    refine ⟨e, ?_, rfl⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun P => ?_, he⟩
    rw [Finset.mem_range]
    have hle : P.1.natDegree * e P ≤ ∑ Q : IrrLe F n, Q.1.natDegree * e Q :=
      Finset.single_le_sum (f := fun Q : IrrLe F n => Q.1.natDegree * e Q)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ P)
    have hpos : 1 ≤ P.1.natDegree := P.2.2.1.natDegree_pos
    have heP : e P ≤ P.1.natDegree * e P := Nat.le_mul_of_pos_left (e P) hpos
    omega
  · intro e he
    refine Finset.prod_congr rfl fun P _ => ?_
    have he_le : e P ≤ n := by
      have hmem := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp he).1) P
      rw [Finset.mem_range] at hmem
      omega
    have h1 := coeff_localNilpSeries_mul (F := F) P he_le
    rw [localNilpSeries_eq_expand, PowerSeries.coeff_expand] at h1
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left (e P) P.2.2.1.natDegree_pos] at h1
    exact h1

/-- Rectangular Feit–Fine partial product `∏_{i < n} ∏_{j < J} (1 - q^(1-j) X^(i+1))⁻¹`. -/
noncomputable def feitFineRect (F : Type*) [Field F] [Fintype F] (n J : ℕ) : PowerSeries ℝ :=
  ∏ ij ∈ Finset.range n ×ˢ Finset.range J,
    geomFactor ((Fintype.card F : ℝ) ^ ((1 : ℤ) - ij.2)) (ij.1 + 1)

private lemma coeff_feitFineRect_eq (n J : ℕ) :
    PowerSeries.coeff n (feitFineRect F n J) =
      PowerSeries.coeff n
        (∏ P : IrrLe F n,
          ∏ i ∈ Finset.range n,
            ∏ j ∈ Finset.range J,
              geomFactor ((((Fintype.card F : ℝ) ^ P.1.natDegree)⁻¹) ^ j)
                (P.1.natDegree * (i + 1))) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : 0 < q := card_F_pos (F := F)
  unfold feitFineRect
  have hfactor : ∀ ij ∈ Finset.range n ×ˢ Finset.range J, ∀ m ≤ n,
      PowerSeries.coeff m (geomFactor (q ^ ((1 : ℤ) - ij.2)) (ij.1 + 1)) =
        PowerSeries.coeff m
          (∏ P : IrrLe F n,
            geomFactor (((q ^ P.1.natDegree)⁻¹) ^ ij.2) (P.1.natDegree * (ij.1 + 1))) := by
    intro ij _ m hm
    have hpow_eq : q ^ ((1 : ℤ) - (ij.2 : ℤ)) = q * (q⁻¹) ^ ij.2 := by
      rw [zpow_sub₀ hq0.ne', zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
    rw [hpow_eq, ← coeff_prod_geomFactor_irrLe F ((q⁻¹) ^ ij.2) (Nat.succ_pos ij.1) hm]
    congr 1
    refine Finset.prod_congr rfl fun P _ => ?_
    have hbase : ((q⁻¹) ^ ij.2) ^ P.1.natDegree = ((q ^ P.1.natDegree)⁻¹) ^ ij.2 := by
      rw [← pow_mul, inv_pow, inv_pow, ← pow_mul, mul_comm]
    rw [hbase, mul_comm (ij.1 + 1) P.1.natDegree]
  rw [coeff_prod_eq_of_eq_le _ _ _ hfactor]
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [Finset.prod_product]

theorem feitFineRect_coeff_tendsto (n : ℕ) :
    Tendsto (fun J => PowerSeries.coeff n (feitFineRect F n J)) atTop
      (nhds ((Fintype.card {AB : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F //
          AB.1 * AB.2 = AB.2 * AB.1} : ℝ) / (Fintype.card (GL (Fin n) F) : ℝ))) := by
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := one_lt_card_F (F := F)
  have hP_lim : ∀ P ∈ (Finset.univ : Finset (IrrLe F n)), ∀ m ≤ n,
      Tendsto (fun J => PowerSeries.coeff m
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.range J,
          geomFactor ((((Fintype.card F : ℝ) ^ P.1.natDegree)⁻¹) ^ j)
            (P.1.natDegree * (i + 1))))
        atTop (nhds (PowerSeries.coeff m (localNilpSeries F P))) := by
    intro P _ m _
    have hqd_gt : (1 : ℝ) < (Fintype.card F : ℝ) ^ P.1.natDegree :=
      one_lt_pow₀ hq1 P.2.2.1.natDegree_pos.ne'
    have hu0 : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ P.1.natDegree)⁻¹ :=
      inv_nonneg.mpr (by linarith)
    have hu1 : ((Fintype.card F : ℝ) ^ P.1.natDegree)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ hqd_gt
    unfold localNilpSeries
    exact tendsto_coeff_nilp_double_prod (((Fintype.card F : ℝ) ^ P.1.natDegree)⁻¹) hu0 hu1
      P.2.2.1.natDegree_pos n m
  have hprod_lim := tendsto_coeff_finset_prod Finset.univ
    (fun (P : IrrLe F n) (J : ℕ) => ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range J,
      geomFactor ((((Fintype.card F : ℝ) ^ P.1.natDegree)⁻¹) ^ j)
        (P.1.natDegree * (i + 1)))
    (localNilpSeries F) n hP_lim n le_rfl
  rw [coeff_prod_localNilpSeries (F := F) n] at hprod_lim
  exact hprod_lim.congr fun J => (coeff_feitFineRect_eq (F := F) n J).symm

/-- **Unconditional Feit–Fine (1960) Theorem**: for every finite field `F` and every `n : ℕ`,
the `n`-th coefficient of the finite partial products of `feitFineFactor F` tends to
`C_n(F) / |GL_n(F)|` along `Filter.atTop` on `Finset (ℕ × ℕ)`. -/
theorem feitFine_isProdExpansion (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    Tendsto
      (fun s : Finset (ℕ × ℕ) =>
        PowerSeries.coeff n (∏ ij ∈ s,
          (1 - PowerSeries.C ((Fintype.card F : ℝ) ^ ((1 : ℤ) - ij.2)) *
            PowerSeries.X ^ (ij.1 + 1))⁻¹))
      atTop
      (nhds ((Fintype.card {CD : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F //
          CD.1 * CD.2 = CD.2 * CD.1} : ℝ) / (Fintype.card (GL (Fin n) F) : ℝ))) := by
  set f : ℕ × ℕ → PowerSeries ℝ := fun ij =>
    geomFactor ((Fintype.card F : ℝ) ^ ((1 : ℤ) - ij.2)) (ij.1 + 1)
  set L : ℝ :=
    (Fintype.card {CD : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F //
        CD.1 * CD.2 = CD.2 * CD.1} : ℝ) / (Fintype.card (GL (Fin n) F) : ℝ)
  have hf_nn : ∀ ij k, 0 ≤ PowerSeries.coeff k (f ij) := fun ij k =>
    coeff_geomFactor_nonneg (zpow_nonneg (card_F_pos (F := F)).le _) (Nat.succ_pos ij.1) k
  have hf_c0 : ∀ ij, PowerSeries.constantCoeff (f ij) = 1 := fun ij =>
    constantCoeff_geomFactor _ (Nat.succ_pos ij.1)
  have hrect_lim : Tendsto (fun J => PowerSeries.coeff n (feitFineRect F n J)) atTop (nhds L) :=
    feitFineRect_coeff_tendsto (F := F) n
  have hrect_mono : Monotone (fun J => PowerSeries.coeff n (feitFineRect F n J)) := by
    intro J₁ J₂ hJ
    unfold feitFineRect
    exact coeff_prod_mono (Finset.product_subset_product le_rfl (Finset.range_mono hJ))
      f (fun ij _ => hf_nn ij) (fun ij _ => hf_c0 ij) n
  have hrect_le : ∀ J, PowerSeries.coeff n (feitFineRect F n J) ≤ L := fun J =>
    ge_of_tendsto hrect_lim (Filter.eventually_atTop.mpr ⟨J, fun J' hJ' => hrect_mono hJ'⟩)
  -- Every finite subset `s` has `coeff n (∏ ij ∈ s, f ij) ≤ L`
  have hs_le : ∀ s : Finset (ℕ × ℕ), PowerSeries.coeff n (∏ ij ∈ s, f ij) ≤ L := by
    intro s
    have hdrop : PowerSeries.coeff n (∏ ij ∈ s, f ij) =
        PowerSeries.coeff n (∏ ij ∈ s.filter (fun ij => ij.1 < n), f ij) :=
      coeff_prod_filter_eq_of_gt s f (fun ij => ij.1 < n) fun ij _ hge =>
        ⟨hf_c0 ij, fun k hk0 hkn => coeff_geomFactor_eq_zero_of_lt _ hk0 (by omega)⟩
    rw [hdrop]
    let J' : ℕ := (s.image Prod.snd).sup id + 1
    have hsub : s.filter (fun ij => ij.1 < n) ⊆ Finset.range n ×ˢ Finset.range J' := by
      intro ij hij
      rw [Finset.mem_filter] at hij
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨hij.2, ?_⟩
      have hmem : ij.2 ∈ s.image Prod.snd := Finset.mem_image.mpr ⟨ij, hij.1, rfl⟩
      have hle : ij.2 ≤ (s.image Prod.snd).sup id := Finset.le_sup (f := id) hmem
      omega
    exact (coeff_prod_mono hsub f (fun ij _ => hf_nn ij) (fun ij _ => hf_c0 ij) n).trans
      (hrect_le J')
  -- `ε`-ball convergence along `Filter.atTop` on `Finset (ℕ × ℕ)`
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hrect_lim) ε hε
  refine ⟨Finset.range n ×ˢ Finset.range J, fun s hs => ?_⟩
  have hlow : PowerSeries.coeff n (feitFineRect F n J) ≤ PowerSeries.coeff n (∏ ij ∈ s, f ij) :=
    coeff_prod_mono hs f (fun ij _ => hf_nn ij) (fun ij _ => hf_c0 ij) n
  have hhi : PowerSeries.coeff n (∏ ij ∈ s, f ij) ≤ L := hs_le s
  have hJdist : dist (PowerSeries.coeff n (feitFineRect F n J)) L < ε := hJ J le_rfl
  change dist (PowerSeries.coeff n (∏ ij ∈ s, f ij)) L < ε
  rw [Real.dist_eq] at hJdist ⊢
  rw [abs_lt] at hJdist ⊢
  constructor <;> linarith

end FeitFineMain

end WeylTransferFiniteFields.Proofs.FeitFine
