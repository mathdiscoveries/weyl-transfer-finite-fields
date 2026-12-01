/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Frozen statement-first specification: `WeylTransferFiniteFields`

Statements of Theorems 1–6, Corollaries 7–15, the odd orthogonal group order,
and the Hermitian-normal to skew-Hermitian commuting-pair bijection of the
companion paper *Weyl Transfer Laws over Finite Fields: AB - BA = I Counts and
Involution-Twisted Reductions* (Section 1), stated over an arbitrary finite
field.

Conventions.
* `F` (or `K`) is a finite field; `p = ringChar F` is its characteristic and
  `q = Fintype.card F` its order, so `q = p ^ k` with `k ≥ 1`.
* Every count is `Fintype.card` of a subtype of matrices with entries in a
  finite field, so it is the honest number of solutions.
* A quotient `X = Y * Z / W` is stated in cleared-denominator form
  `X * W = Y * Z`; the divisor `W` is the order of a finite matrix group, hence
  positive, so the two forms are equivalent and no natural-number division
  appears.
* A closed polynomial containing a subtraction is stated in `ℤ` after casting,
  so no truncating subtraction appears.
* Hermitian setting (Theorems 3–4, Corollaries 11–12): `K` has `q ^ 2` elements
  and `σ(x) = x ^ q`; `frobStar q A` is `A^* = (σ(a_ji))`.
* Generating series (Corollaries 13–14) are formal power series over `ℝ`;
  `IsProdExpansion f S` says that every coefficient of the finite partial
  products `∏_{i ∈ s} f i` converges to the coefficient of `S` along the
  finite index sets `s`. Corollaries 13–14 are stated as the exact biconditional
  reduction `x = u ^ p` to the cited Feit–Fine and Fulman–Guralnick products;
  those two external products are not formalized.

Generated and checked by AI systems.
-/

namespace WeylTransferFiniteFields

open Matrix

/-! ## Counts -/

/-- `W_n(F)`: the number of pairs `(A, B)` of `n × n` matrices over `F` with
`A * B - B * A = 1`. -/
def weylCount (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : ℕ :=
  Fintype.card
    {AB : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F //
      AB.1 * AB.2 - AB.2 * AB.1 = 1}

/-- `C_m(F)`: the number of commuting pairs `(C, D)` of `m × m` matrices over
`F`. -/
def commutingCount (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) : ℕ :=
  Fintype.card
    {CD : Matrix (Fin m) (Fin m) F × Matrix (Fin m) (Fin m) F //
      CD.1 * CD.2 = CD.2 * CD.1}

/-- `T_n(F)`: the number of `n × n` matrices `A` over `F` with
`A * Aᵀ - Aᵀ * A = 1`. -/
def transposeWeylCount (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) : ℕ :=
  Fintype.card {A : Matrix (Fin n) (Fin n) F // A * Aᵀ - Aᵀ * A = 1}

/-- `ν_m(F)`: the number of `m × m` matrices `X` over `F` with
`X * Xᵀ = Xᵀ * X`. -/
def transposeNormalCount (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) : ℕ :=
  Fintype.card {X : Matrix (Fin m) (Fin m) F // X * Xᵀ = Xᵀ * X}

/-- `|O_m(F)|`: the number of `m × m` matrices `g` over `F` with
`g * gᵀ = 1` (the isometry group of the dot product, in every
characteristic). -/
def orthogonalCount (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) : ℕ :=
  Fintype.card {g : Matrix (Fin m) (Fin m) F // g * gᵀ = 1}

/-- `A^*`: the transpose of the entrywise `q`-th power of `A`, i.e.
`(A^*)_{ij} = (A_{ji}) ^ q`. When `K` has `q ^ 2` elements this is the
conjugate transpose for `σ(x) = x ^ q`. -/
def frobStar {K : Type} [Field K] {n : ℕ} (q : ℕ)
    (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (A.map (fun x => x ^ q))ᵀ

/-- `H_n`: the number of `n × n` matrices `A` over `K` with
`A * A^* - A^* * A = 1`. -/
def hermWeylCount (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (q n : ℕ) : ℕ :=
  Fintype.card
    {A : Matrix (Fin n) (Fin n) K // A * frobStar q A - frobStar q A * A = 1}

/-- `νU_m`: the number of `m × m` matrices `X` over `K` with
`X * X^* = X^* * X`. -/
def hermNormalCount (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (q m : ℕ) : ℕ :=
  Fintype.card
    {X : Matrix (Fin m) (Fin m) K // X * frobStar q X = frobStar q X * X}

/-- `|U_m|`: the number of `m × m` matrices `g` over `K` with
`g * g^* = 1`. -/
def unitaryCount (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (q m : ℕ) : ℕ :=
  Fintype.card {g : Matrix (Fin m) (Fin m) K // g * frobStar q g = 1}

/-! ## Theorems 5–6 and Corollaries 7–8 (Ordinary Weyl pairs: `A * B - B * A = 1`) -/

/-- Theorem 5 (Ordinary vanishing): `W_n(q) = 0` when `p` does not divide `n`. -/
theorem weylCount_eq_zero_of_not_dvd (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (n : ℕ) (hn : ¬ ringChar F ∣ n) :
    weylCount F n = 0 := by
  sorry

/-- Theorem 6 (Ordinary Weyl transfer): for `m ≥ 1`,
`W_{pm}(q) = |GL_{pm}(q)| * C_m(q) / |GL_m(q)|`. -/
theorem weylCount_transfer (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 0 < m) :
    weylCount F (ringChar F * m) * Fintype.card (GL (Fin m) F) =
      Fintype.card (GL (Fin (ringChar F * m)) F) * commutingCount F m := by
  sorry

/-- Corollary 7 (Ordinary count at `n = p`): `W_p(q) = q ^ 2 * |GL_p(q)| / (q - 1)`. -/
theorem weylCount_char (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    (weylCount F (ringChar F) : ℤ) * ((Fintype.card F : ℤ) - 1) =
      (Fintype.card F : ℤ) ^ 2 *
        (Fintype.card (GL (Fin (ringChar F)) F) : ℤ) := by
  sorry

/-- Corollary 8 (Ordinary `2 × 2` count in characteristic `2`):
for `p = 2`, `W_2(q) = q ^ 3 * (q ^ 2 - 1)`. -/
theorem weylCount_two_of_ringChar_eq_two (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (hp : ringChar F = 2) :
    (weylCount F 2 : ℤ) =
      (Fintype.card F : ℤ) ^ 3 * ((Fintype.card F : ℤ) ^ 2 - 1) := by
  sorry

/-! ## Theorems 1–2 and Corollaries 9–10 (Transpose Weyl matrices: `A * Aᵀ - Aᵀ * A = 1`) -/

/-- Theorem 1 (Transpose vanishing): `T_n(q) = 0` when `p` does not divide `n`. -/
theorem transposeWeylCount_eq_zero_of_not_dvd (F : Type) [Field F]
    [Fintype F] [DecidableEq F] (n : ℕ) (hn : ¬ ringChar F ∣ n) :
    transposeWeylCount F n = 0 := by
  sorry

/-- Theorem 2 (Transpose Weyl transfer): for `m ≥ 1`,
`T_{pm}(q) = |O_{pm}(q)| * ν_m(q) / |O_m(q)|`. -/
theorem transposeWeylCount_transfer (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (m : ℕ) (hm : 0 < m) :
    transposeWeylCount F (ringChar F * m) * orthogonalCount F m =
      orthogonalCount F (ringChar F * m) * transposeNormalCount F m := by
  sorry

/-- Corollary 9 (Transpose count at `n = p`, odd characteristic):
for `p` odd, `T_p(q) = q * |O_p(q)| / 2`. -/
theorem transposeWeylCount_char_of_ringChar_ne_two (F : Type) [Field F]
    [Fintype F] [DecidableEq F] (hp : ringChar F ≠ 2) :
    transposeWeylCount F (ringChar F) * 2 =
      Fintype.card F * orthogonalCount F (ringChar F) := by
  sorry

/-- Corollary 10 (Transpose `2 × 2` count in characteristic `2`):
for `p = 2`, `T_2(q) = q ^ 2`. -/
theorem transposeWeylCount_two_of_ringChar_eq_two (F : Type) [Field F]
    [Fintype F] [DecidableEq F] (hp : ringChar F = 2) :
    transposeWeylCount F 2 = Fintype.card F ^ 2 := by
  sorry

/-! ## Theorems 3–4 and Corollaries 11–12 (Hermitian Weyl matrices: `A * A^* - A^* * A = 1` over `F_{q^2}`) -/

/-- Theorem 3 (Hermitian vanishing): `H_n(q) = 0` when `p` does not divide `n`. -/
theorem hermWeylCount_eq_zero_of_not_dvd (K : Type) [Field K] [Fintype K]
    [DecidableEq K] (q : ℕ) (hq : Fintype.card K = q ^ 2) (n : ℕ)
    (hn : ¬ ringChar K ∣ n) :
    hermWeylCount K q n = 0 := by
  sorry

/-- Theorem 4 (Hermitian Weyl transfer): for `m ≥ 1`,
`H_{pm}(q) = |U_{pm}(q)| * νU_m(q) / |U_m(q)|`. -/
theorem hermWeylCount_transfer (K : Type) [Field K] [Fintype K]
    [DecidableEq K] (q : ℕ) (hq : Fintype.card K = q ^ 2) (m : ℕ)
    (hm : 0 < m) :
    hermWeylCount K q (ringChar K * m) * unitaryCount K q m =
      unitaryCount K q (ringChar K * m) * hermNormalCount K q m := by
  sorry

/-- Corollary 11 (Hermitian count at `n = p`):
`H_p(q) = q ^ 2 * |U_p(q)| / (q + 1)`. -/
theorem hermWeylCount_char (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (q : ℕ) (hq : Fintype.card K = q ^ 2) :
    hermWeylCount K q (ringChar K) * (q + 1) =
      q ^ 2 * unitaryCount K q (ringChar K) := by
  sorry

/-- Corollary 12 (Hermitian `2 × 2` count in characteristic `2`):
for `p = 2`, `H_2(q) = q ^ 3 * (q ^ 2 - 1)`. -/
theorem hermWeylCount_two_of_ringChar_eq_two (K : Type) [Field K]
    [Fintype K] [DecidableEq K] (q : ℕ) (hq : Fintype.card K = q ^ 2)
    (hp : ringChar K = 2) :
    (hermWeylCount K q 2 : ℤ) = (q : ℤ) ^ 3 * ((q : ℤ) ^ 2 - 1) := by
  sorry

/-! ## Corollary 15 (Transpose count at `n = p` in closed form, odd characteristic) -/

/-- Classical odd orthogonal group order: for `q` odd and `l ≥ 0`,
`|O_{2l+1}(q)| = 2 q ^ (l ^ 2) ∏_{i=1}^{l} (q ^ (2 i) - 1)`. -/
theorem orthogonalCount_odd (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hp : ringChar F ≠ 2) (l : ℕ) :
    (orthogonalCount F (2 * l + 1) : ℤ) =
      2 * (Fintype.card F : ℤ) ^ (l ^ 2) *
        ∏ i ∈ Finset.Icc 1 l, ((Fintype.card F : ℤ) ^ (2 * i) - 1) := by
  sorry

/-- Corollary 15 (Transpose count at `n = p` in closed form): for
`p = 2 l + 1` odd, `|O_p(q)| = 2 q ^ (l ^ 2) ∏_{i=1}^{l} (q ^ (2 i) - 1)` and
`T_p(q) = q ^ (l ^ 2 + 1) ∏_{i=1}^{l} (q ^ (2 i) - 1)`. -/
theorem transposeWeylCount_char_closed (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (l : ℕ) (hl : ringChar F = 2 * l + 1) :
    (orthogonalCount F (ringChar F) : ℤ) =
        2 * (Fintype.card F : ℤ) ^ (l ^ 2) *
          ∏ i ∈ Finset.Icc 1 l, ((Fintype.card F : ℤ) ^ (2 * i) - 1) ∧
      (transposeWeylCount F (ringChar F) : ℤ) =
        (Fintype.card F : ℤ) ^ (l ^ 2 + 1) *
          ∏ i ∈ Finset.Icc 1 l, ((Fintype.card F : ℤ) ^ (2 * i) - 1) := by
  sorry

/-- Corollary 15 at `p = 3`: `T_3(q) = q ^ 2 * (q ^ 2 - 1)`. -/
theorem transposeWeylCount_three (F : Type) [Field F] [Fintype F]
    [DecidableEq F] (hp : ringChar F = 3) :
    (transposeWeylCount F 3 : ℤ) =
      (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) ^ 2 - 1) := by
  sorry

/-! ## Generating series (Corollaries 13–14) and Hermitian decomposition -/

/-- `C^U_m(q)`: the number of commuting pairs `(S₁, S₂)` of `m × m`
matrices over `K` with `S₁^* = -S₁` and `S₂^* = -S₂` (commuting pairs in
the Lie algebra `u_m(q)`). -/
def skewCommutingCount (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (q m : ℕ) : ℕ :=
  Fintype.card
    {S : Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K //
      frobStar q S.1 = -S.1 ∧ frobStar q S.2 = -S.2 ∧ S.1 * S.2 = S.2 * S.1}

/-- Hermitian decomposition count (Proposition 26): over a field with `q ^ 2`
elements, `νU_m(q)` equals the number of commuting pairs in `u_m(q)`, in every
characteristic. -/
theorem hermNormalCount_eq_skewCommutingCount (K : Type) [Field K]
    [Fintype K] [DecidableEq K] (q : ℕ) (hq : Fintype.card K = q ^ 2)
    (m : ℕ) : hermNormalCount K q m = skewCommutingCount K q m := by
  sorry

/-- `S` is the coefficientwise limit of the finite partial products of the
family `f`: for every `n`, the `n`-th coefficient of `∏_{i ∈ s} f i` tends
to that of `S` along the finite index sets `s` (unconditional convergence of
the product in each coefficient). -/
def IsProdExpansion {ι : Type} (f : ι → PowerSeries ℝ) (S : PowerSeries ℝ) :
    Prop :=
  ∀ n : ℕ, Filter.Tendsto
    (fun s : Finset ι => PowerSeries.coeff n (∏ i ∈ s, f i)) Filter.atTop
    (nhds (PowerSeries.coeff n S))

/-- `∑_n W_n(q) uⁿ / |GL_n(q)|`. -/
noncomputable def weylSeries (F : Type) [Field F] [Fintype F]
    [DecidableEq F] : PowerSeries ℝ :=
  PowerSeries.mk fun n =>
    (weylCount F n : ℝ) / (Fintype.card (GL (Fin n) F) : ℝ)

/-- `∑_m C_m(q) xᵐ / |GL_m(q)|`. -/
noncomputable def commutingSeries (F : Type) [Field F] [Fintype F]
    [DecidableEq F] : PowerSeries ℝ :=
  PowerSeries.mk fun m =>
    (commutingCount F m : ℝ) / (Fintype.card (GL (Fin m) F) : ℝ)

/-- The factor `(1 - q ^ (1 - j) u ^ (p (i + 1)))⁻¹` of Corollary 13. -/
noncomputable def weylFactor (F : Type) [Field F] [Fintype F] (ij : ℕ × ℕ) :
    PowerSeries ℝ :=
  (1 - PowerSeries.C ((Fintype.card F : ℝ) ^ ((1 : ℤ) - ij.2)) *
    PowerSeries.X ^ (ringChar F * (ij.1 + 1)))⁻¹

/-- The Feit–Fine factor `(1 - q ^ (1 - j) x ^ (i + 1))⁻¹`. -/
noncomputable def feitFineFactor (F : Type) [Field F] [Fintype F]
    (ij : ℕ × ℕ) : PowerSeries ℝ :=
  (1 - PowerSeries.C ((Fintype.card F : ℝ) ^ ((1 : ℤ) - ij.2)) *
    PowerSeries.X ^ (ij.1 + 1))⁻¹

/-- `∑_n H_n(q) uⁿ / |U_n(q)|`. -/
noncomputable def hermSeries (K : Type) [Field K] [Fintype K]
    [DecidableEq K] (q : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => (hermWeylCount K q n : ℝ) / (unitaryCount K q n : ℝ)

/-- `∑_m C^U_m(q) xᵐ / |U_m(q)|`. -/
noncomputable def skewCommutingSeries (K : Type) [Field K] [Fintype K]
    [DecidableEq K] (q : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun m =>
    (skewCommutingCount K q m : ℝ) / (unitaryCount K q m : ℝ)

/-- The factor `(1 - (-1) ^ l q ^ (1 - l) u ^ (p (i + 1)))⁻¹` of
Corollary 14. -/
noncomputable def hermFactor (K : Type) [Field K] (q : ℕ) (ij : ℕ × ℕ) :
    PowerSeries ℝ :=
  (1 - PowerSeries.C ((-1 : ℝ) ^ ij.2 * (q : ℝ) ^ ((1 : ℤ) - ij.2)) *
    PowerSeries.X ^ (ringChar K * (ij.1 + 1)))⁻¹

/-- The Fulman–Guralnick factor `(1 - (-1) ^ l q ^ (1 - l) x ^ (i + 1))⁻¹`. -/
noncomputable def fulmanGuralnickFactor (q : ℕ) (ij : ℕ × ℕ) :
    PowerSeries ℝ :=
  (1 - PowerSeries.C ((-1 : ℝ) ^ ij.2 * (q : ℝ) ^ ((1 : ℤ) - ij.2)) *
    PowerSeries.X ^ (ij.1 + 1))⁻¹

/-- Corollary 13 (Ordinary series transfer): the product expansion
`∑_n W_n(q) uⁿ / |GL_n(q)| = ∏_{i ≥ 1} ∏_{j ≥ 0} (1 - q ^ (1 - j) u ^ (p i))⁻¹`
holds if and only if the Feit–Fine expansion
`∑_m C_m(q) xᵐ / |GL_m(q)| = ∏_{i ≥ 1} ∏_{j ≥ 0} (1 - q ^ (1 - j) xⁱ)⁻¹`
does: the left side is the right side under `x = u ^ p`. -/
theorem weylSeries_isProdExpansion_iff (F : Type) [Field F] [Fintype F]
    [DecidableEq F] :
    IsProdExpansion (weylFactor F) (weylSeries F) ↔
      IsProdExpansion (feitFineFactor F) (commutingSeries F) := by
  sorry

/-- Corollary 14 (Hermitian series transfer): over a field with `q ^ 2`
elements, the product expansion
`∑_n H_n(q) uⁿ / |U_n(q)| = ∏_{i ≥ 1} ∏_{l ≥ 0} (1 - (-1) ^ l q ^ (1 - l) u ^ (p i))⁻¹`
holds if and only if the Fulman–Guralnick expansion for commuting pairs in
`u_m(q)`,
`∑_m C^U_m(q) xᵐ / |U_m(q)| = ∏_{i ≥ 1} ∏_{l ≥ 0} (1 - (-1) ^ l q ^ (1 - l) xⁱ)⁻¹`,
does. -/
theorem hermSeries_isProdExpansion_iff (K : Type) [Field K] [Fintype K]
    [DecidableEq K] (q : ℕ) (hq : Fintype.card K = q ^ 2) :
    IsProdExpansion (hermFactor K q) (hermSeries K q) ↔
      IsProdExpansion (fulmanGuralnickFactor q) (skewCommutingSeries K q) := by
  sorry

end WeylTransferFiniteFields
