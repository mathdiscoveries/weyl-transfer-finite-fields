# Blind first reading: `WeylTransferFiniteFields` (module `Challenge`)

Seat: lean-backtranslator-blind · model claude-opus-5-5 · family anthropic · harness claude.
Source: only `fidelity-packet.json` (kernel-extracted types, values and statements). No paper,
ledger, doc comments or proofs were seen. Companion file: `backtranslation.json`.

## 1. Packet identity and coverage

- Canonical JSON SHA-256 (sorted keys, compact separators, `ensure_ascii=False`):
  `21a6e6aafdde7eb9faee2a9fe6505c98d658f46daabf759a13ee867551a5561e` (recomputed, matches).
- Raw file SHA-256: `f93896456f7a366ea83e7d7f93892b41d1b4a43eb425fcf2b9b9e647b3d6a26a` (matches).
- Contents: 22 definitions, 20 theorem statements, 9 footgun entries (all `division_operator`).
- `backtranslation.json`: 22 definition readings and 20 theorem renderings, name sets equal to the
  packet's; checked programmatically before this file was written.

Notation below: `p = ringChar F` (or `ringChar K`), `q = Fintype.card F` for the transpose/Weyl
family, `q` the explicit natural with `Fintype.card K = q ^ 2` for the Hermitian family,
`A* = frobStar q A`, `M_n = Matrix (Fin n) (Fin n) F`, `|GL_n| = Fintype.card (GL (Fin n) F)`.
All counts are `Fintype.card` of subtypes, valued in `ℕ`.

## 2. Definitions (read from `type` and `value`)

### Matrix counts
| Name | Counts | `n = 0` / `m = 0` |
|---|---|---|
| `weylCount F n` | pairs `(A,B) ∈ M_n²` with `AB − BA = 1` | 1 (0×0 identity = 0×0 zero) |
| `commutingCount F m` | pairs `(C,D) ∈ M_m²` with `CD = DC` | 1 |
| `transposeWeylCount F n` | `A ∈ M_n` with `AAᵀ − AᵀA = 1` | 1 |
| `transposeNormalCount F m` | `X ∈ M_m` with `XXᵀ = XᵀX` | 1 |
| `orthogonalCount F m` | `g ∈ M_m` with `g gᵀ = 1` (standard dot-product orthogonal group) | 1 |
| `frobStar q A` (not a count) | `(A.map (· ^ q))ᵀ`, i.e. `(A*)_{ij} = A_{ji}^q` | — |
| `hermWeylCount K q n` | `A ∈ M_n` with `A A* − A* A = 1` | 1 |
| `hermNormalCount K q m` | `X ∈ M_m` with `X X* = X* X` | 1 |
| `unitaryCount K q m` | `g ∈ M_m` with `g g* = 1` | 1 |
| `skewCommutingCount K q m` | pairs `(S₁,S₂)` with `S₁* = −S₁`, `S₂* = −S₂`, `S₁S₂ = S₂S₁` | 1 |

All count definitions require `[Field] [Fintype] [DecidableEq]`; `q` is an unconstrained `ℕ` in the
Hermitian definitions. `frobStar` edge cases: `q = 1` gives the plain transpose; `q = 0` gives the
all-ones matrix (Lean's `0 ^ 0 = 1`), so for `q = 0, m ≥ 2` `unitaryCount K 0 m = 0`. When
`|K| = q²`, `x ↦ x^q` is the order-2 Frobenius and `frobStar q` is the conjugate transpose; in
characteristic 2 "skew-Hermitian" coincides with "Hermitian".

### Generating series and factors
- `IsProdExpansion f S` (`f : ι → ℝ⟦X⟧`): for every `n`, the `n`-th coefficient of the finite
  product `∏_{i∈s} f i` tends to `coeff n S` along `Filter.atTop` on `Finset ι`. This is
  coefficientwise unconditional convergence of the infinite product in the real topology.
- `weylSeries F = Σ_n (weylCount F n)/|GL_n| Xⁿ`, `commutingSeries F = Σ_m (commutingCount F m)/|GL_m| Xᵐ`
  (real division; `|GL_n| ≥ 1`, so Lean's `x / 0 = 0` never triggers). Constant coefficient 1.
- `hermSeries K q = Σ_n hermWeylCount/unitaryCount Xⁿ`, `skewCommutingSeries K q = Σ_m skewCommutingCount/unitaryCount Xᵐ`
  (real division; denominator ≥ 1 whenever the identity is unitary, which holds for `|K| = q²`; for
  degenerate `q` such as `q = 0` the denominator can be 0 and the coefficient is then 0 by convention).
- `feitFineFactor F (i,j) = (1 − C(q^(1−j)) X^(i+1))⁻¹`, `weylFactor F (i,j) = (1 − C(q^(1−j)) X^(p(i+1)))⁻¹`,
  with `q = |F|` as a real and `1 − j` an integer exponent `(1 : ℤ) − ↑j` (real `zpow`: `q, 1, q⁻¹, q⁻², …`).
- `fulmanGuralnickFactor q (i,j) = (1 − C((−1)^j q^(1−j)) X^(i+1))⁻¹`,
  `hermFactor K q (i,j) = (1 − C((−1)^j q^(1−j)) X^(p(i+1)))⁻¹` (no `Fintype` on `hermFactor`).
- `PowerSeries` inverse: every inverted series has constant coefficient 1 when the `X`-exponent is
  positive, which holds for finite fields (`p` prime), so `⁻¹` is the genuine geometric-series inverse.
  Only for `ringChar = 0` (infinite fields, outside every theorem) would `X^0 = 1` collapse a factor to
  a constant whose inverse could be the junk value 0.
- Each `weylFactor`/`hermFactor` is the corresponding `feitFineFactor`/`fulmanGuralnickFactor` with
  `X ↦ X^p`.

### Canonical-reduction definitions
- `IsKerFrame L φ` (`L : M_n`, `φ : n×m`): `w ↦ φ w` injective, and `L v = 0 ↔ ∃ w, φ w = v` for all
  `v`. So the columns of `φ` are a basis of `ker L` and `dim ker L = m`.
- `IsAdjointForm σ P Q H` (`σ : F →+* F`): `(H.map σ)ᵀ = H` ∧ `det H ≠ 0` ∧ `H Q = (P.map σ)ᵀ H`.
  `σ` involutive is not required by the definition (theorems add it).
- `weylTwistDelta F = ∏_{i ∈ range p} (−1)^i · (i! : F)`. For `ringChar = 0` it is the empty product 1.
  For prime `p`, each `i!` with `i < p` is a unit in `F`, so the product is nonzero (this is
  asserted in the theorem, not the definition). Computed values mod p: `p=3 → 1`, `5 → 3`,
  `7 → 1`, `11 → 10`, `13 → 8`.

## 3. Theorems (read from `statement`)

All theorems quantify over `F`/`K` with `[Field] [Fintype] [DecidableEq]`, i.e. every finite field.

### Vanishing and transfer (6 main)
1. `weylCount_eq_zero_of_not_dvd`: `p ∤ n → weylCount F n = 0`.
2. `transposeWeylCount_eq_zero_of_not_dvd`: `p ∤ n → transposeWeylCount F n = 0`.
3. `hermWeylCount_eq_zero_of_not_dvd`: `|K| = q² → p ∤ n → hermWeylCount K q n = 0`.
4. `weylCount_transfer`: `0 < m → weylCount F (pm) · |GL_m| = |GL_{pm}| · commutingCount F m` (ℕ).
5. `transposeWeylCount_transfer`: `0 < m → transposeWeylCount F (pm) · O(m) = O(pm) · transposeNormalCount F m` (ℕ).
6. `hermWeylCount_transfer`: `|K| = q² → 0 < m → hermWeylCount K q (pm) · U(m) = U(pm) · hermNormalCount K q m` (ℕ).

The transfer theorems are cleared-denominator forms of "Weyl count over the group order in
dimension `pm` = commuting/normal count over the group order in dimension `m`". The hypothesis
`0 < m` drops `m = 0`, where the identity is trivially `1·1 = 1·1`; a harmless restriction.

### Small-dimension and closed forms (9)
- `weylCount_char` (no hypothesis): `(weylCount F p : ℤ)(q − 1) = q² |GL_p|` in ℤ.
- `weylCount_two_of_ringChar_eq_two`: `p = 2 → (weylCount F 2 : ℤ) = q³(q² − 1)`.
- `transposeWeylCount_char_of_ringChar_ne_two`: `p ≠ 2 → transposeWeylCount F p · 2 = q · O(p)` (ℕ).
- `transposeWeylCount_two_of_ringChar_eq_two`: `p = 2 → transposeWeylCount F 2 = q²` (ℕ).
- `transposeWeylCount_three`: `p = 3 → (transposeWeylCount F 3 : ℤ) = q²(q² − 1)`.
- `orthogonalCount_odd`: `p ≠ 2 → ∀ l, (O(2l+1) : ℤ) = 2 q^(l²) ∏_{i=1}^{l} (q^(2i) − 1)` (`l = 0` gives 2).
- `transposeWeylCount_char_closed`: `p = 2l + 1 →` both `(O(p) : ℤ) = 2 q^(l²) ∏_{i=1}^{l}(q^(2i) − 1)` and
  `(transposeWeylCount F p : ℤ) = q^(l²+1) ∏_{i=1}^{l}(q^(2i) − 1)`. (`^` is right-associative: `q ^ l ^ 2 = q^(l²)`.)
- `hermWeylCount_char`: `|K| = q² → hermWeylCount K q p · (q + 1) = q² · U(p)` (ℕ).
- `hermWeylCount_two_of_ringChar_eq_two`: `|K| = q² → p = 2 → (hermWeylCount K q 2 : ℤ) = q³(q² − 1)`.

Internal consistency (my arithmetic): with `|GL_2| = q(q−1)(q²−1)` and `|U_2| = q(q+1)(q²−1)`,
`weylCount_char` and `hermWeylCount_char` at `p = 2` reproduce `q³(q² − 1)`; `transposeWeylCount_three`
is `transposeWeylCount_char_closed` at `l = 1`; the closed form satisfies the `·2 = q·O(p)` relation.

### Generating-series biconditionals (2)
- `weylSeries_isProdExpansion_iff`: `IsProdExpansion (weylFactor F) (weylSeries F) ↔ IsProdExpansion (feitFineFactor F) (commutingSeries F)`, index set `ℕ × ℕ`.
- `hermSeries_isProdExpansion_iff`: `|K| = q² → (IsProdExpansion (hermFactor K q) (hermSeries K q) ↔ IsProdExpansion (fulmanGuralnickFactor q) (skewCommutingSeries K q))`.

Both are bare `↔`. Neither proves its right-hand product expansion (nor its left-hand one); they
transfer an expansion from the commuting / skew-commuting series to the Weyl / Hermitian-Weyl
series under `X ↦ X^p`.

### `weyl_canonical_reduction` (conjunct by conjunct)
(A) For all `n` and `P, Q ∈ M_n` with `PQ − QP = 1`: `p ∣ n` (trace divisibility; `n = 0` allowed and true).

(B) `∀ m, ∃ L : M_{pm} → M_{pm} → M_{pm}` such that, calling `(P,Q)` with `PQ − QP = 1` a Weyl pair and
`(φ, C, D)` frame data when `IsKerFrame (L P Q) φ ∧ P^p φ = φ C ∧ Q^p φ = φ D`:
- (B1) `GL`-intertwining, for all `P,Q,P',Q'` (no Weyl hypothesis): `P'g = gP → Q'g = gQ → L P' Q' · g = g · L P Q`.
- (B2) Weyl pair `→ (L P Q)^p = L P Q`.
- (B3) every Weyl pair has frame data with `CD = DC`.
- (B4) isomorphism classes: for two Weyl pairs with any frame data (commutation of `C_k, D_k` not
  assumed), `(∃ g ∈ GL_{pm}, P₂g = gP₁ ∧ Q₂g = gQ₁) ↔ (∃ h ∈ GL_m, C₂h = hC₁ ∧ D₂h = hD₁)`.
- (B5) essential surjectivity: every commuting `(C,D) ∈ M_m²` arises from some Weyl pair and frame `φ`.
- (B6) automorphisms: for a Weyl pair with frame data there is `res : {g ∈ GL_{pm} | g commutes with P, Q} ≃ {h ∈ GL_m | h commutes with C, D}` with `g φ = φ res(g)` and `g₁g₂ = g₃ → res g₁ · res g₂ = res g₃`.
- (B7) for every ring endomorphism `σ` with `σ ∘ σ = id`: (a) a Weyl pair with an `H` satisfying
  `IsAdjointForm σ P Q H` has commuting frame data with `IsAdjointForm σ C D (φ^σᵀ H φ)`;
  (b) the isomorphism-class `↔` of (B4) extended by the form conditions `g^σᵀ H₂ g = H₁` and
  `h^σᵀ (φ₂^σᵀ H₂ φ₂) h = φ₁^σᵀ H₁ φ₁`; (c) essential surjectivity for `(C, D, H_W)` with
  `IsAdjointForm σ C D H_W`, producing `(P,Q,H,φ)` with `φ^σᵀ H φ = H_W`; (d) the `≃` of (B6) between
  form-preserving stabilizers, with the same intertwining and multiplicativity.
- (B8) for every `q` with `|F| = q²`: there is `σ : F →+* F` with `σ x = x^q` and `σ (σ x) = x`; and
  for every `r` and `H ∈ M_r` with `H* = H` and `det H ≠ 0` there is `g ∈ GL_r` with `g* g = H`
  (uniqueness of nondegenerate Hermitian forms; does not involve `L` or `m`).
- (B9) `p ≠ 2 →` `weylTwistDelta F ≠ 0` ∧ for every Weyl pair with `IsAdjointForm (RingHom.id F) P Q H`
  (symmetric, nondegenerate, `HQ = PᵀH`) and frame data: `(∃ g ∈ GL_{pm}, gᵀ g = H) ↔ (∃ h ∈ GL_m, hᵀ (δ • 1) h = φᵀ H φ)`,
  `δ = weylTwistDelta F` (parse: `•` binds tighter than `*`, so `(hᵀ * (δ • 1)) * h`).
- (B10) `p = 2 →` for every such symmetric datum: `(∃ g, gᵀ g = H) ↔ (∃ h, hᵀ h = φᵀ H φ)`, and
  `(∀ x, x ⬝ᵥ H x = 0) ↔ (∀ y, y ⬝ᵥ (φᵀ H φ) y = 0)` (alternating iff restricted form alternating).

`L` is existentially quantified and otherwise unspecified, but the statement is not vacuous: (B3)
forces `dim ker L(P,Q) = m` for every Weyl pair, (B5) forces Weyl pairs of size `pm` to exist for
every commuting pair, and (B4), (B6), (B7) are genuine structure statements about any `L` that
satisfies them. `m = 0` is allowed (all matrices empty).

### `herm_decomp_and_skew_bijection` (conjunct by conjunct)
For `|K| = q²` and every `m` (independent of `m` for the first three):
1. `∃ e, e^q ≠ e`.
2. `∃ θ, θ ≠ 0 ∧ θ^q = −θ`.
3. `ringChar K = 2 → 1 ≠ 0 ∧ 1^q = −1` (a witness `θ = 1` for item 2 in characteristic 2; trivially
   true there since `−1 = 1`).
4. For every `e` with `e^q ≠ e` and every `A ∈ M_m`, with `K' := (e − e^q)⁻¹ • (A − A*)` and
   `H := A − e • K'`: `H* = H`, `K'* = K'`, `A = H + e • K'`, uniqueness of such a decomposition among
   Hermitian `H', K''`, and `A A* − A* A = (e^q − e) • (H K' − K' H)`. (I re-derived the identity:
   with `A* = H + e^q K'` the cross terms give exactly `(e^q − e)(HK' − K'H)`.)
5. For every `θ ≠ 0` with `θ^q = −θ`: `Set.BijOn ((H,K) ↦ (θ • H, θ • K))` from commuting Hermitian
   pairs onto commuting skew-Hermitian pairs (maps-to, injective-on, surjective-onto).
6. `hermNormalCount K q m = skewCommutingCount K q m`.

`hermNormalCount_eq_skewCommutingCount` is item 6 restated as a standalone theorem.

## 4. Footgun entries (9, all `division_operator`)
| Declaration | Operator | Assessment |
|---|---|---|
| `weylSeries`, `commutingSeries` | real `/` | denominator `|GL_n(F)| ≥ 1`; no `x/0` |
| `hermSeries`, `skewCommutingSeries` | real `/` | denominator `unitaryCount K q n ≥ 1` when `|K| = q²` (identity counted); both theorems using them assume `|K| = q²`; only degenerate `q` (e.g. 0) could hit `x/0 = 0` |
| `weylFactor`, `feitFineFactor`, `fulmanGuralnickFactor`, `hermFactor` | `PowerSeries` `⁻¹` | inverted series has constant coefficient 1 for prime `p`, so `⁻¹` is the true inverse; `zpow` with negative exponent is on `q ≥ 2 > 0` |
| `herm_decomp_and_skew_bijection` | field `⁻¹` on `e − e^q` | guarded by the explicit hypothesis `e^q ≠ e`, so the inverse is of a nonzero element |

No footgun changes the meaning of any theorem.

## 5. Flags and spot checks

Flags (none is a fidelity defect):
- F1. Both series theorems are biconditionals only; no product expansion is itself proved here.
- F2. The three transfer theorems assume `0 < m`; the excluded `m = 0` case would hold trivially.
- F3. In `herm_decomp_and_skew_bijection` the literals in `1 ≠ 0 ∧ 1 ^ q = −1` carry no printed type
  (the packet has no `statement_typed` for this theorem). The only reading that typechecks with `−1`
  and is provable for characteristic-2 instances is `1 : K`; the conjunct is then trivial.
- F4. `weyl_canonical_reduction` asserts existence of an unspecified `L`; its content lies in the
  consequences (B3)–(B7) and (B9)–(B10), which are non-vacuous as noted.
- F5. Bare-definition edge cases outside every theorem: `frobStar 0` is the all-ones matrix,
  `unitaryCount K 0 m = 0` for `m ≥ 2` (so `hermSeries`/`skewCommutingSeries` coefficients would be 0
  by the `x/0` convention), and `hermFactor`/`weylTwistDelta` with `ringChar = 0` degenerate.

Bounded Python spot checks (foreground, `nice -n 19`, `timeout 600`, about 18 s, script
`scripts/spot.py`), brute force over F₂, F₃ and F₄ (q = 2):
- Counts: `weylCount` F₂ n=1,2,3 = 0, 24, 0; F₃ n=1,2,3 = 0, 0, 50544 (via the linear system
  `AB − BA = I` per `A`); `transposeWeylCount` F₂ n=2 = 4, F₃ n=3 = 72; `orthogonalCount` F₃ n=1,3 = 2, 48;
  `hermWeylCount` F₄ n=1,2,3 = 0, 24, 0; `unitaryCount` F₄ n=1,2 = 3, 18; `hermNormalCount` =
  `skewCommutingCount` F₄ m=1,2 = 4, 88.
- Every instance agreed with the corresponding statement: the three vanishing theorems, `weylCount_char`
  (F₂, F₃), the three `_two_of_ringChar_eq_two` theorems, `transposeWeylCount_three`,
  `transposeWeylCount_char_of_ringChar_ne_two`, `orthogonalCount_odd` (l = 0, 1),
  `transposeWeylCount_char_closed` (l = 1), the three transfer theorems at m = 1, `hermWeylCount_char`,
  `hermNormalCount_eq_skewCommutingCount` (m = 1, 2), and `weylTwistDelta ≠ 0` for p = 3…13.
- Not checked numerically: the series biconditionals and the structural content of
  `weyl_canonical_reduction` (beyond item (A), implied by the vanishing checks).

Verdict: PASS. The packet reads as a coherent, non-vacuous specification; every definition and
theorem has a literal English rendering in `backtranslation.json`, and no footgun or edge case
alters the meaning of any theorem.
