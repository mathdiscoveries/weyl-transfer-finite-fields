# Canonical Claim Ledger (`weyl-transfer-finite-fields`)

Exact scope of all mathematical results proved in pure-kernel Lean 4 (`WeylTransferFiniteFields`, 20 compared theorems in `Challenge.lean` / `comparator.json`: all 20 unconditional with zero `sorry` in the proof library, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only, covering 100% of self-contained claims in the companion paper) and the two cited external Euler products outside the Lean kernel (`WeylTransferFiniteFields/BARRIERS.md`).

## Notation

- Finite field $F = \mathbb{F}_q$ of prime characteristic $p = \operatorname{char}(F)$ and order $q = |F| = p^k$ ($k \ge 1$). In the Hermitian setting, $K = \mathbb{F}_{q^2}$ with $|K| = q^2$ and entrywise Frobenius adjoint $A^* = \operatorname{frobStar}_q(A) = ((A_{ji})^q)$ (`frobStar q A := (A.map fun x => x ^ q)ᵀ`).
- Ordinary Weyl count $W_n(q) := |\{(A, B) \in M_n(\mathbb{F}_q)^2 : AB - BA = I_n\}|$ (`weylCount F n`) and commuting-pair count $C_m(q) := |\{(C, D) \in M_m(\mathbb{F}_q)^2 : CD = DC\}|$ (`commutingCount F m`).
- Transpose Weyl count $T_n(q) := |\{A \in M_n(\mathbb{F}_q) : AA^T - A^T A = I_n\}|$ (`transposeWeylCount F n`), transpose-normal count $\nu_m(q) := |\{X \in M_m(\mathbb{F}_q) : XX^T = X^T X\}|$ (`transposeNormalCount F m`), and orthogonal-group order $|O_r(q)| := |\{g \in M_r(\mathbb{F}_q) : g g^T = I_r\}|$ (`orthogonalCount F r`), using the bilinear dot product in every characteristic including $p = 2$.
- Hermitian Weyl count $H_n(q) := |\{A \in M_n(\mathbb{F}_{q^2}) : AA^* - A^* A = I_n\}|$ (`hermWeylCount K q n`), Hermitian-normal count $\nu^U_m(q) := |\{X \in M_m(\mathbb{F}_{q^2}) : XX^* = X^* X\}|$ (`hermNormalCount K q m`), unitary-group order $|U_r(q)| := |\{g \in M_r(\mathbb{F}_{q^2}) : g g^* = I_r\}|$ (`unitaryCount K q r`), and commuting skew-Hermitian count $C^U_m(q) := |\{(S_1, S_2) \in \mathfrak{u}_m(q)^2 : S_1^* = -S_1,\ S_2^* = -S_2,\ S_1 S_2 = S_2 S_1\}|$ (`skewCommutingCount K q m`).
- Formal power series over $\mathbb{R}$: `weylSeries`, `commutingSeries`, `hermSeries`, `skewCommutingSeries`, geometric factors `weylFactor`, `feitFineFactor`, `hermFactor`, `fulmanGuralnickFactor`, and coefficientwise unconditional product convergence `IsProdExpansion f S`.
- Canonical reduction predicates: `IsKerFrame L φ` ($\varphi$ is a basis/frame of $\ker L$: injective multiplication $\varphi *ᵥ \cdot$ and $L *ᵥ v = 0 \iff \exists w,\ \varphi *ᵥ w = v$), `IsAdjointForm σ P Q H` ($H^* = H$, $\det H \ne 0$, and $HQ = P^* H$ for an involution $\sigma$), and odd-characteristic symmetric twist $\delta = \prod_{i = 0}^{p - 1} (-1)^i i!$ (`weylTwistDelta F`).

---

## Pure-Kernel Lean 4 Compared Claims (20 of 20 Unconditional in `Challenge.lean`)

### Group 1: Ordinary Weyl Counts — Theorems 5–6 and Corollaries 7–8 (4 theorems)

- **C01 (`weylCount_eq_zero_of_not_dvd`, Theorem 5):** For every finite field $F = \mathbb{F}_q$ of characteristic $p$ and every $n \in \mathbb{N}$ with $p \nmid n$, $W_n(q) = 0$.
- **C02 (`weylCount_transfer`, Theorem 6):** For every finite field $F = \mathbb{F}_q$ of characteristic $p$ and every integer $m \ge 1$, $W_{pm}(q) \cdot |GL_m(q)| = |GL_{pm}(q)| \cdot C_m(q)$ (cleared-denominator equivalent of $W_{pm}(q) = |GL_{pm}(q)| C_m(q) / |GL_m(q)|$).
- **C03 (`weylCount_char`, Corollary 7):** For every finite field $F = \mathbb{F}_q$ of characteristic $p$, $W_p(q) \cdot (q - 1) = q^2 \cdot |GL_p(q)|$ in $\mathbb{Z}$ (cleared-denominator equivalent of $W_p(q) = q^2 |GL_p(q)| / (q - 1)$).
- **C04 (`weylCount_two_of_ringChar_eq_two`, Corollary 8):** For every finite field $F = \mathbb{F}_q$ of characteristic $p = 2$, $W_2(q) = q^3 (q^2 - 1)$ in $\mathbb{Z}$.

### Group 2: Transpose-Twisted Weyl Counts — Theorems 1–2 and Corollaries 9–10 (4 theorems)

- **C05 (`transposeWeylCount_eq_zero_of_not_dvd`, Theorem 1):** For every finite field $F = \mathbb{F}_q$ of characteristic $p$ and every $n \in \mathbb{N}$ with $p \nmid n$, $T_n(q) = 0$.
- **C06 (`transposeWeylCount_transfer`, Theorem 2):** For every finite field $F = \mathbb{F}_q$ of characteristic $p$ (including $p = 2$, with $O_r(q) = \{g : g g^T = I_r\}$) and every integer $m \ge 1$, $T_{pm}(q) \cdot |O_m(q)| = |O_{pm}(q)| \cdot \nu_m(q)$ (cleared-denominator equivalent of $T_{pm}(q) = |O_{pm}(q)| \nu_m(q) / |O_m(q)|$).
- **C07 (`transposeWeylCount_char_of_ringChar_ne_two`, Corollary 9):** For every finite field $F = \mathbb{F}_q$ of odd characteristic $p \ne 2$, $2 \cdot T_p(q) = q \cdot |O_p(q)|$ (cleared-denominator equivalent of $T_p(q) = q |O_p(q)| / 2$).
- **C08 (`transposeWeylCount_two_of_ringChar_eq_two`, Corollary 10):** For every finite field $F = \mathbb{F}_q$ of characteristic $p = 2$, $T_2(q) = q^2$.

### Group 3: Hermitian-Twisted Weyl Counts — Theorems 3–4 and Corollaries 11–12 (4 theorems)

- **C09 (`hermWeylCount_eq_zero_of_not_dvd`, Theorem 3):** For every finite field $K = \mathbb{F}_{q^2}$ with $|K| = q^2$ and characteristic $p$, and every $n \in \mathbb{N}$ with $p \nmid n$, $H_n(q) = 0$.
- **C10 (`hermWeylCount_transfer`, Theorem 4):** For every finite field $K = \mathbb{F}_{q^2}$ with $|K| = q^2$ and characteristic $p$, and every integer $m \ge 1$, $H_{pm}(q) \cdot |U_m(q)| = |U_{pm}(q)| \cdot \nu^U_m(q)$ (cleared-denominator equivalent of $H_{pm}(q) = |U_{pm}(q)| \nu^U_m(q) / |U_m(q)|$).
- **C11 (`hermWeylCount_char`, Corollary 11):** For every finite field $K = \mathbb{F}_{q^2}$ with $|K| = q^2$ and characteristic $p$, $H_p(q) \cdot (q + 1) = q^2 \cdot |U_p(q)|$ (cleared-denominator equivalent of $H_p(q) = q^2 |U_p(q)| / (q + 1)$).
- **C12 (`hermWeylCount_two_of_ringChar_eq_two`, Corollary 12):** For every finite field $K = \mathbb{F}_{q^2}$ with $|K| = q^2$ and characteristic $p = 2$, $H_2(q) = q^3 (q^2 - 1)$ in $\mathbb{Z}$.

### Group 4: Classical Odd Orthogonal Order and Closed Odd-$p$ Transpose Polynomials — Corollary 15 (3 theorems)

- **C13 (`orthogonalCount_odd`, classical odd orthogonal group order):** For every finite field $F = \mathbb{F}_q$ of odd characteristic $p \ne 2$ and every $l \in \mathbb{N}$, $|O_{2l + 1}(q)| = 2 q^{l^2} \prod_{i = 1}^{l} (q^{2i} - 1)$ in $\mathbb{Z}$.
- **C14 (`transposeWeylCount_char_closed`, Corollary 15):** For every finite field $F = \mathbb{F}_q$ of odd characteristic $p = 2l + 1$ ($l \in \mathbb{N}$), $|O_p(q)| = 2 q^{l^2} \prod_{i = 1}^{l} (q^{2i} - 1)$ and $T_p(q) = q^{l^2 + 1} \prod_{i = 1}^{l} (q^{2i} - 1)$ in $\mathbb{Z}$.
- **C15 (`transposeWeylCount_three`, Corollary 15 at $p = 3$):** For every finite field $F = \mathbb{F}_q$ of characteristic $p = 3$, $T_3(q) = q^2 (q^2 - 1)$ in $\mathbb{Z}$.

### Group 5: Hermitian Count Equality and Exact $x = u^p$ Generating-Series Reductions — Proposition 26 and Corollaries 13–14 (3 theorems)

- **C16 (`hermNormalCount_eq_skewCommutingCount`, Proposition 26):** For every finite field $K = \mathbb{F}_{q^2}$ with $|K| = q^2$ (in every characteristic including $p = 2$) and every $m \in \mathbb{N}$, $\nu^U_m(q) = C^U_m(q)$, the number of commuting pairs in the skew-Hermitian Lie algebra $\mathfrak{u}_m(q)$.
- **C17 (`weylSeries_isProdExpansion_iff`, Corollary 13 exact reduction):** For every finite field $F = \mathbb{F}_q$ of characteristic $p$, the normalized ordinary Weyl generating series $\sum_{n \ge 0} W_n(q) u^n / |GL_n(q)|$ admits the substituted Feit–Fine product expansion $\prod_{i \ge 1} \prod_{j \ge 0} (1 - q^{1 - j} u^{pi})^{-1}$ if and only if the normalized commuting-pair series $\sum_{m \ge 0} C_m(q) x^m / |GL_m(q)|$ admits the Feit–Fine product expansion $\prod_{i \ge 1} \prod_{j \ge 0} (1 - q^{1 - j} x^i)^{-1}$.
- **C18 (`hermSeries_isProdExpansion_iff`, Corollary 14 exact reduction):** For every finite field $K = \mathbb{F}_{q^2}$ with $|K| = q^2$ and characteristic $p$, the normalized Hermitian Weyl generating series $\sum_{n \ge 0} H_n(q) u^n / |U_n(q)|$ admits the substituted Fulman–Guralnick product expansion $\prod_{i \ge 1} \prod_{l \ge 0} (1 - (-1)^l q^{1 - l} u^{pi})^{-1}$ if and only if the normalized skew-Hermitian commuting-pair series $\sum_{m \ge 0} C^U_m(q) x^m / |U_m(q)|$ admits the Fulman–Guralnick product expansion $\prod_{i \ge 1} \prod_{l \ge 0} (1 - (-1)^l q^{1 - l} x^i)^{-1}$.

### Group 6: Canonical $p$-Cycle Reduction and Explicit Hermitian Decomposition — Proposition 21 and Lemma 25 (2 theorems)

- **C19 (`weyl_canonical_reduction`, Proposition 21):** Over any finite field $F$ of characteristic $p = \operatorname{char}(F)$: (1) every $n \times n$ Weyl pair $PQ - QP = I_n$ forces $p \mid n$; (2) for every $m \in \mathbb{N}$, there is a canonical $GL$-intertwined operator $L(P, Q)$ satisfying $L(P, Q)^p = L(P, Q)$ such that restriction of $(P^p, Q^p)$ (and of any nondegenerate $\sigma$-Hermitian adjoint form $H$, for any involutive $\sigma : F \xrightarrow{\sim} F$ covering both symmetric bilinear $\sigma = \operatorname{id}$ and Hermitian $\sigma(x) = x^q$) to any frame $\varphi$ of $W = \ker L(P, Q)$ induces a bijection on isomorphism classes between dimension-$pm$ Weyl objects and dimension-$m$ commuting objects and a group isomorphism $\operatorname{Aut}(V) \xrightarrow{\sim} \operatorname{Aut}(W)$ intertwining $\varphi$; (3) under this restriction, when $|F| = q^2$ the Frobenius involution $\sigma(x) = x^q$ exists and every nondegenerate Hermitian form is isometric to $I_r$; for symmetric forms with $p \ne 2$, $\delta = \prod_{i = 0}^{p - 1} (-1)^i i! \ne 0$ and $H$ is isometric to $I_{pm}$ if and only if $\varphi^T H \varphi$ is isometric to $\delta I_m$; and for symmetric forms with $p = 2$, $H$ is isometric to $I_{pm}$ if and only if $\varphi^T H \varphi$ is isometric to $I_m$, and $H$ is alternating ($\forall x,\ x^T H x = 0$) if and only if $\varphi^T H \varphi$ is alternating.
- **C20 (`herm_decomp_and_skew_bijection`, Lemma 25):** Over any finite field $K = \mathbb{F}_{q^2}$ with $|K| = q^2$ and every $m \in \mathbb{N}$: there exist $e \in K$ with $e^q \ne e$ and $\theta \in K^\times$ with $\theta^q = -\theta$ (with $\theta = 1$ valid whenever $\operatorname{char}(K) = 2$); for every $e$ with $e^q \ne e$ and every $A \in M_m(K)$, $A$ decomposes uniquely as $A = H + e K'$ with $H^* = H$ and $K'^* = K'$, explicitly $K' = (e - e^q)^{-1}(A - A^*)$ and $H = A - e K'$, satisfying $AA^* - A^* A = (e^q - e)(HK' - K'H)$; for every $\theta \in K^\times$ with $\theta^q = -\theta$, $(H, K') \mapsto (\theta H, \theta K')$ is a bijection from commuting Hermitian pairs onto commuting skew-Hermitian pairs in $\mathfrak{u}_m(q)$; and consequently $\nu^U_m(q) = C^U_m(q)$.

---

## Cited External Euler Products Outside the Lean Kernel (2 Barriers, Documented in `BARRIERS.md`)

- **E1 (Feit–Fine 1960 commuting-pair Euler product, `external_literature_not_in_mathlib`):** The classical Feit–Fine generating function $\sum_{m \ge 0} C_m(q) x^m / |GL_m(q)| = \prod_{i \ge 1} \prod_{j \ge 0} (1 - q^{1 - j} x^i)^{-1}$ (W. Feit and N. J. Fine, *Duke Math. J.* 27 (1960), 91–94, restated as Theorem 1.1 of Fulman–Guralnick 2018), which combined with `C17` (`weylSeries_isProdExpansion_iff`) yields the unconditional product identity of Corollary 13.
- **E2 (Fulman–Guralnick 2018 Theorem 3.7 unitary Lie algebra Euler product, `external_literature_not_in_mathlib`):** The Fulman–Guralnick generating function $\sum_{m \ge 0} C^U_m(q) x^m / |U_m(q)| = \prod_{i \ge 1} \prod_{l \ge 0} (1 - (-1)^l q^{1 - l} x^i)^{-1}$ for commuting pairs in $\mathfrak{u}_m(q)$ (J. Fulman and R. Guralnick, *Ann. Comb.* 22 (2018), Theorem 3.7), which combined with `C18` (`hermSeries_isProdExpansion_iff`) and `C16`/`C20` yields the unconditional product identity of Corollary 14.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
