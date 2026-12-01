# Claim sheet: commutator-identity counts over finite fields (inv-r1 ZQ01-ZQ03)

Theoretician-builder, Phase A, 2026-11-25. Inputs: `falsifier-record/stage1-falsify-ZQ/proof.md`, `verdict.md`; `falsifier-blind/stage1-gemini-audit/verdict.md` (repairs folded in, marked); scout pre-vet `docs/scout/prevet-2026-11-24/inv-r1-ZE-ZQ/ZQ/prevet.md`; `prior-work/`. ZQ02 and ZQ03 lead. ZQ01 follows from the Azumaya property in a few lines (Section 7) and is presented as a consequence of known structure.

## Status at a glance

| Statement | Status | Rests on |
|---|---|---|
| Theorem A (ZQ02) | proved; computed | Prop. R; Lemmas 3.1-3.3; Lemma K |
| Theorem B (ZQ03) | proved; computed | Prop. R; Lemma 3.4; Lemma K |
| Theorem B' (ZQ03 series) | proved given cited theorem; computed | Thm B; Lemma 5.1; Fulman-Guralnick 2018 (abstract, sec. 1 read; conventions [to check]) |
| Theorem C (ZQ01) | proved (two proofs); computed; folklore-level | Prop. R + Lemma K; or Revoy [to check] + local splitting (Sec. 7) |
| Theorem C' (ZQ01 series) | proved given cited theorem; computed | Thm C; Feit-Fine 1960 (original [to check]) |
| D1 (ZQ01, n = p; 2x2, p = 2) | proved; computed | Thm C |
| D2 (ZQ02, n = p) | proved; computed | Thm A; closed polynomial uses classical |O_{2l+1}(q)| [to check] |
| D3 (ZQ03, n = p; 2x2, p = 2) | proved; computed | Thm B; |U_2(q)| (Sec. 6) |
| Prop. R (reduction with Aut groups and form classes) | proved | elementary linear algebra |

"Computed" = checked by `builder/verify_wt.py` on the range of Section 8 by exact enumeration.

## 0. Notation
p prime, k >= 1, q = p^k; sigma(x) = x^q on F_{q^2}. A^* = (sigma(a_ji)).
W_n(q) = #{(A,B) in M_n(F_q)^2 : AB - BA = I}; T_n(q) = #{A in M_n(F_q) : AA^T - A^TA = I}; H_n(q) = #{A in M_n(F_{q^2}) : AA^* - A^*A = I}; C_m(q) = commuting pairs in M_m(F_q); nu_m(q) = #{X : XX^T = X^TX}; nuU_m(q) = #{X in M_m(F_{q^2}) : XX^* = X^*X}. O_m(q) = {g : gg^T = I} (isometry group of the dot product, in every characteristic; in char 2 a bilinear, not quadratic, form); U_m(q) = {g in GL_m(F_{q^2}) : gg^* = I}. For m = 0 all counts and orders are 1 (repair from the stage 1 audit: ZQ01-4).

## 1. Statements, exactly as proved
**Theorem A (ZQ02).** For all primes p, k >= 1, q = p^k, n >= 1: T_n(q) = 0 if p does not divide n; T_{pm}(q) = |O_{pm}(q)| nu_m(q) / |O_m(q)| for m >= 1.
**Theorem B (ZQ03).** Same quantifiers: H_n(q) = 0 if p does not divide n; H_{pm}(q) = |U_{pm}(q)| nuU_m(q) / |U_m(q)|.
**Theorem B'.** sum_{n>=0} H_n(q) u^n/|U_n(q)| = prod_{i>=1} prod_{l>=0} (1 - (-1)^l q^{1-l} u^{pi})^{-1} (power series in u, coefficients absolutely convergent).
**Theorem C (ZQ01).** W_n(q) = 0 if p does not divide n; W_{pm}(q) = |GL_{pm}(q)| C_m(q)/|GL_m(q)|.
**Theorem C'.** sum_{n>=0} W_n(q) u^n/|GL_n(q)| = prod_{i>=1} prod_{j>=0} (1 - q^{1-j} u^{pi})^{-1}.
**D1.** W_p(q) = q^2 |GL_p(q)|/(q-1); p = 2: W_2(q) = q^3(q^2-1).
**D2.** p odd: T_p(q) = q|O_p(q)|/2 = q^{l^2+1} prod_{i=1}^{l}(q^{2i}-1), l = (p-1)/2 (classical order of O_{2l+1}(q)); p = 3: q^2(q^2-1); p = 2: T_2(q) = q^2.
**D3.** H_p(q) = q^2|U_p(q)|/(q+1); p = 2: H_2(q) = q^3(q^2-1).
**Proposition R.** F finite of char p; settings (ord) no form, (sym) F = F_q with a nondegenerate symmetric bilinear form, (herm) F = F_{q^2} with a nondegenerate Hermitian form. A Weyl object (V,P,Q[,B]) has PQ - QP = 1 and Q = P^dag in form settings; a commuting object (W,C,D[,B_W]) has CD = DC and D = C^dag. Then (1) p | dim V; (2) restriction to the zero eigenspace of a canonical L is a bijection on isomorphism classes, dim pm to dim m, and induces Aut(V) = Aut(W); (3) (herm): no form condition; (sym), p odd: B is the dot product iff B_W is delta times the dot product, delta = prod_{i=0}^{p-1} (-1)^i i! (delta = 1 for p = 3, 3 for p = 5); p = 2: iff B_W is the dot product.

## 2. Proof of Proposition R
**2.1** [P,Q^k] = kQ^{k-1}, [P^k,Q] = kP^{k-1}; so C = P^p, D = Q^p commute with P, Q and each other.
**2.2 (pure powers).** N = |F|^{n!}. For T on dim <= n: T^N is the semisimple part (Jordan form over the algebraic closure: eigenvalues have degree d <= n, d | n!, so lambda^N = lambda; nilpotent part^N = 0), T - T^N nilpotent, T^{N^2} = T^N. Define C_s = C^N, u = C - C^N, a = C^{N^2/p}, likewise D_s, v, b; a^p = C_s. All are integer polynomials in C or D, so (repair from the stage 1 audit: ZQ01-1, ZQ01-2, ZQ03-2): they commute with P, Q, C, D and each other; they restrict and sum correctly on invariant subspaces; intertwiners intertwine them; and u^dag = v, a^dag = b, C_s^dag = D_s (the adjoint is anti-multiplicative and fixes integers, also when sigma-semilinear). This replaces the Stage 1 "by uniqueness".
**2.3 Reduction.** X = P - a, Y = Q - b: [X,Y] = 1, X^p = u, Y^p = v, X^dag = Y. z = uv nilpotent; t = -sum_j z^{p^j}, t^p - t = z, t^dag = t. E = XY: XE = (E+1)X, X^kY^k = E(E+1)...(E+k-1), E^p - E = z. L = E - t has L^p = L, V = sum V_i, V_i = ker(L+i). X: V_i -> V_{i+1}, Y: V_i -> V_{i-1}; XY = t - i on V_i, YX = t - i on V_{i-1}, invertible for i != 0, so X: V_{i-1} -> V_i is an isomorphism, dim V_i = m, n = pm. C, D commute with L, so preserve W = V_0 (repair from the stage 1 audit). Form settings: L^dag = L, and (j-i)B(x,y) = 0 gives V_i orthogonal to V_j; B|_W is nondegenerate and (C|_W)^dag = D|_W.
**2.4 Inverse.** On W: g_0 = 1, g_i = prod_{j<=i}(t-j), t g_{p-1} = uv. On p copies: X~(w)_i = (w)_{i+1}, X~(w)_{p-1} = (uw)_0; Y~(w)_i = ((t-i)w)_{i-1}, Y~(w)_0 = (g_{p-1}^{-1} v w)_{p-1}. Then X~Y~ = t - i and Y~X~ = t - i - 1 on copy i, so [X~,Y~] = 1, X~^p = diag u, Y~^p = diag v. P~ = X~ + diag a, Q~ = Y~ + diag b, P~^p = diag C. Forms: B_i(x,y) = B(x, g_i y); g_i^dag = g_i, so B_i is symmetric/Hermitian (repair from the stage 1 audit: ZQ03-3); the X~^dag = Y~ checks hold between copies and at the wrap-around; b g_i = g_i b gives diag(a)^dag = diag(b) (repair from the stage 1 audit: ZQ02-2).
**2.5 Round trips.** R(I(W)) = W: the canonical operators of I(W) are diagonal (pure powers), and L~ = -i on copy i. I(R(V)) = V via Phi((w)_i) = X^i w: Phi intertwines X; it intertwines Y using YX = t - i, Y^iX^i = g_i and injectivity of Y^{p-1} on V_{p-1}; and it is an isometry since B(X^ix, X^iy) = B(x, g_i y).
**2.6 Aut** (repair from the stage 1 audit: ZQ01-3). Isomorphisms restrict to V_0; isomorphisms of W extend diagonally (isometries for B_i). Restriction is a homomorphism; it is injective because V = sum X^i V_0 and psi(X^i w) = X^i psi(w); it is surjective via Phi phi~ Phi^{-1}.

## 3. Form classes
**3.1** q odd: forms of equal dimension are isometric iff their determinants agree mod squares. Proof: a nondegenerate form diagonalizes; {ax^2} and {c - by^2} have (q+1)/2 elements each, so they meet; hence <a,b> = <1,ab> and <a_1..a_d> = <1,..,1,prod a_i>.
**3.2** det g_i = c_i^m with c_i = (-1)^i i!, so det B~ = det(G)^p delta^m. For p odd this is a square iff det G = delta^m mod squares (repair from the stage 1 audit: ZQ02-3, the only-if direction) iff B_W = delta.dot. delta.dot has transpose as adjoint and O_m as isometry group, even for non-square delta and odd m.
**3.3** q even: a form is either alternating or the dot product. Proof: split off norm-one lines (perfectness), split the alternating part into hyperbolic planes, absorb each plane via h+e, h+f, h+e+f (repair from the stage 1 audit: ZQ02-4). For p = 2, B_1(x,x) = B(x,x) + B(x,tx), and B(x, z^k x) = B(v^k x, v^k x) = 0 when B is alternating; so B~ is the dot product iff B_W is.
**3.4** Hermitian forms are all standard: if every norm vanished, Tr(lambda H(x,y)) = 0 for all lambda, and Tr has degree q < q^2, so H = 0 (char 2 included; repair from the stage 1 audit: ZQ03-4); the norm map is onto F_q^x; induct.

## 4. Counting
Lemma K: |S|/|G| = sum over orbits of 1/|Stab|. Thm A: p not dividing n gives 0 by the trace. O_n-orbits on solutions = isomorphism classes of Weyl objects with dot form; Stab = Aut, since an isometry commuting with A commutes with A^T (repair from the stage 1 audit: ZQ02-5). By R(2,3) this equals the sum over commuting objects with form delta'.dot (delta' = delta for p odd, 1 for p = 2), which is nu_m/|O_m|. Thm B: same with U_n and 3.4. Thm C: same with GL_n.

## 5. Series
C': substitute x = u^p in Feit-Fine sum_m C_m x^m/|GL_m| = prod_i prod_j (1 - q^{1-j} x^i)^{-1}, with the n = 0 convention (repair from the stage 1 audit: ZQ01-4). Lemma 5.1: A = H + eK uniquely (H, K Hermitian); AA^* - A^*A = (e^q - e)[H,K]; scaling by theta (theta^q = -theta; theta = 1 for p = 2) maps Hermitian pairs onto skew-Hermitian pairs, so nuU_m = commuting pairs in u_m(q). B': Fulman-Guralnick's series for u_m(q) at u^p; GU(m,q) = U_m(q) by 3.4.

## 6. Corollaries
D1: C_1 = q^2, |GL_1| = q - 1. D2: nu_1 = q; |O_1| = 2 (q odd), 1 (q even); |O_2(2^k)| = q (rows (a, a+1), (a+1, a)). D3: nuU_1 = q^2, |U_1| = q + 1; |U_2(q)| = q(q-1)(q+1) * (q+1).

## 7. Azumaya route (tested)
A_1 = F_q<x,y>/(xy - yx - 1), centre Z = F_q[x^p, y^p]. (R1) A_1 is Azumaya of rank p^2 over Z (Revoy 1973 [to check]; Bezrukavnikov-Mirkovic-Rumynin 2008 [to check]). (R2) An Azumaya algebra over a complete local ring with finite residue field is M_p (Brauer group of a Henselian ring injects into Br of its residue field [to check]; Wedderburn). A finite-dimensional module splits over the maximal ideals of Z. Morita equivalence divides dimension by p and preserves Aut. So n-dimensional modules correspond to n/p-dimensional Z-modules (commuting pairs), and Lemma K gives Theorem C. Verdict: the route works, and ZQ01 is folklore-level; the explicit reduction is a hands-on form of the same splitting. Form versions: a tau-hermitian Morita argument (tau: x <-> y swaps the central generators) would need tau-compatible splittings, the delta twist and the char-2 alternating separation. It was not carried out; Theorems A and B rest on Section 2. That an expert may call A and B routine is a recorded risk.

## 8. Computation
`builder/verify_wt.py` (stdlib, integers and Fractions, zero code shared with the Stage 1 seats) checks `claims.json` (sha256 bce3307b...) against enumeration. One matrix is enumerated and the rest is solved by elimination over F_q. Exact reductions: scalar shifts; for ZQ02 with q odd, a tr(K^2) = tr(K^4) = 0 prefilter (tr M = 2 tr([M,K]S) = 0). |O|, |U| are counted as orthonormal frames. A claim with no case in range is an error.
- Default range: ZQ01 for q in {2,3,4,5,7,8,9} and n <= 2, plus (2,3), (2,4), (3,3), (4,3); ZQ02 for n <= 2 plus (2,3..6), (3,3..5), (4,3), (4,4), (5,3), (5,4), (7,3), (9,3); ZQ03 at (2,1..4), (3,1..3), (4,1..3), (5,1..2).
- Calibrations: Feit-Fine m <= 4 at q = 2, m <= 2 elsewhere; Fulman-Guralnick at (2, <=3), (3, <=2), (4, <=2), (5, 1).
- Extended range: ZQ02 at (3,6) and (5,5).
- Default: CLEAN, 115 checks, 27-73 s. Extended (-x -j 4): CLEAN, 120 checks, 586 s; T_6(3) = 107775360, T_5(5) = 46800000.
- Mutants: 45/45 rejected, each on its target; the clean file passed 1/1.
- The swap of nuU_m for C_m is caught only at (2,3) (7456 vs 6112).
- n/p >= 2 is reached only at p = 2, plus ZQ02 at (3,6).
- Pre-registered marks: exit 0 = every claim checked and equal; any mismatch or unchecked claim = exit 1.

## 9. Prior work
- **Credited:**
  - Heatherly 1987, Amer. Math. Monthly 94:979-980, doi 10.2307/2322606: the existence criterion char R | n (zbMATH review read); the snippet prints the counting question; full text [to check]. Credited as the printed question; the p | n part is his.
  - Feit-Fine 1960, Duke 27, doi 10.1215/S0012-7094-60-02709-5 [to check].
  - Fulman-Guralnick arXiv:1611.05499 (read in part).
  - Huang arXiv:2110.15570: counts AB = zeta BA; the nearest neighbour, does not treat AB - BA = I.
  - OEIS A308088: nu_m(2), which matches the verifier.
  - Abstracts only: Bryan-Morrison 1206.5864, May-Yang 2608.12506, Fulman-Guralnick-Stong 2611.22082.
- **Folklore:** Theorems C, C' and D1, via Section 7.
- **Unread [to check]:** Heatherly full text; Feit-Fine original; Revoy 1973; BMR 2008; Book of Involutions; the 1972 ProQuest thesis; Huang's 2022 thesis; classical orders of O_{2l+1}(q); MacWilliams 1969 (recalled, not in the logged searches).
- **Not searched:** CORE, Stack Exchange, OpenAlex citation chase, Semantic Scholar citers of Heatherly.
- **Increment over print:**
  - ZQ01: the closed count and the series FF(u^p), answering Heatherly's question; folklore-level; no printed statement of the count was found in the searches logged.
  - ZQ02: the transfer to normal matrices with orthogonal group orders in every characteristic, including p = 2; not found in the searches logged.
  - ZQ03: the transfer to unitary-normal matrices and the series FG(u^p); not found in the searches logged.
- **Scoop risk:** Huang's group.

## 10. Open or weakened
Nothing was weakened. C' and B' rest on cited theorems that are calibrated on small m only. Section 7 rests on unread sources, but Theorem C does not depend on it. The verifier reaches m >= 2 only for p = 2 and (3,6). The Stage 1 censuses at n = 8 were not re-run. The hermitian Morita route was not done.

## 11. Repairs index
| Repair | Section |
|---|---|
| ZQ01-1, ZQ01-2 | 2.2 |
| ZQ01-3 | 2.6 |
| ZQ01-4 | 0, 5 |
| ZQ02-1 | 2.2, 2.6 |
| ZQ02-2 | 2.4 |
| ZQ02-3 | 3.2 |
| ZQ02-4 | 3.3 |
| ZQ02-5 | 4 |
| ZQ03-1 | 2.2, 2.6, 4 |
| ZQ03-2 | 2.2 |
| ZQ03-3 | 2.4 |
| ZQ03-4 | 3.4 |
