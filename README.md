# Weyl Transfer Laws over Finite Fields: AB - BA = I Counts and Involution-Twisted Reductions

Lean 4.35 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/weyl-transfer-finite-fields
- **Repository:** https://github.com/mathdiscoveries/weyl-transfer-finite-fields
- **License:** Apache-2.0

## Scope and Coverage

This repository packages the `WeylTransferFiniteFields` Lean 4.35 + Mathlib library (20 library modules plus verification and sanity modules; 25 declarations verified in `Verify.lean`; zero `sorry` in the proof library, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only). Unified coverage (G11): **20 of 20 compared claims proved unconditionally in pure-kernel Lean 4** (Palomar Comparator PASS, `errors=[]`; 100% of self-contained claims in the companion paper), with **2 cited external Euler products (`E1`, `E2`) outside Lean** (`WeylTransferFiniteFields/BARRIERS.md`):

- **Vanishing, transfer, small-dimension, and closed odd-`p` counts (Theorems 1–6, Corollaries 7–12, Corollary 15, and `|O_{2l+1}(q)|`):** All six main theorems (transpose, Hermitian, and ordinary vanishing and transfer laws, with `O_r(q) = {g : g g^T = I_r}` in every characteristic including `p = 2`), all six small-dimension specializations (Corollaries 7–12), AND Corollary 15 (the closed odd-`p` polynomial for `T_p(q)` and `T_3(q) = q^2(q^2 - 1)` via a self-contained pure-kernel proof of `|O_{2l+1}(q)|` in `OddOrthogonal.lean`) are proved unconditionally in pure-kernel Lean 4.
- **Canonical reduction, Hermitian decomposition, and generating-series reductions (Propositions 21, 23, 26, Lemma 25, Corollaries 13–14):** `weyl_canonical_reduction` proves the canonical `p`-cycle reduction, group isomorphism (`Equiv` with multiplicativity) `Aut(V) -> Aut(W)`, and symmetric/Hermitian form-class transfer across all characteristics (Proposition 21, `Reduction.lean`); `herm_decomp_and_skew_bijection` and `hermNormalCount_eq_skewCommutingCount` prove the explicit unique Hermitian decomposition, general-`θ` skew-Hermitian bijection, and `ν^U_m(q) = C^U_m(q)` unconditionally in every characteristic (Lemma 25 and Proposition 26, `HermDecomp.lean`); `weylSeries_isProdExpansion_iff` and `hermSeries_isProdExpansion_iff` prove the exact `x = u^p` biconditional reductions of the ordinary and Hermitian generating series to the two cited external Euler products outside Mathlib (`E1` Feit–Fine 1960 and `E2` Fulman–Guralnick 2018 Theorem 3.7, documented in `WeylTransferFiniteFields/BARRIERS.md`). The three coefficient transfer laws of Proposition 23 (`weyl_series_coeff`, `transpose_series_coeff`, `herm_series_coeff`) are also proved inside the library and verified in `Verify.lean`.

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Henry Heatherly**, *"Matrices satisfying AB - BA = I"* (`doi:10.1080/00029890.1987.12000748`) — Theorems 5 and 6 (weylCount_eq_zero_of_not_dvd; weylCount_transfer, whose right-hand side |GL_{pm}(q)| * C_m(q) is positive since (0, 0) commutes) together prove the finite-field case of Heatherly's existence criterion: AB - BA = I_n has a solution over a...
- **Folklore**, *"Trace obstruction and Azumaya/Jordan-block folklore for AB - BA = I over finite fields"* — Theorems 1, 3, and 5 (transposeWeylCount_eq_zero_of_not_dvd, hermWeylCount_eq_zero_of_not_dvd, weylCount_eq_zero_of_not_dvd) independently prove the elementary linear-algebra trace obstruction (tr(PQ - QP) = 0 != n when char(F) does not divide n). As noted...
- **A. Adrian Albert**, *"Symmetric and alternate matrices in an arbitrary field, I"* (`doi:10.1090/S0002-9947-1938-1501952-6`) — Pages 386-396 read: Theorems 3-6 (characteristic-2 symmetric forms) and Theorems 9-10 (characteristic-2 Hermitian forms). Self-contained finite-field form classifications are proved as uncompared internal lemmas in WeylTransferFiniteFields/Forms.lean and...
- **Maurice Auslander and Oscar Goldman**, *"The Brauer group of a commutative ring"* (`doi:10.1090/S0002-9947-1960-0121392-6`) — Theorem 6.5 read in the original (Brauer group isomorphism Br(R) -> Br(R/m) for a complete local ring R), cited in Section 6.
- **Roman Bezrukavnikov, Ivan Mirković, and Dmitriy Rumynin**, *"Localization of modules for a semisimple Lie algebra in prime characteristic"* (`doi:10.4007/annals.2008.167.945`) — Sections 0-2 read (arXiv:math/0205144v8): Theorem 2.2.3 (Azumaya structure of D_X over T*X^(1) over an algebraically closed field), cited in Section 6.
- **Hui Chen**, *"Counting representations of deformed preprojective algebras"* (`https://hdl.handle.net/2097/35559`) — Ph.D. dissertation, Kansas State University (relevant chapters read in full): Theorem 1.3.4 and Corollary 5.3.1 (Jordan-quiver equivalence over an algebraically closed field of characteristic p, direct precedent for the ordinary case of Proposition 21)...
- **Jason Fulman and Robert Guralnick**, *"Enumeration of commuting pairs in Lie algebras over finite fields"* (`doi:10.1007/s00026-018-0390-4`) — Sections 1-3 read in arXiv:1611.05499v1: Theorem 1.1 (Feit-Fine restated), Theorem 3.7 (unitary Lie algebra commuting-pair generating series to which hermSeries_isProdExpansion_iff reduces Corollary 14 via x = u^p; the external product itself is not...
- **Vlad Roman**, *"The commuting variety of pgl_n"* (`doi:10.1016/j.jalgebra.2024.10.034`) — Relevant sections read (arXiv:2402.11106): Theorem A (for p | n over an algebraically closed field of characteristic p, {[A, B] = I} is irreducible of dimension n^2 + n/p) and Lemma 2.3 (Jordan-block necessity).
- **Vlad Roman and Robert M. Guralnick**, *"The variety of nilpotent pairs (A, B) with [A, B] = lambda I"* (`arXiv:2508.20199`) — Relevant sections read: Theorem 1 (for p | n over an algebraically closed field of characteristic p, the nilpotent variety X with [A, B] = lambda I, lambda = 0 included, is irreducible of dimension n^2) and Proposition 4 (conjugacy equivalence on the open...
- **Walter Feit and Nathan J. Fine**, *"Pairs of commuting matrices over a finite field"* (`doi:10.1215/S0012-7094-60-02709-5`) — Classical commuting-pair generating function over finite fields, to which weylSeries_isProdExpansion_iff reduces Corollary 13 via x = u^p (restated verbatim in Fulman-Guralnick Theorem 1.1; original 1960 full text not directly accessed; the external...
- **John R. Britnell and Mark Wildon**, *"On types and classes of commuting matrices over finite fields"* (`doi:10.1112/jlms/jdq088`) — Sections 1-2 read (arXiv:1001.0811): Theorem 2.8 characterizes when similarity classes over F_q commute in terms of their types.
- **Jason Fulman, Robert M. Guralnick, and Richard Stong**, *"Enumerating orbits of finite classical groups on their Lie algebras"* (`arXiv:2611.22082`) — Full text searched, not read cover to cover: adjoint orbit enumeration on finite classical Lie algebras; the search found no AB - BA = I.
- **Yifeng Huang**, *"Counting on the variety of modules over the quantum plane"* (`arXiv:2110.15570`) — Full text searched, not read cover to cover: finite-field counts for the multiplicative quantum-plane relation AB = zeta BA; the search found no additive Weyl relation.
- **Caden Young**, *"Sharp exponential asymptotics for normal sign matrices"* (`arXiv:2607.15294`) — Sections 1 and 5 read: Proposition 5.1 bounds commuting symmetric pairs over F_2 from above.
- **Robert B. Feinberg**, *"The identity as a matrix commutator"* (`doi:10.1080/03081087908817267`) — Necessity of the Jordan-block condition for [A, B] = I as recorded in Roman Lemma 2.3 (used only on the alternative route noted in Section 6; original full text not directly accessed).
- **Larry C. Grove**, *"Classical Groups and Geometric Algebra"* (`doi:10.1090/gsm/039`) — Classical odd orthogonal group order |O_{2l+1}(q)| (book text not directly accessed; previously cited for Corollary 15 and now proved from scratch inside the Lean 4 kernel in WeylTransferFiniteFields/OddOrthogonal.lean as orthogonalCount_odd, yielding...
- **Philippe Revoy**, *"Algèbres de Weyl en caractéristique p"* (Zbl 0265.16007) — Centre F[x^p, y^p] of the Weyl algebra in characteristic p as credited by Roman and Chen (original full text not directly accessed; Gallica blocked automated access).
- **OEIS Foundation Inc.**, *"Number of normal matrices of order n over GF(2) (OEIS A308088)"* (`https://oeis.org/A308088`) — Read in full: lists nu_m(2) = 2, 8, 80, 1472, ... and records V. Jovovic's Oct 19, 2026 two-product formula (stated there without proof), agreeing across all 14 listed terms with exact computation in the companion paper's the companion verification script.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline.
