# S3b lean-author receipt: `WeylTransferFiniteFields`

Role `lean-author` (proof author: claude-opus-5-5, family claude), 2026-11-26.
Brief: `../.pipeline-briefs/lean-author.md`. Inputs: frozen `Spec.lean`
(statements of `25c9a63`), `../theoretician/report.md`.

## Layout
- `Spec.lean`: frozen and untouched (`git diff` empty). It is the only file
  that imports `Mathlib`; no library file imports `Spec.lean`.
- `Basic.lean` restates the nine counts verbatim and proves the twelve Spec
  theorems in namespace `WeylTransferFiniteFields`, each as `unfold <count>`
  plus a lemma from namespace `WeylTransferFiniteFields.Proofs`.
  `WeylTransferFiniteFields.lean` and `Verify.lean` import only `Basic`.
  Every library file uses targeted `Mathlib.*` imports.
- Proof modules (lines):
  - `Trace` (38): the trace obstruction, `p ∤ n ⇒` count 0.
  - `Algebra` (442), `Weyl` (120), `Blocks` (230), `Model` (433),
    `Structure` (623): every Weyl pair on `F^(pm)` is conjugate to a model
    pair `(Pt C D, Qt C D)` built from a commuting pair `(C, D)` on `F^m`;
    intertwiners of model pairs are block-diagonal lifts (`weyl_structure`).
  - `TransferGL` (245): the map `(g, C, D) ↦ (g Pt g⁻¹, g Qt g⁻¹)` has every
    fibre of size `|GL_m|`, giving `weyl_transfer_gl` (Theorem C).
  - `Star` (382), `SigmaTransfer` (469): the `σ`-twisted transfer
    `sigma_transfer` for `A ↦ (A.map σ)ᵀ`, by double counting over
    `GL × W` and the bijection `H₀ ↦ J · lift (δ⁻¹ H₀)`.
  - `Forms` (608), `FormClasses` (388): the class hypotheses (Hermitian:
    `δ = 1`; symmetric, `p` odd: `δ = ∏ⱼ ∏_{i<j} (−(i+1))` with the square
    class of the determinant; `p = 2`: `δ = 1` with the nonalternating
    condition), giving `transpose_transfer` (Theorem A) and `herm_transfer`
    (Theorem B).
  - `Small` (111): the `1 × 1` counts `C_1 = q²`, `|GL_1| = q − 1`,
    `ν_1 = q`, `|O_1| = 2` (q odd), `νU_1 = q²`, `|U_1| = q + 1`.
  - `TwoByTwo` (176), `Hermitian` (265): the `2 × 2` counts in
    characteristic 2.
- `Verify.lean` (21): `#print axioms` for all 12 Spec theorems.
  `Sanity.lean` (244): unchanged; builds.
- Total: 5203 lines over 19 `.lean` files (Spec 189 and Sanity 244
  included), under the 10,000-line ceiling.
- No `SpecBlind.lean` exists, so no `SpecEquiv.lean` bridge is required.

## Status by claim (G11 count: 12 of 12 Spec theorems proved; 12 of 15 claims in `fidelity.json` are Spec rows, the other 3 are `unformalized` by the spec author)

| Claim | Lean theorem (`WeylTransferFiniteFields.`) | Status | Proof route |
|---|---|---|---|
| C-1 | `weylCount_eq_zero_of_not_dvd` | proved | `Proofs.card_eq_zero_of_commutator` (trace) |
| C-2 | `weylCount_transfer` | proved | `Proofs.weyl_transfer_gl` |
| D1-1 | `weylCount_char` | proved | C-2 at `m = 1`, `card_comm_one`, `card_GL_one` |
| D1-2 | `weylCount_two_of_ringChar_eq_two` | proved | `Proofs.card_weyl_two` |
| A-1 | `transposeWeylCount_eq_zero_of_not_dvd` | proved | `Proofs.card_eq_zero_of_commutator` |
| A-2 | `transposeWeylCount_transfer` | proved | `Proofs.transpose_transfer` |
| D2-1 | `transposeWeylCount_char_of_ringChar_ne_two` | proved | A-2 at `m = 1`, `card_orth_one`, `card_normal_one` |
| D2-2 | `transposeWeylCount_two_of_ringChar_eq_two` | proved | `Proofs.card_transpose_weyl_two` |
| B-1 | `hermWeylCount_eq_zero_of_not_dvd` | proved | `Proofs.card_eq_zero_of_commutator` |
| B-2 | `hermWeylCount_transfer` | proved | `Proofs.herm_transfer` |
| D3-1 | `hermWeylCount_char` | proved | B-2 at `m = 1`, `card_unitary_one`, `card_herm_normal_one` |
| D3-2 | `hermWeylCount_two_of_ringChar_eq_two` | proved | `Proofs.card_herm_weyl_two` |

C', B' and D2-3 are rows the spec author marked `unformalized`; they have
no Spec theorem and are outside this stage.

## D1-1 and the transfer laws

D1-1 (`W_p(q) (q − 1) = q² |GL_p(q)|`) is no longer a separate normal-form
argument: it is C-2 at `m = 1`, where `C_1(q) = q²` and `|GL_1(q)| = q − 1`,
moved to `ℤ`. C-2 itself follows the theoretician's Proposition R without
orbit sums. `Structure.weyl_structure` shows that, for `M = N!` with `N`
the sum of the two matrix-space sizes (so `x^(p^(2M)) = x^(p^M)` for every
matrix), each Weyl pair is `g (Pt C D, Qt C D) g⁻¹` for a commuting pair
`(C, D)` determined up to `GL_m`-conjugacy, and `TransferGL.card_fiber`
counts the fibres of `(g, C, D) ↦ (g Pt g⁻¹, g Qt g⁻¹)` as `|GL_m|`. A-2
and B-2 reuse that torsor with `σ`-twisted conjugation: the count of `g`
with `(st g) g` in a given class is `#{good H} · |U|`, and the classes are
matched block by block through `J = bdiag (k ↦ gP (st t) k)`, which turns
`st Pt` and `st Qt` back into `Qt` and `Pt` (`Star.J_Pt`, `Star.J_Qt`).
D2-1 and D3-1 are A-2 and B-2 at `m = 1`.

## Gate receipts
Run 2026-11-26, Lean 4.35 / Mathlib from the existing `.lake`.

- `lake build`: `Build completed successfully (2040 jobs).`
- `lake env lean WeylTransferFiniteFields/Verify.lean`: all 12 Spec
  theorems print `[propext, Classical.choice, Quot.sound]`.
- Static scan of the library (Spec excluded): no `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe`, `implemented_by`, `extern` or `set_option`
  (the two hits for the words `sorry` and `native_decide` are in docstrings
  of `Verify.lean` and `Sanity.lean`). `import Mathlib` appears only in the
  frozen `Spec.lean`.
- The gate command of the brief (no `-f`), receipt
  `WeylTransferFiniteFields/receipt.json`: exit 1, `"Statement-fidelity
  manifest check failed"`. That run stops before the build, with exactly two
  errors, both left to `lean-auditor`: `fidelity.json: stale sources_sha256
  (b85c7500ea02 != current 129951191eab)` and `fidelity.json: missing
  non-empty auditors sign-off list`. `fidelity.json` was written by
  `lean-spec` with 15 claim rows, so it is not read as a pre-audit scaffold
  even without `-f`. I did not edit it.
- The same gate with `-a` pointing at an empty folder
  (`../.runs/no-audit`, so `fidelity.json` is not read), receipt
  `WeylTransferFiniteFields/receipt-no-fidelity.json`: exit 0,
  `status: PASS`, `mode: full_kernel_build`, `declarations_verified: 12`,
  `kernel_bound: true`; `kernel_audit.ok: true`,
  `spec_comparator_checked: 21`, `spec_mismatches: []`, 9 trusted
  definitions (the Spec counts); `kernel_fidelity.ok: true`, 0 errors, 0
  orphan instances; `sanity.ok: true` (12 nonvacuity witnesses, 9 positive
  and 9 negative tests). `sources_sha256 = 129951191eab953a…`; Spec.lean
  sha256 `5d1df3e47eb7db3b…` (unchanged since `5724c05`).
- `Sanity.lean` builds (checked by the gate's kernel step above).
- The 5 `nat_truncating_sub` spec footguns are the static ones on
  `Spec.lean` lines 42, 56, 83, 116 and 186, already present in the spec
  author's `footgun_signoffs`. None comes from the proofs.
