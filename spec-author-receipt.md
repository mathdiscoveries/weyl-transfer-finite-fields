# S3a spec-author receipt: `WeylTransferFiniteFields`

Role `lean-spec` (spec author: claude-opus-5-5, family claude), 2026-11-26.
Inputs: `../charter.md`, `../theoretician/report.md` (Section 1).

## Files
- `WeylTransferFiniteFields/Spec.lean`: frozen statements, `import Mathlib`
  only; 9 definitions (no `by`, no `sorry`), 12 theorems with `sorry`
  placeholder bodies.
- `WeylTransferFiniteFields/Sanity.lean`: 30 named theorems, 0 `sorry`, 0
  `example`: 12 non-vacuity witnesses, 9 affirmative and 9 negative
  definition tests. 4 `abbrev` witness matrices over `ZMod 2`.
- `WeylTransferFiniteFields/fidelity.json`: schema 2; `spec_author`; 15
  claim rows (12 proposed `exact`, 3 `unformalized`), each `exact` row
  bound to its kernel-statement SHA-256 and non-vacuity witness; 5 footgun
  sign-offs.
- `WeylTransferFiniteFields/fidelity-packet.json`: the Lean-only packet for
  `lean-backtranslator`.
- `WeylTransferFiniteFields/Verify.lean`: `#print axioms` for all 12 main
  theorems (they print `sorryAx` until `lean-author` proves them).

## Statement map (report Section 1 to Lean)

| Claim | Report | Lean theorem |
|---|---|---|
| C-1 | Theorem C, `p ∤ n` | `weylCount_eq_zero_of_not_dvd` |
| C-2 | Theorem C, transfer | `weylCount_transfer` |
| D1-1 | D1, `n = p` | `weylCount_char` |
| D1-2 | D1, `p = 2` | `weylCount_two_of_ringChar_eq_two` |
| A-1 | Theorem A, `p ∤ n` | `transposeWeylCount_eq_zero_of_not_dvd` |
| A-2 | Theorem A, transfer | `transposeWeylCount_transfer` |
| D2-1 | D2, `p` odd | `transposeWeylCount_char_of_ringChar_ne_two` |
| D2-2 | D2, `p = 2` | `transposeWeylCount_two_of_ringChar_eq_two` |
| B-1 | Theorem B, `p ∤ n` | `hermWeylCount_eq_zero_of_not_dvd` |
| B-2 | Theorem B, transfer | `hermWeylCount_transfer` |
| D3-1 | D3, `n = p` | `hermWeylCount_char` |
| D3-2 | D3, `p = 2` | `hermWeylCount_two_of_ringChar_eq_two` |
| C' | series FF(u^p) | unformalized (cited Feit-Fine) |
| B' | series FG(u^p) | unformalized (cited Fulman-Guralnick) |
| D2-3 | closed `|O_{2l+1}(q)|` polynomial, `p = 3` case | unformalized (classical order `[to check]`) |

G11 count from the gate: 12 of 15 claims stated in Lean (none proved yet).

## Translation choices
- Field generality: an arbitrary finite field `F : Type` with
  `p = ringChar F`, `q = Fintype.card F` (equivalent to "p prime, k ≥ 1,
  q = p^k" since every finite field has prime characteristic and prime-power
  order). Universe fixed at `Type`.
- Quotients `X = Y Z / W` are stated as `X * W = Y * Z` (W a positive group
  order); closed polynomials with `-` are stated in `ℤ`.
- Transfer theorems carry `0 < m` (report: `m ≥ 1` / `n ≥ 1`).
- Hermitian: `K` with `Fintype.card K = q ^ 2`, `A^* = (A.map (· ^ q))ᵀ`.
- `O_m`, `U_m` are the matrix sets `{g g^T = 1}`, `{g g^* = 1}` (report
  Section 0), counted by `Fintype.card`; `GL_m` is Mathlib's
  `GL (Fin m) F`.

## Gate receipts (logs in `../.runs/`, gitignored)
- `lake build`: see commit message for the final run.
- `ourotrix fidelity-packet -d lean -t WeylTransferFiniteFields`: PASS,
  0 footguns in the elaborated terms.
- `ourotrix check-lean -d lean -t WeylTransferFiniteFields -f -s`: Sanity
  checks pass; the only remaining errors are the downstream ones
  (`auditors` sign-off list empty; `backtranslation.json` missing).

## Next
`lean-backtranslator` renders `fidelity-packet.json` blind into English;
after audit, `Spec.lean` is frozen on `main` and `lean-author` proves
against it.
