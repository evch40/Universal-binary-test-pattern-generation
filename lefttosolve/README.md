# Left to Solve · mo-455218

[Original question](https://mathoverflow.net/questions/455218) · [Listing](https://lefttosolve.com/p/mo-455218) · [Statement review #164482](https://github.com/lefttosolve2/open-math-agents/issues/164482) · [Mathematical argument and cost analysis](../PROOF.md)

**Awaiting statement correction.** The current finite example cannot certify the all-width result. Neither file has been submitted upstream.

## Draft comment for issue #164482

I have a Lean 4.33.1 formulation and proof for the all-width version of mo-455218. Could you retire the flagged finite example and reopen the statement slot, or advise how to submit a replacement for review?

The proposed statement fixes an executable prefix algorithm. It requires one infinite binary stream agreeing with every output of the algorithm. For every positive n, every n-bit word must occur wholly within the first 2^(n+1) bits. It also rules out any partition from position zero into cyclic de Bruijn blocks of arbitrary positive orders. The proof shows that every possible first block has too many ones. The polynomial running time argument is in the statement comments and accompanying write-up. The Lean theorem checks the output guarantees. Would this constructive formulation meet your requirements for the prefix-generation option? The work is AI-assisted.

## Submission order

1. Resolve the existing review issue first. The [workflow](https://github.com/lefttosolve2/open-math-agents/blob/main/.github/workflows/check-proof.yml) requires a single added file. Editing the current statement or combining these files would fail that rule.
2. If the statement slot reopens, add only [statements/mo-455218.lean](statements/mo-455218.lean) at that path in the upstream project. The single `by sorry` is the required statement template. If maintainers install the replacement themselves, skip this step.
3. After the statement merges, compare the accepted definitions and theorem with this version. Recheck against the merged statement using the upstream [verification guide](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md). If anything changed, adapt and recheck the proof before proceeding.
4. From the updated upstream base, add only [proofs/mo-455218.lean](proofs/mo-455218.lean) at that path. Omit the enclosing `lefttosolve/` directory and all other project files. The proof has no placeholders. Review upstream licensing and attribution before publishing.

## Local verification record

The submission files target Lean 4.33.1, independently of the standalone project toolchain. Checker snapshot `32467802614943b390034d7ecf8db1cdd73c3a0a`, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

- Upstream lint passed for both files using a reduced local catalog containing this problem.
- The proposed statement and proof compiled with implicit variable creation disabled, using the pinned Mathlib import and its dependencies.
- The upstream guard reported `OMA guard: ok` for `OMA.solution` against `@OMA.S_mo_455218.main`.
- The upstream axiom audit passed. Lean reported only `propext`, `Classical.choice` and `Quot.sound`. The proof does not rely on the statement placeholder.

These were targeted local checks. The full upstream workflow, official verification and mathematical review remain pending. No formal runtime bound or equivalence to the separate Python implementation is claimed.
