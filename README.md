# One binary test stream for every word length

**Evyavan Choudhary** · Electrical engineering student, Georgia Institute of Technology

[Lean theorem](Main.lean) · [Construction and proof](PROOF.md) · [Python generator](stream.py) · [MathOverflow 455218](https://mathoverflow.net/questions/455218)

A serial test pattern usually targets a particular register width. Can one stream exercise every input of **every** width, without knowing the largest width in advance? This project gives a constructive answer to the question posed by *lyrically wicked* on MathOverflow.

## Result

There is one infinite binary stream $B$ such that, for every $n \geq 1$, **all $2^n$ words of length $n$ occur in the first $2^{n+1}$ bits**. The windows are contiguous and do not wrap around. No prefix of length $2^d$ is a cyclic de Bruijn sequence of order $d \geq 1$, so the stream cannot start with a concatenation of such blocks in any order.

The first 14 bits already illustrate the idea:

```text
11100011111010
```

Slide a three-bit window across this prefix. The first occurrences, in order, are `111`, `110`, `100`, `000`, `001`, `011`, `101` and `010`. All eight words appear before the 16-bit deadline. In a shift register this gives exhaustive **input coverage** after the first full window is available. Fault detection still depends on the circuit and its response checker.

## How the construction works

At width $n$, each word is an edge from its first $n-1$ bits to its last $n-1$ bits. An Euler tour spells the edge labels one bit at a time. The question is how to pass from one width to the next without spending too many bits.

1. **Reserve three words.** Remove the cycle traced by the three phases of `001001…`. At even widths, duplicate the all-ones loop. The resulting graph is still balanced and admits a closed Euler tour from the chosen suffix.
2. **Share one bridge across two widths.** After the tour, extend the periodic suffix by four bits at even widths and one at odd widths. At width 4 the bridge `0100100` contains the three omitted four-bit words *and* the three needed at width 5.
3. **Count lengths and ones.** Even stages end at $2^{n+1}$ bits, odd stages from width 3 onward at $2^{n+1}-2$. Every prefix of length $2^d$ for $d \geq 1$ has more ones than zeros. A cyclic de Bruijn block of that order would have equal counts.

The [proof note](PROOF.md) gives the connectivity argument, the stage invariant and the cost analysis. The exclusion concerns a first complete cyclic block, not de Bruijn words embedded later in the stream.

## Verification and computation

[`Cover.certified`](Main.lean) proves that `Cover.generate m` returns the first $m$ bits of one fixed stream, that the coverage bound holds for every positive width, and that no first block of the specified kind exists. In the code, `DeBruijn k` denotes order $k+1$. Both `Cover.certified` and `Cover.result` use only `propext`, `Classical.choice` and `Quot.sound` in the axiom audit.

From the repository root with [elan](https://github.com/leanprover/elan) installed, [`lean-toolchain`](lean-toolchain) selects **Lean 4.36.0**. Only the Lean standard library and local modules are needed.

```sh
lake build
lake env lean Main.lean
lake env lean --run Demo.lean 64
```

For larger samples, use **Python 3.10+** with no third-party packages:

```sh
python -m unittest -v
python stream.py 64
```

The Python traversal takes $O(m)$ time and $O(m)$ auxiliary words for $m$ output bits on a word RAM. The list-based Lean implementation has a conservative polynomial bound. These are analytical bounds for prefix generation, not Lean-verified runtime or random-access guarantees. The [Python tests](test_stream.py) check coverage through width 17. The two programs can choose different Euler tours, so compare their coverage and prefix consistency rather than their exact strings.

## Submission and contributions

The [earlier Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/506410e2f8936d61d89a4e7861223de6ecbe46af/statements/mo-455218.lean) checks only widths 1–3 of a fixed example. This proof treats **all** positive widths. [PR #277357](https://github.com/lefttosolve2/open-math-agents/pull/277357) proposes the all-width statement and proof; [PR #278157](https://github.com/lefttosolve2/open-math-agents/pull/278157) isolates the statement correction for review. The [project entry](https://lefttosolve.com/p/mo-455218) tracks the catalogue separately from this standalone proof.

Evyavan Choudhary directed the investigation and provided mathematical guidance. AI agents assisted with the construction, proof development, Lean formalization and implementation.

<details>
<summary>Guide to the Lean modules</summary>

| File | Role |
|---|---|
| [Words.lean](Words.lean) | Binary enumeration, size, degree balance and label counts |
| [Period.lean](Period.lean) | The three rotations of the periodic stream and bridge coverage |
| [Euler.lean](Euler.lean) | Executable tour construction, walk rotation and proof of exhaustion |
| [Graph.lean](Graph.lean) | Edge deletion and connectivity by shifting toward all ones |
| [Tour.lean](Tour.lean) | Verified modified tour, spelling, length and weight |
| [Chain.lean](Chain.lean) | Stage invariant and the alternating deadlines |
| [Main.lean](Main.lean) | Infinite stream, finite generator and the final theorems |
| [Demo.lean](Demo.lean) | Axiom checks and command-line example |

</details>
