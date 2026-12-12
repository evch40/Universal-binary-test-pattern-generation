# Universal binary test-pattern generation

One binary stream covers every width. For every positive integer **n**, each of the **2ⁿ** binary words of length **n** occurs as a contiguous window within the first **2ⁿ⁺¹** bits. No wraparound is needed. The generator takes no maximum width as a design parameter.

This repository gives a constructive answer to [MathOverflow 455218](https://mathoverflow.net/questions/455218). The proof checks the unbounded question. The [Left to Solve entry](https://lefttosolve.com/p/mo-455218) flags an earlier formalization that tests only widths 1 through 3. This project is independent of that formalization and has not been reviewed or accepted there.

## Run the verification

Use Lean 4.36.0 with Lake. The project imports only the Lean standard library and local modules. With elan installed, the toolchain file selects the version.

```sh
lake build
lake env lean Main.lean
lake env lean --run Demo.lean 64
python -m unittest -v
python stream.py 64
```

The Lean demo prints the axiom audit and then the generated bits. The last two commands use Python 3.10 or later with no third-party packages. The two implementations choose different Euler tours, so compare coverage and prefix consistency instead of exact strings.

## What the proof establishes

[Main.lean](Main.lean) contains the top-level theorem `Cover.certified`. Its three conclusions apply to the executable function `Cover.generate`.

1. Every length request returns a prefix of the same infinite stream.
2. Every positive width meets the deadline, with ordinary contiguous list infixes.
3. No initial block of length 2ᵈ is a cyclic binary de Bruijn sequence of order d for any d ≥ 1. Consequently the stream cannot begin a concatenation of such blocks in any order.

The third conclusion uses the cyclic convention in the question's example. In the Lean predicate `DeBruijn k`, the order is **k + 1**. The proof establishes a strict excess of ones at every positive-order power-of-two prefix. It does not rule out de Bruijn words inside the stream or claim to exclude every imaginable way of transforming them.

The axiom audit of `Cover.certified` and `Cover.result` reports only `propext`, `Classical.choice` and `Quot.sound`. The generator itself is executable, with explicit choices of edges. The [proof note](PROOF.md) gives the algorithm and its cost. Runtime bounds and Python correctness are outside the Lean theorem.

## Two implementations

| Implementation | Use | Evidence |
|---|---|---|
| Lean, `Cover.generate m` | Reproducible proof and small examples | Kernel-checked functional correctness for all lengths |
| Python, `stream.prefix(m)` | Larger experiments | Same construction with stack-based traversal, independently tested through width 17 |

A serial source feeding an n-bit shift register gives all possible n-bit input values by the stated deadline when sampled after the first n bits. This is input-pattern coverage. Actual fault coverage, silicon area, power, and speed depend on the circuit and test setup. No hardware measurements are claimed.

## Source map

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
| [stream.py](stream.py) and [test_stream.py](test_stream.py) | Fast generator and independent tests |

