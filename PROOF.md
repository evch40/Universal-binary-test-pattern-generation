# Sharing a periodic bridge between successive binary widths

## Question and conventions

The [original question](https://mathoverflow.net/questions/455218) asks for a single efficiently generated binary stream with every n-bit word present by length 2ⁿ⁺¹ for each n ≥ 1, without concatenating de Bruijn sequences. We use the prefix-output option in the question. As in its example, a cyclic de Bruijn block of order d consists of 2ᵈ symbols.

The key is to reserve three specific words from every width. A single short periodic run will supply the reserved words at **two** successive widths. The saved space lets us deliberately duplicate a loop, which helps rule out any first de Bruijn block.

## Construction

Start with the 14 symbols `11100011111010`. Direct inspection gives both symbols by length 4, all four pairs by length 8 and all eight triples by length 14. The final three symbols are `010`, a window of the periodic stream `001001001…`.

For each n starting at 4, the last n−1 symbols form a window of this periodic stream. Use them as the starting vertex. The directed graph has one vertex per (n−1)-bit word. Each n-bit word goes from its first n−1 symbols to its last n−1 symbols. Label an edge by its final symbol.

1. Delete the three n-bit words read from the three phases of the repeating pattern `001`.
2. If n is even, insert a second copy of the loop labelled by the all-ones word.
3. Take a closed Euler tour of the remaining multigraph from the starting vertex. Append its edge labels. This restores the original suffix.
4. Continue that suffix along the periodic stream for **four** more bits at even n and **one** more bit at odd n.

Both programs specify deterministic edge choices. The argument below permits any Euler tour with the indicated start.

## Why the tour exists

The three removed edges form a directed cycle because shifting a periodic window advances its phase. The three vertices are distinct since n−1 ≥ 3. The original indegrees and outdegrees were both two. Deleting the cycle and duplicating a loop preserve equality of the two degrees at each vertex.

All deleted edges end in one of `0010`, `0100`, `1001`. From any vertex, append a one if available. If that fails, the vertex ends in `100`. Append a zero, then a one. These two edges end in `1000` and `0001`, so both survive. Once the last symbol is one, every further one is allowed because no deletion ends in `11`. Every vertex therefore reaches the all-ones vertex.

This proves weak connectivity. In a balanced finite directed graph it suffices for a closed Euler tour. The Lean proof constructs one directly. Extend a walk until it stops, when balance forces it to be closed. If edges remain, some visited vertex has an unused exit. Otherwise the visited vertices are separated from the remaining edges in both directions by balance, contradicting connectivity. Rotate to that exit and continue. Each extension consumes one edge. Rotate the completed tour back to the prescribed start.

## Coverage and length

A label appended at a vertex completes precisely the word of the corresponding edge. This accounts for every word outside the reserved cycle, including the first windows across the stage boundary.

At even n the restored n−1 bits and four new bits make a periodic run of length n+3. It has four n-bit windows and three (n+1)-bit windows. Consecutive starts cycle through the three phases, so both widths receive all three omitted patterns. At odd n these patterns have already appeared in the preceding bridge. The single new bit at the end of the odd stage leaves a periodic suffix of length n for the following stage.

| Width n | Tour length | Bridge length | Total bits appended | Cumulative length |
|---|---:|---:|---:|---:|
| Even | 2ⁿ − 2 | 4 | 2ⁿ + 2 | 2ⁿ⁺¹ |
| Odd, n ≥ 5 | 2ⁿ − 3 | 1 | 2ⁿ − 2 | 2ⁿ⁺¹ − 2 |

The cumulative column follows by induction from 14 = 2⁴ − 2. Every stage only appends bits. Thus the finite prefixes define one stream and all deadlines hold.

For example, at n = 4 the deleted edges are `0010`, `0100` and `1001`. The restored suffix `010` grows to `0100100`. Its five-bit windows are `01001`, `10010` and `00100`, exactly the three missing words for the next width.

## Why no concatenation can start

Write Wₙ for the number of ones at the end of stage n, with the seed as stage 3. A complete edge list has 2ⁿ⁻¹ labels equal to one. The deleted triple removes exactly one of them. At even n the extra loop restores it, and the four-bit bridge contributes at least one more. At odd n the one-bit bridge contributes at least zero.

Starting with W₃ = 9, induction gives Wₙ ≥ 2ⁿ + 2 for even n ≥ 4 and Wₙ ≥ 2ⁿ + 1 for odd n ≥ 3. Padding the latter prefix to its deadline cannot reduce its number of ones. The initial lengths 2, 4 and 8 have respectively 2, 3 and 5 ones. Every prefix of length 2ᵈ therefore contains strictly more than 2ᵈ⁻¹ ones for d ≥ 1.

A cyclic de Bruijn block of order d has exactly 2ᵈ⁻¹ ones, by counting the final symbols of its distinct cyclic windows. No possible first block fits. This also explains why using the shift graph here is compatible with the prohibition on concatenating complete de Bruijn sequences.

## Computation model and limits

For a request of m bits, stop at the first sufficient stage and truncate. The Lean implementation uses the equivalent sufficient index max(0, floor(log₂(m+1)) − 3) counted from the seed. For m ≥ 15 the last width is floor(log₂(m+1)), so the final graph has O(m) edges. The theorem `generated` proves that truncation agrees with the infinite stream, including at transition lengths.

The Python implementation uses an iterative Hierholzer traversal. Each vertex has a cursor for at most three outgoing slots. Every edge is pushed and popped once. Summing the geometric series of stage sizes gives O(m) time and O(m) auxiliary words on a word RAM with Θ(log m)-bit words. This is output-linear for prefix generation. It gives no polylogarithmic random-access bound.

The executable Lean reference uses simple lists. With E edges of width n, at most E extensions occur. A restart can scan E edges and test membership in a list of at most E vertices, each comparison taking O(n) bit operations. Copying, rotation and deletion fit this bound. Thus even the simple reference uses a polynomial number of elementary operations, conservatively O(m³ log(m+2)) for a prefix. These costs are analytical estimates. The Lean code proves the output properties, not time or space complexity.

The construction answers an input-coverage question. Applying the sequence to hardware would additionally require a pattern source, sampling protocol and a response checker. The number of patterns still grows exponentially in register width.

