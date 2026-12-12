"""Generate prefixes of the binary stream."""

import argparse


SEED = "11100011111010"
PERIOD = "001"


def stage(n: int, start: int) -> str:
    """Return the bits appended at order n, starting at vertex start."""
    if n < 4:
        raise ValueError("stage order must be at least 4")

    periodic = PERIOD * ((n + 7) // 3)
    removed = {int(periodic[phase:phase + n], 2) for phase in range(3)}
    phases = {int(periodic[phase:phase + n - 1], 2): phase for phase in range(3)}
    if start not in phases:
        raise ValueError("start must represent a periodic suffix of length n - 1")

    vertex_count = 1 << (n - 1)
    vertex_mask = vertex_count - 1
    even = n % 2 == 0

    # Each state's cursor consumes its outgoing edges in increasing bit order.
    # An even order adds a second copy of the all-ones loop.
    cursors = bytearray(vertex_count)
    stack = [start]
    reversed_bits = []
    while stack:
        vertex = stack[-1]
        cursor = cursors[vertex]
        degree = 2 + (even and vertex == vertex_mask)
        if cursor == degree:
            stack.pop()
            if stack:
                reversed_bits.append("1" if vertex & 1 else "0")
            continue
        cursors[vertex] += 1
        bit = min(cursor, 1)
        edge = (vertex << 1) | bit
        if edge not in removed:
            stack.append(edge & vertex_mask)

    expected_edges = (1 << n) - 3 + even
    if len(reversed_bits) != expected_edges:
        raise RuntimeError("Euler traversal did not consume the expected edges")

    circuit = "".join(reversed(reversed_bits))
    if int(circuit[-(n - 1):], 2) != start:
        raise RuntimeError("Euler traversal did not return to its start")

    bridge_start = phases[start] + n - 1
    bridge_length = 4 if even else 1
    bridge = periodic[bridge_start:bridge_start + bridge_length]
    return circuit + bridge


def prefix(m: int) -> str:
    """Return the first m bits of the stream."""
    if m < 0:
        raise ValueError("prefix length must be nonnegative")

    chunks = [SEED]
    length = len(SEED)
    n = 4
    while length < m:
        start = int(chunks[-1][-(n - 1):], 2)
        bits = stage(n, start)
        chunks.append(bits)
        length += len(bits)
        n += 1
    return "".join(chunks)[:m]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int, help="number of bits to print")
    args = parser.parse_args()
    if args.length < 0:
        parser.error("length must be nonnegative")
    print(prefix(args.length))


if __name__ == "__main__":
    main()
