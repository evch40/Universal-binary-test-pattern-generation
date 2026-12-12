"""Verify the stream's finite deadlines and individual Euler stages."""

from collections import Counter
import unittest

from stream import prefix, stage


def window_values(bits: str, width: int):
    """Yield the integer value of each complete sliding window."""
    mask = (1 << width) - 1
    value = 0
    for index, bit in enumerate(bits, start=1):
        value = ((value << 1) | (bit == "1")) & mask
        if index >= width:
            yield value


class StreamTests(unittest.TestCase):
    def test_every_word_appears_by_its_deadline(self):
        for order in range(1, 18):
            with self.subTest(order=order):
                deadline = 1 << (order + 1)
                bits = prefix(deadline)
                self.assertEqual(len(bits), deadline)
                self.assertEqual(set(window_values(bits, order)), set(range(1 << order)))

    def test_ones_outnumber_zeros_at_powers_of_two(self):
        for exponent in range(1, 19):
            with self.subTest(exponent=exponent):
                length = 1 << exponent
                self.assertGreater(prefix(length).count("1"), length // 2)

    def test_prefixes_agree_when_requested_separately(self):
        longest = prefix(4097)
        for length in (0, 1, 2, 3, 7, 13, 14, 15, 31, 32, 33, 61, 62, 63,
                       127, 128, 129, 511, 512, 513, 4095, 4096):
            with self.subTest(length=length):
                self.assertEqual(prefix(length), longest[:length])

    def test_stage_edges_and_periodic_bridge(self):
        period = "001"

        def periodic_bits(offset, length):
            return "".join(period[(offset + index) % len(period)]
                           for index in range(length))

        for order in range(4, 11):
            width = order - 1
            expected_edges = Counter(range(1 << order))
            for phase in range(len(period)):
                del expected_edges[int(periodic_bits(phase, order), 2)]
            if order % 2 == 0:
                expected_edges[(1 << order) - 1] += 1
            circuit_length = sum(expected_edges.values())
            bridge_length = 4 if order % 2 == 0 else 1

            for phase in range(len(period)):
                with self.subTest(order=order, phase=phase):
                    start = periodic_bits(phase, width)
                    bits = stage(order, int(start, 2))
                    circuit, bridge = bits[:circuit_length], bits[circuit_length:]
                    self.assertEqual(Counter(window_values(start + circuit, order)),
                                     expected_edges)
                    self.assertEqual(circuit[-width:], start)
                    self.assertEqual(bridge, periodic_bits(phase + width, bridge_length))
                    self.assertEqual((circuit + bridge)[-order:],
                                     periodic_bits(phase + bridge_length - 1, order))


if __name__ == "__main__":
    unittest.main()
