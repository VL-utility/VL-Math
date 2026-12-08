"""Regression tests for finite-spectrum fingerprints and signal collisions."""

import math
import unittest
from fractions import Fraction

from finite_spectrum_fingerprint import (
    additive_signal,
    characteristic_coefficients,
    multiplicity_fingerprint,
    power_sum_fingerprint,
    characteristic_coefficients_from_power_sums,
    paired_spectrum,
    paired_product_phase,
    paired_additive_signal,
    paired_characteristic_coefficients,
    product_phase,
    total_frequency,
)


class FiniteSpectrumFingerprintTests(unittest.TestCase):
    def test_histogram_is_order_independent(self) -> None:
        left = [1, 2, 1, 3]
        right = [3, 1, 2, 1]
        self.assertEqual(
            multiplicity_fingerprint(left),
            multiplicity_fingerprint(right),
        )

    def test_histogram_preserves_multiplicity(self) -> None:
        self.assertNotEqual(
            multiplicity_fingerprint([1, 1, 2]),
            multiplicity_fingerprint([1, 2, 2]),
        )

    def test_same_sum_collides_in_product_phase(self) -> None:
        left = [0, 2]
        right = [1, 1]
        self.assertEqual(total_frequency(left), total_frequency(right))
        for t in (0.1, 0.7, 1.3, 2.9):
            self.assertLess(abs(product_phase(left, t) - product_phase(right, t)), 1e-12)

    def test_additive_signal_separates_same_sum_example(self) -> None:
        left = [0, 2]
        right = [1, 1]
        t = math.pi / 2
        self.assertLess(abs(additive_signal(left, t)), 1e-12)
        self.assertAlmostEqual(abs(additive_signal(right, t)), 2.0, places=12)
        self.assertGreater(abs(additive_signal(left, t) - additive_signal(right, t)), 1.9)

    def test_characteristic_polynomial_is_permutation_invariant(self) -> None:
        self.assertEqual(
            characteristic_coefficients([1, 2, 1]),
            characteristic_coefficients([2, 1, 1]),
        )

    def test_characteristic_polynomial_separates_same_sum_example(self) -> None:
        left = characteristic_coefficients([0, 2])
        right = characteristic_coefficients([1, 1])
        self.assertEqual(left, (Fraction(0), Fraction(-2), Fraction(1)))
        self.assertEqual(right, (Fraction(1), Fraction(-2), Fraction(1)))
        self.assertNotEqual(left, right)

    def test_single_sample_can_alias_distinct_histories(self) -> None:
        left = [0, 1]
        right = [2, 3]
        # At t = 2*pi every integer-frequency term equals 1.
        self.assertLess(
            abs(additive_signal(left, 2 * math.pi) -
                additive_signal(right, 2 * math.pi)),
            1e-12,
        )
        self.assertNotEqual(
            multiplicity_fingerprint(left),
            multiplicity_fingerprint(right),
        )


    def test_power_sum_signature_separates_equal_total_histories(self) -> None:
        left = [0, 2]
        right = [1, 1]
        self.assertEqual(power_sum_fingerprint(left)[0],
                         power_sum_fingerprint(right)[0])
        self.assertNotEqual(power_sum_fingerprint(left),
                            power_sum_fingerprint(right))

    def test_newton_reconstruction_recovers_exact_polynomial(self) -> None:
        histories = (
            [0, 2],
            [1, 1],
            [1, 2, 1],
            [Fraction(1, 3), Fraction(-2, 5), Fraction(1, 3)],
            [],
        )
        for history in histories:
            with self.subTest(history=history):
                reconstructed = characteristic_coefficients_from_power_sums(
                    power_sum_fingerprint(history)
                )
                self.assertEqual(
                    reconstructed,
                    characteristic_coefficients(history),
                )


    def test_paired_spectrum_has_zero_total_and_constant_product_phase(self) -> None:
        positive = [Fraction(1, 3), Fraction(2, 3), Fraction(2, 3)]
        paired = paired_spectrum(positive)
        self.assertEqual(
            paired,
            (Fraction(-2, 3), Fraction(-2, 3), Fraction(-1, 3),
             Fraction(1, 3), Fraction(2, 3), Fraction(2, 3)),
        )
        self.assertEqual(total_frequency(paired), Fraction(0))
        for t in (0.0, 0.2, 1.0, 3.5):
            self.assertAlmostEqual(abs(paired_product_phase(positive, t) - 1), 0.0, places=12)

    def test_paired_signal_and_polynomial_retain_positive_ordinates(self) -> None:
        first = [1]
        second = [2]
        t = math.pi / 2
        self.assertLess(abs(paired_additive_signal(first, t)), 1e-12)
        self.assertAlmostEqual(paired_additive_signal(second, t).real, -2.0, places=12)
        self.assertNotEqual(
            paired_characteristic_coefficients(first),
            paired_characteristic_coefficients(second),
        )

    def test_paired_spectrum_rejects_nonpositive_inputs(self) -> None:
        for invalid in (0, -1, Fraction(-1, 7)):
            with self.subTest(invalid=invalid):
                with self.assertRaises(ValueError):
                    paired_spectrum([invalid])


if __name__ == "__main__":
    unittest.main()
