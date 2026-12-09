from fractions import Fraction
import unittest

from spherical_invariants import KleinDegrees, molien_coefficient_spec


class KleinKernelTests(unittest.TestCase):
    def test_ade_degree_pairs(self):
        expected = {
            ("A", 1): (2, 1),
            ("A", 5): (2, 5),
            ("D", 2): (4, 4),
            ("D", 3): (4, 6),
            ("E", 6): (6, 8),
            ("E", 7): (8, 12),
            ("E", 8): (12, 20),
        }
        for key, degrees in expected.items():
            with self.subTest(key=key):
                item = KleinDegrees.from_ade(*key)
                self.assertEqual((item.d1, item.d2), degrees)
                self.assertEqual(item.group_order, item.d1 * item.d2 // 2)

    def test_laurent_kernel_regression_values(self):
        cases = {
            ("A", 1): (Fraction(1), Fraction(-1, 12), Fraction(1, 240)),
            ("A", 2): (Fraction(1, 2), Fraction(1, 12), Fraction(-7, 240)),
            ("D", 2): (Fraction(1, 8), Fraction(19, 48), Fraction(-187, 960)),
            ("D", 3): (Fraction(1, 12), Fraction(35, 72), Fraction(-1361, 4320)),
            ("E", 6): (Fraction(1, 24), Fraction(83, 144), Fraction(-3761, 8640)),
            ("E", 7): (Fraction(1, 48), Fraction(191, 288), Fraction(-11321, 17280)),
            ("E", 8): (Fraction(1, 120), Fraction(539, 720), Fraction(-43553, 43200)),
        }
        for key, expected in cases.items():
            with self.subTest(key=key):
                self.assertEqual(KleinDegrees.from_ade(*key).kernel, expected)

    def test_molien_recurrence_matches_independent_count(self):
        items = [
            KleinDegrees.from_ade("A", p) for p in range(1, 9)
        ] + [
            KleinDegrees.from_ade("D", n) for n in range(2, 6)
        ] + [
            KleinDegrees.from_ade("E", k) for k in (6, 7, 8)
        ]
        for item in items:
            coefficients = item.molien_coefficients(40)
            for n, actual in enumerate(coefficients):
                with self.subTest(degrees=(item.d1, item.d2), n=n):
                    self.assertEqual(actual, molien_coefficient_spec(item, n))

    def test_poincare_values(self):
        item = KleinDegrees.poincare()
        self.assertEqual(item.casimir_energy(0), Fraction(-43553, 43200))
        self.assertEqual(item.casimir_energy((1, 2)), Fraction(567443, 345600))
        self.assertEqual(item.casimir_energy(1), Fraction(-349, 675))
        self.assertEqual(item.eta_invariant((1, 2)), Fraction(-1079, 720))
        self.assertEqual(item.eta_invariant(1), Fraction(-361, 180))

    def test_exact_spin_outputs_over_ade_samples(self):
        items = [
            KleinDegrees.from_ade("A", p) for p in range(1, 9)
        ] + [
            KleinDegrees.from_ade("D", n) for n in range(2, 6)
        ] + [
            KleinDegrees.from_ade("E", k) for k in (6, 7, 8)
        ]
        for item in items:
            for twice_spin in range(0, 21):
                spin = Fraction(twice_spin, 2)
                with self.subTest(degrees=(item.d1, item.d2), spin=str(spin)):
                    self.assertIsInstance(item.casimir_energy(spin), Fraction)
                    self.assertIsInstance(item.eta_invariant(spin), Fraction)
                    self.assertIsInstance(item.chiral_casimir_difference(spin), Fraction)

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            KleinDegrees(0, 2)
        with self.assertRaises(ValueError):
            KleinDegrees(1, 1)
        with self.assertRaises(ValueError):
            KleinDegrees.from_ade("E", 5)
        with self.assertRaises(ValueError):
            KleinDegrees.sphere().casimir_energy(Fraction(1, 3))
        with self.assertRaises(ValueError):
            KleinDegrees.sphere().casimir_energy(-1)


if __name__ == "__main__":
    unittest.main()
