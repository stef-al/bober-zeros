import unittest
from unittest.mock import patch

import mpmath as mp
import numpy as np

import m1_adversarial
from m1_baseline import s_on_grid, sign_change_brackets
from m3_checks import B, Lam, blaschke_bound
from referee.check2_lambda import Lam as referee_lambda
from referee.check3_jensen import zeros_in_H


class NumericalChecks(unittest.TestCase):
    def test_series_on_integer_grid(self):
        np.testing.assert_allclose(s_on_grid([1, 1], [1, 2]), [0.7, 0.325])
        np.testing.assert_allclose(s_on_grid([1j, 1], [1]), [0.2 + 0.5j])
        # Form t² in floating point even when it exceeds the input integer type.
        np.testing.assert_allclose(s_on_grid([1], np.array([200], dtype=np.int16)), [1 / 40001])

    def test_exact_poles(self):
        a = np.array([1j, 0, 0.6 - 0.8j])
        k = np.arange(-4, 5)
        expected = [np.pi * a[abs(p) - 1] if 1 <= abs(p) <= len(a) else 0 for p in k]
        with np.errstate(all="raise"):
            np.testing.assert_allclose(Lam(a, 1j * k), expected, atol=0)
            np.testing.assert_allclose([referee_lambda(1j * p, a) for p in k], expected, atol=0)

    def test_near_poles_against_high_precision(self):
        a = np.array([1j, -0.5, 0.5 + 0.25j])
        points = [1e-15 + 3j, 1e-10 - 3.0000000001j, 0.25 + 1j, 0.251 + 1j, 2 + 0.4j]
        expected = []
        with mp.workdps(80):
            for point in points:
                z = mp.mpc(point)
                s = mp.fsum(mp.mpc(c) / (z*z + n*n) for n, c in enumerate(a, 1))
                expected.append(complex(-mp.expm1(-2 * mp.pi * z) * z * s))
        np.testing.assert_allclose(Lam(a, points), expected, rtol=2e-14, atol=1e-15)
        np.testing.assert_allclose([referee_lambda(z, a) for z in points], expected, rtol=2e-14)

    def test_published_bounds(self):
        self.assertAlmostEqual(B(2), 6 * (12 + 2 * np.log(7)))
        expected = (np.log(72) + np.log(3 * np.sqrt(2) * 11) / 6 - np.log(0.5)) / 10
        self.assertAlmostEqual(blaschke_bound(10, 0.5), expected)
        with self.assertRaises(ValueError):
            blaschke_bound(10, 0)

    def test_sampled_zero_brackets(self):
        t = np.array([1., 1.2, 1.5, 2.])
        left, right = sign_change_brackets(t, s_on_grid([0.5, -1], t))
        x = np.sqrt(2)  # (1/2)/(t²+1) - 1/(t²+4) vanishes here
        np.testing.assert_equal(left, [1.2])
        np.testing.assert_equal(right, [1.5])
        self.assertLess(1 / right[0], 1 / x)
        left, right = sign_change_brackets(t.tolist(), [-1., 0., 0., 1.])
        np.testing.assert_equal(left, [1.])
        np.testing.assert_equal(right, [2.])
        with self.assertRaises(ValueError):
            sign_change_brackets(t, np.array([1., np.nan, -1., 0.]))
        with self.assertRaises(ValueError):
            sign_change_brackets([2., 1.], [-1., 1.])

    def test_constant_numerator(self):
        self.assertEqual(zeros_in_H([1, -1]), ([], []))
        with self.assertRaises(ValueError):
            zeros_in_H([0, 0])

    def test_anneal_includes_starting_candidate(self):
        with patch.object(m1_adversarial, "N_BG", 32):
            coarse, fine, _, _ = m1_adversarial.anneal(1, steps=0, restarts=1, seed=3)
        self.assertEqual(coarse, fine)
