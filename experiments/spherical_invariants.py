"""Exact rational kernel for ADE spherical 3-space-form experiments.

This module separates algebraic facts (Laurent coefficients and Molien
coefficients) from analytic or representation-theoretic claims about
particular field operators.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Union

SpinLike = Union[int, Fraction, tuple[int, int]]


def _spin_twice(spin: SpinLike) -> int:
    value = Fraction(*spin) if isinstance(spin, tuple) else Fraction(spin)
    twice = 2 * value
    if value < 0 or twice.denominator != 1:
        raise ValueError(f"spin must be a non-negative half-integer, got {spin!r}")
    return int(twice)


@dataclass(frozen=True)
class KleinDegrees:
    """Positive Klein invariant degrees for one ADE quotient family."""

    d1: int
    d2: int

    def __post_init__(self) -> None:
        if self.d1 <= 0 or self.d2 <= 0:
            raise ValueError("Klein degrees must be positive integers")
        if (self.d1 * self.d2) % 2:
            raise ValueError("d1*d2 must be even for an integral group order")

    @property
    def h(self) -> int:
        return self.d1 + self.d2 - 2

    @property
    def group_order(self) -> int:
        return self.d1 * self.d2 // 2

    @classmethod
    def from_ade(cls, family: str, index: int) -> "KleinDegrees":
        family = family.upper()
        if family == "A":
            if index < 1:
                raise ValueError("cyclic order p must be >= 1")
            return cls(2, index)
        if family == "D":
            if index < 2:
                raise ValueError("binary-dihedral index n must be >= 2")
            return cls(4, 2 * index)
        if family == "E":
            exceptional = {6: (6, 8), 7: (8, 12), 8: (12, 20)}
            if index not in exceptional:
                raise ValueError("exceptional index must be 6, 7, or 8")
            return cls(*exceptional[index])
        raise ValueError("family must be 'A', 'D', or 'E'")

    @classmethod
    def sphere(cls) -> "KleinDegrees":
        return cls.from_ade("A", 1)

    @classmethod
    def poincare(cls) -> "KleinDegrees":
        return cls.from_ade("E", 8)

    @property
    def a_minus_two(self) -> Fraction:
        return Fraction(2, self.d1 * self.d2)

    @property
    def a_zero(self) -> Fraction:
        d1, d2, h = map(Fraction, (self.d1, self.d2, self.h))
        return (h**2 - (d1**2 + d2**2) / 3) / (4 * d1 * d2)

    @property
    def a_two(self) -> Fraction:
        d1, d2, h = map(Fraction, (self.d1, self.d2, self.h))
        b2 = (d1**2 + d2**2) / 24
        b4 = (d1**4 + d2**4) / 1920 + (d1**2 * d2**2) / 576
        c2 = h**2 / 8 - b2
        c4 = h**4 / 384 - b4 - b2 * c2
        return 2 * c4 / (d1 * d2)

    @property
    def kernel(self) -> tuple[Fraction, Fraction, Fraction]:
        return self.a_minus_two, self.a_zero, self.a_two

    def molien_coefficients(self, n_max: int) -> tuple[int, ...]:
        """Return coefficients of (1+t^h)/((1-t^d1)(1-t^d2)) through n_max.

        The O(n_max) in-place recurrence is the executable reference method.
        """
        if n_max < 0:
            raise ValueError("n_max must be non-negative")
        coeffs = [0] * (n_max + 1)
        coeffs[0] = 1
        if self.h <= n_max:
            coeffs[self.h] += 1
        for degree in (self.d1, self.d2):
            for n in range(degree, n_max + 1):
                coeffs[n] += coeffs[n - degree]
        return tuple(coeffs)

    def casimir_energy(self, spin: SpinLike) -> Fraction:
        """Evaluate the supplied finite-part expression exactly.

        Its application to a physical operator requires separate spectral
        multiplicity and zeta-continuation theorems.
        """
        two_s = _spin_twice(spin)
        if two_s == 0:
            return self.a_two
        s = Fraction(two_s, 2)
        a_m2, a_0, a_2 = self.kernel
        bulk = -Fraction(1, 2) * s**4 * a_m2 - 4 * s**2 * a_0 - 4 * a_2
        coeffs = self.molien_coefficients(two_s - 1)
        finite = sum(
            coeffs[n] * (n + 1 - two_s) * (n + 1 - s)
            for n in range(two_s)
        )
        sign = 1 if two_s % 2 else -1
        return Fraction(sign, 2) * (bulk + finite)

    def eta_invariant(self, spin: SpinLike) -> Fraction:
        """Evaluate the supplied eta-at-zero expression exactly."""
        two_s = _spin_twice(spin)
        if two_s == 0:
            return Fraction(0)
        s = Fraction(two_s, 2)
        a_m2, a_0, _ = self.kernel
        bulk = -Fraction(4, 3) * s**3 * a_m2 - 4 * s * a_0
        coeffs = self.molien_coefficients(two_s - 1)
        return bulk + sum(coeffs[n] * (two_s - 1 - n) for n in range(two_s))

    def chiral_casimir_difference(self, spin: SpinLike) -> Fraction:
        """Evaluate the supplied eta-at-minus-one finite correction."""
        two_s = _spin_twice(spin)
        if two_s == 0:
            return Fraction(0)
        s = Fraction(two_s, 2)
        coeffs = self.molien_coefficients(two_s - 1)
        return -sum(
            coeffs[n] * (n + 1 - two_s) * (n + 1 - s)
            for n in range(two_s)
        )


def partition_count(d1: int, d2: int, n: int) -> int:
    """Independent specification: count i,j >= 0 with i*d1+j*d2=n."""
    return sum(
        1
        for i in range(n // d1 + 1)
        for j in range(n // d2 + 1)
        if i * d1 + j * d2 == n
    )


def molien_coefficient_spec(degrees: KleinDegrees, n: int) -> int:
    """Coefficient specification by finite lattice-point counting."""
    base = partition_count(degrees.d1, degrees.d2, n)
    shifted = (
        partition_count(degrees.d1, degrees.d2, n - degrees.h)
        if degrees.h <= n
        else 0
    )
    return base + shifted
