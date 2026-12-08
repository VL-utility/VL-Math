"""Small exact-arithmetic and numerical tools for finite frequency histories.

The exact fingerprint and characteristic polynomial use Fraction values.
The exponential signals are floating-point experiments and are not proofs
of uniqueness from a finite sample.
"""

from __future__ import annotations

from cmath import exp
from collections import Counter
from fractions import Fraction
from typing import Iterable, TypeAlias

FrequencyInput: TypeAlias = Fraction | int | str
HistoryInput: TypeAlias = Iterable[FrequencyInput]


def exact_history(values: HistoryInput) -> tuple[Fraction, ...]:
    """Convert values to exact rational frequencies."""
    return tuple(
        value if isinstance(value, Fraction) else Fraction(value)
        for value in values
    )


def multiplicity_fingerprint(values: HistoryInput) -> tuple[tuple[Fraction, int], ...]:
    """Return the exact, order-independent frequency/multiplicity profile."""
    return tuple(sorted(Counter(exact_history(values)).items()))


def total_frequency(values: HistoryInput) -> Fraction:
    """Return the aggregate frequency used by the product-phase channel."""
    return sum(exact_history(values), Fraction(0))


def characteristic_coefficients(
    values: HistoryInput,
) -> tuple[Fraction, ...]:
    """Coefficients, in ascending degree, of product (X - frequency)."""
    coefficients = [Fraction(1)]
    for frequency in exact_history(values):
        updated = [Fraction(0)] * (len(coefficients) + 1)
        for degree, coefficient in enumerate(coefficients):
            updated[degree] -= frequency * coefficient
            updated[degree + 1] += coefficient
        coefficients = updated
    return tuple(coefficients)


def product_phase(values: HistoryInput, t: float) -> complex:
    """Compute exp(i * t * sum(frequencies)), the compressed channel."""
    return exp(1j * float(total_frequency(values)) * t)


def additive_signal(values: HistoryInput, t: float) -> complex:
    """Compute sum(exp(i * frequency * t)), the additive signal."""
    return sum(
        (exp(1j * float(frequency) * t) for frequency in exact_history(values)),
        0j,
    )
