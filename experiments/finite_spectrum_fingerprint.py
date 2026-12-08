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


def power_sum_fingerprint(values: HistoryInput) -> tuple[Fraction, ...]:
    """Return p_1,...,p_m; history length supplies the known m."""
    history = exact_history(values)
    return tuple(
        sum((frequency**power for frequency in history), Fraction(0))
        for power in range(1, len(history) + 1)
    )


def characteristic_coefficients_from_power_sums(
    power_sums: Iterable[FrequencyInput],
) -> tuple[Fraction, ...]:
    """Recover coefficients of product (X - frequency) using Newton identities.

    The input contains p_1,...,p_m. Its length m is the degree of the
    characteristic polynomial. Output coefficients are in ascending degree.
    """
    powers = tuple(
        value if isinstance(value, Fraction) else Fraction(value)
        for value in power_sums
    )

    # elementary[k] is e_k, with e_0 = 1
    elementary = [Fraction(1)]
    for k in range(1, len(powers) + 1):
        numerator = sum(
            (
                Fraction(1 if j % 2 == 1 else -1)
                * elementary[k - j]
                * powers[j - 1]
                for j in range(1, k + 1)
            ),
            Fraction(0),
        )
        elementary.append(numerator / k)

    degree = len(powers)
    return tuple(
        Fraction((-1) ** (degree - power)) * elementary[degree - power]
        for power in range(degree + 1)
    )

def paired_spectrum(positive_values: HistoryInput) -> tuple[Fraction, ...]:
    """Build a conjugate-symmetric frequency history from positive ordinates.

    Each input occurrence gamma contributes both +gamma and -gamma.
    Exact Fraction values are retained and the output is sorted canonically.
    """
    positive = exact_history(positive_values)
    if any(value <= 0 for value in positive):
        raise ValueError("paired_spectrum expects strictly positive ordinates")
    return tuple(sorted(positive + tuple(-value for value in positive)))


def paired_product_phase(positive_values: HistoryInput, t: float) -> complex:
    """Return the product-phase signal of the conjugate-paired spectrum."""
    return product_phase(paired_spectrum(positive_values), t)


def paired_additive_signal(positive_values: HistoryInput, t: float) -> complex:
    """Return the additive exponential signal of the conjugate-paired spectrum."""
    return additive_signal(paired_spectrum(positive_values), t)


def paired_characteristic_coefficients(
    positive_values: HistoryInput,
) -> tuple[Fraction, ...]:
    """Return the exact characteristic polynomial of the paired spectrum."""
    return characteristic_coefficients(paired_spectrum(positive_values))

