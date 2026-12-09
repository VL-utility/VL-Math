# Gorenstein reciprocity for the ADE invariant series

## Statement

For positive Klein degrees d1,d2, set h=d1+d2-2 and

    P(t) = (1+t^h)/((1-t^d1)(1-t^d2)).

The exact rational-function identity is

    P(t^-1) = t^2 P(t),

whenever t is nonzero and neither denominator factor vanishes. Equivalently,

    t^-1 P(t^-1) = t P(t).

Thus the rescaled Hilbert function t P(t) is invariant under inversion.
Substituting t=e^-u gives the evenness of the rescaled function wherever the
analytic expression is defined.

## Lean formalization

- `VLMath.Core.SphericalGorenstein.hilbertValue` defines the rational
  expression at rational arguments.
- `coxeterIndex_add_two` proves the degree shift h+2=d1+d2.
- `hilbertValue_gorenstein` proves the inversion identity with explicit
  nonzero and non-pole hypotheses.
- `rescaledHilbertValue_invariant` proves inversion invariance of tP(t).

The proof uses only field algebra and the degree identity. No analytic
continuation or geometric spectral statement is assumed.

## Interpretation and boundary

The theorem is the algebraic reciprocity underlying the even Laurent
rescaling. It does not, by itself, prove that the coefficients of P(t) are
the multiplicities of a specified spin operator. It also does not perform
the substitution t=e^-u inside Lean's real/complex analytic hierarchy.
The Taylor/Laurent expansion is a separate analytic formalization target.

## Reproduction

    lake build
    python -m unittest discover -s experiments -p 'test_*.py' -v
