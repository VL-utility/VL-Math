# ADE spherical invariant kernel

## Purpose and status

This development isolates the exact rational algebra attached to the Klein
invariant degrees of finite subgroups of SU(2). It provides a compact
three-rational kernel, a finite coefficient specification for the Molien
series, and exact rational evaluators for the supplied spin-dependent
expressions.

The Lean module proves rational identities and the listed specializations.
The Python module provides an executable arbitrary-spin reference
implementation. All numerical outputs are exact rational values.

The formalization does not yet prove that the proposed higher-spin branches
are the spectra of a specified geometric operator, nor does it derive the
analytic continuation used in zeta regularization. Those are separate
mathematical obligations. An exact arithmetic evaluator is not itself a
spectral theorem.

## 1. Degree data

| Quotient family | Degrees (d1,d2) | Group order d1*d2/2 | h=d1+d2-2 |
|---|---:|---:|---:|
| S3 | (2,1) | 1 | 1 |
| L(p,1) | (2,p) | p | p |
| binary dihedral D_n* | (4,2n) | 4n | 2n+2 |
| binary tetrahedral T* | (6,8) | 24 | 12 |
| binary octahedral O* | (8,12) | 48 | 18 |
| binary icosahedral I* | (12,20) | 120 | 30 |

The Hilbert series under study is

    P(t) = (1+t^h) / ((1-t^d1)(1-t^d2)).

For the cyclic family this is the specialization
(1+t^p)/((1-t^2)(1-t^p)). The two positive degrees are the only inputs to
the rational kernel.

## 2. Laurent kernel

Set

    f(u) = e^(-u) P(e^(-u))
         = cosh(h*u/2) / (2*sinh(d1*u/2)*sinh(d2*u/2)).

Its symmetry makes the Laurent expansion even:

    f(u) = a[-2]/u^2 + a[0] + a[2]*u^2 + O(u^4).

Writing D=d1*d2 and h=d1+d2-2, define

    b2 = (d1^2+d2^2)/24
    b4 = (d1^4+d2^4)/1920 + d1^2*d2^2/576
    c2 = h^2/8 - b2
    c4 = h^4/384 - b4 - b2*c2.

Then

    a[-2] = 2/(d1*d2) = 1/|Gamma|
    a[0]  = (h^2 - (d1^2+d2^2)/3)/(4*d1*d2)
    a[2]  = 2*c4/(d1*d2).

VLMath.Core.SphericalInvariant defines these values over the rationals and
proves that the leading coefficient is the reciprocal group-order
expression. VLMath.Examples.SphericalInvariant checks the exact Laurent
triples for S3, L(2,1), D_2*, T*, O*, and I*.

## 3. Exact Molien coefficients

The coefficient of t^n in 1/((1-t^d1)(1-t^d2)) is the number of
nonnegative integer pairs satisfying

    i*d1 + j*d2 = n.

Therefore the coefficient c_n in the full series is this count at n, plus
the same count at n-h when h <= n. The Lean definition partitionCount is a
finite-set specification of this statement.

The Python reference implementation uses the equivalent in-place
coin-change recurrence:
1. initialize c_0=1 and add one at h;
2. for each degree d in (d1,d2), update c_n <- c_n+c_(n-d) for n >= d.

It computes all coefficients through N in O(N) arithmetic updates and
O(N) storage. This is an evaluation-cost statement, not an O(1) runtime
claim. The O(1) claim applies to the size of the Laurent descriptor.

## 4. Spin expressions

A half-integer spin is represented by twoS=2s. The exact rational
expressions implemented in Lean and Python are the supplied finite formulas:

    E(s) = (-1)^(2s+1)/2 *
      [ -s^4*a[-2]/2 - 4*s^2*a[0] - 4*a[2]
        + sum_(n=0)^(2s-1) c_n*(n+1-2s)*(n+1-s) ]

with the scalar assignment E(0)=a[2], and

    eta_s(0) = -4*s^3*a[-2]/3 - 4*s*a[0]
               + sum_(n=0)^(2s-1) c_n*(2s-1-n)

    eta_s(-1) = -sum_(n=0)^(2s-1)
                  c_n*(n+1-2s)*(n+1-s).

The Lean names are casimirExpression, etaZeroExpression, and
etaMinusOneExpression. They are exact rational definitions. This work
checks selected reductions, but does not prove these formulas from a
geometric spectrum. The spectral multiplicity theorem and analytic
continuation remain separate targets.

## 5. Exact regression values

The Lean examples and Python tests include these Laurent triples:

| Case | a[-2] | a[0] | a[2] |
|---|---:|---:|---:|
| S3 | 1 | -1/12 | 1/240 |
| L(2,1) | 1/2 | 1/12 | -7/240 |
| D_2* | 1/8 | 19/48 | -187/960 |
| T* | 1/24 | 83/144 | -3761/8640 |
| O* | 1/48 | 191/288 | -11321/17280 |
| I* | 1/120 | 539/720 | -43553/43200 |

For I*, the supplied arithmetic expressions reduce to

    E(0)   = -43553/43200
    E(1/2) = 567443/345600
    E(1)   = -349/675
    eta_(1/2)(0) = -1079/720
    eta_1(0)     = -361/180.

These are regression targets for the formulas. Their interpretation as
operator invariants must be tied to explicit conventions for orientation,
spin structure, operator, and normalization.

## 6. Scope and next theorem

The current degree interface describes the listed single-sided ADE
quotients. It does not by itself cover general L(p,q), arbitrary
left-right actions on S3, alternate spin lifts, or twisted flat bundles.
Those require additional group-action or character data.

The next central theorem is a representation-theoretic reconstruction:
prove that the coefficients c_n give the invariant multiplicities needed
for the selected spin-s spectral branches, with the correct quotient action
and operator conventions. Only after that should the finite sums be
connected to zeta-regularized values by a separate analytic theorem.

A useful extension after that theorem is a character-weighted Molien
series for alternate lifts and flat-bundle twists. This preserves the
degree-only kernel as the untwisted base case.

## 7. Reproduction

From the repository root:

    lake build
    python -m unittest discover -s experiments -p 'test_*.py'

The Python suite compares the linear-time coefficient recurrence with an
independent finite lattice-point count across 15 ADE degree pairs and
checks exact rational spin-expression outputs for spins from 0 through 10
in half-integer increments.
