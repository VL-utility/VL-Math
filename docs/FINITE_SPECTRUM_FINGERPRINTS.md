# Finite-spectrum fingerprints

## Purpose

A finite list of critical-line zero ordinates is a finite collection of real
frequencies. The same mathematics applies to any finite collection of real
values, so this module keeps the input general and does not bake a particular
zeta-zero table into the definitions.

For a finite history

\[
H = (\gamma_1,\ldots,\gamma_m),
\]

order is not significant, but multiplicity is. We therefore model the
history as a multiset of real numbers.

## 1. The compressed channel

The multiplicative phase is

\[
P_H(t)=\prod_{j=1}^{m}e^{i\gamma_jt}
      =e^{it\sum_j\gamma_j}.
\]

It sees only the total

\[
A_H=\sum_j\gamma_j.
\]

Different histories can have the same total. The smallest useful example is

\[
H_1=\{0,2\},\qquad H_2=\{1,1\}.
\]

Both have total frequency 2, so their product phases agree for every real
\(t\), even though their contents and multiplicities differ.

This is not a numerical defect. It is information discarded by the map
\(H\mapsto A_H\).

## 2. The exact fingerprint

The formal Lean module defines the multiplicity profile

\[
\mathcal F_H(u)=\operatorname{count}_H(u),
\qquad u\in\mathbb R.
\]

The profile is zero outside the finite support of \(H\). It is a
lossless, order-independent encoding:

\[
\mathcal F_H=\mathcal F_K
\quad\Longleftrightarrow\quad
H=K
\]

as multisets, including multiplicity.

VLMath.Core.FiniteSpectrum proves this injectivity theorem and packages the
profile as a faithful VL-Math Representation. It also proves that total
frequency is additive under multiset union.

The profile is intentionally the first verified fingerprint. It makes the
information-preservation contract explicit before introducing more compact
encodings.

## 3. The additive signal

A second view of a history is

\[
S_H(t)=\sum_{j=1}^{m}e^{i\gamma_jt}.
\]

Unlike the product phase, this does not collapse immediately to the sum of
the frequencies. For the collision above, at \(t=\pi/2\),

\[
S_{H_1}(\pi/2)=1+e^{i\pi}=0,
\qquad
S_{H_2}(\pi/2)=2e^{i\pi/2}=2i.
\]

### Why the full signal determines a finite history

This is a mathematical uniqueness result, distinct from the finite numerical
tests below.

Suppose \(S_H(t)=S_K(t)\) for every real \(t\). Combine equal frequencies
and subtract the two histories. If the distinct frequencies in the
difference are \(\lambda_1,\ldots,\lambda_n\), then

\[
\sum_{r=1}^{n}c_re^{i\lambda_rt}=0
\qquad\text{for every }t\in\mathbb R,
\]

where each \(c_r\) is the integer difference of multiplicities. Taking
the first \(n\) derivatives at zero gives

\[
\sum_{r=1}^{n}c_r(i\lambda_r)^k=0,
\qquad k=0,\ldots,n-1.
\]

The coefficient matrix is a Vandermonde matrix. Its determinant is a
nonzero product of differences between distinct frequencies, so every
\(c_r\) is zero. Thus the multiplicities agree.

This proof outline identifies the next formalization target: a Lean theorem
that the all-real-time additive signal is injective on finite multisets.
The current Lean module proves injectivity of the exact multiplicity profile;
it does not yet formalize the analytic uniqueness theorem.

## 4. A compact algebraic fingerprint

For a finite history define

\[
Q_H(X)=\prod_{j=1}^{m}(X-\gamma_j).
\]

Its coefficients are the elementary symmetric functions of the frequencies.
Over the real numbers, equality of these monic polynomials determines the
same roots with the same multiplicities. This gives a compact, finite
coefficient representation of the collection.

The Lean module VLMath.Core.FiniteSpectrum defines this polynomial as
spectrumPolynomial. The theorem spectrumPolynomial_roots proves that its
root multiset is exactly the source multiset, including repeated roots;
spectrumPolynomial_injective then proves that the polynomial encoding is
faithful. This uses Mathlib's existing theorem
Polynomial.roots_multiset_prod_X_sub_C.

The Python experiment computes the coefficient tuple directly using exact
rational arithmetic. The Lean polynomial result is stronger than a test:
it is a kernel-checked injectivity theorem for finite real spectra.


### A finite derivative signature

The additive signal contains more information in its derivatives at zero:

\[
S_H^{(k)}(0)=i^k p_k,
\qquad
p_k=\sum_{j=1}^{m}\gamma_j^k.
\]

The value \(p_0=m\) is the number of frequencies. Once \(m\) is known, the
first \(m\) positive power sums \(p_1,\ldots,p_m\) determine every
coefficient of the characteristic polynomial by Newton's identities:

\[
k e_k=\sum_{j=1}^{k}(-1)^{j-1}e_{k-j}p_j,
\qquad e_0=1.
\]

Here \(e_k\) is the \(k\)-th elementary symmetric sum. The polynomial is

\[
Q_H(X)=X^m-e_1X^{m-1}+e_2X^{m-2}-\cdots+(-1)^m e_m.
\]

Thus the finite derivative signature, together with its length, reconstructs
the exact characteristic polynomial. Over the real numbers, its roots with
multiplicity recover the finite spectrum.

The Python engine implements this recurrence with exact Fraction
arithmetic in power_sum_fingerprint and
characteristic_coefficients_from_power_sums. Tests compare the reconstructed
coefficients with direct multiplication for spectra containing zero,
repeated values, negative values and rational values.

This is different from taking finitely many ordinary values S_H(t_r).
A finite set of signal samples can alias distinct spectra. The derivative
signature is a finite set of exact derivatives at one point, and its
uniqueness relies on knowing the history length and the exact values of the
derivatives.

## 5. Finite samples can alias

The all-time uniqueness statement must not be confused with uniqueness from
a finite set of samples.

For example, let

\[
H=\{0,1\},\qquad K=\{2,3\}.
\]

At \(t=2\pi\), every integer-frequency term equals 1, so

\[
S_H(2\pi)=S_K(2\pi)=2,
\]

despite the histories being different. A finite sampling design therefore
needs additional hypotheses, such as a known frequency range and a sampling
scheme that rules out aliases.

## 6. Reproducible experiment

The dependency-free experiment is in experiments/:

    python -m unittest discover -s experiments -p 'test_*.py'

It checks:

- order independence and multiplicity preservation;
- equal-sum collisions in the product phase;
- separation by an additive signal at a selected time;
- exact characteristic-polynomial coefficients over rational inputs;
- a finite-sample aliasing example.

The signal calculations use floating-point complex exponentials. They are
numerical regression tests, not exact proofs. The histogram and polynomial
coefficient fixtures use fractions.Fraction.

## 7. Connection to the critical line

Once a nontrivial zero is represented as

\[
\rho=\frac12+i\gamma,
\]

its ordinate \(\gamma\) is an element of a finite spectrum. A finite
selection of zeros therefore supplies the history \(H\) directly. The
critical-line magnitude invariant and the frequency fingerprint answer
different questions:

- the magnitude invariant records the common real part;
- the aggregate phase records the sum of ordinates;
- the additive signal records a time-dependent spectral observation;
- the multiplicity profile records the exact finite collection.

A finite input only fingerprints the zeros actually supplied. It does not
assert that a truncated list contains every zero, nor does it replace the
separate proof that an input value is a zeta-zero ordinate.
