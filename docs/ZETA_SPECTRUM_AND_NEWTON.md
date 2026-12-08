# Zeta ordinates, conjugate symmetry, and Newton reconstruction

## Scope

This extension connects the finite-spectrum engine to critical-line zero data,
formalizes the conjugate-pair reduction, and promotes the Newton power-sum
identity to a theorem about arbitrary finite real spectra.

There is an important logical boundary: Mathlib defines the proposition
\`RiemannHypothesis\`, but its standard library does not contain a proof of
that proposition. Accordingly, the construction of a critical-line zero is
conditional on an explicit proof argument \`hRH : RiemannHypothesis\`. No
axiom, hidden assumption, or numerical approximation is substituted for that
proof.

## 1. Certified zeta ordinates

The type \`CriticalLineZetaZero\` contains a complex number \`s\` together
with proofs that

- \`riemannZeta s = 0\`;
- \`s.re = 1 / 2\`.

Mathlib's RH proposition states that every zeta zero which is not one of the
trivial negative even integers and is not \`1\` has real part \`1 / 2\`.
The theorem \`zetaZero_realPart_eq_half_of_RH\` exposes that implication with
the same hypotheses. The constructor \`criticalLineZeroOfRH\` turns those
proofs into an element of \`CriticalLineZetaZero\`.

The ordinate map is
\[
  \gamma(s)=\operatorname{Im}(s).
\]
The theorem \`criticalLineZero_eq_ordinate\` verifies the reconstruction
\[
  s=\frac12+i\gamma(s),
\]
and \`criticalLineOrdinate_injective\` proves that no information is lost
when passing from a certified critical-line zero to its ordinate.
Consequently, \`zetaOrdinateSpectrum\` converts a finite multiset of
certified zeros into a finite multiset of real ordinates, preserving
multiplicities; it is proved injective.

This is a finite-input bridge. It does not assert that a supplied finite
multiset contains every zeta zero in a region.

## 2. Conjugation and positive-ordinate encoding

Mathlib proves the conjugation identity
\[
  \zeta(\overline{s})=\overline{\zeta(s)}.
\]
The theorem \`conjugateCriticalLineZero\` therefore maps every certified
critical-line zero to another certified critical-line zero. Its ordinate is
the negative of the original ordinate:
\[
  \gamma(\overline{s})=-\gamma(s).
\]

For a finite multiset \`P\` of strictly positive ordinates, define
\[
  \operatorname{Pair}(P)=P\uplus(-P),
\]
where \`-P\` negates every occurrence and \`⊎\` denotes multiset addition.
This is implemented by \`pairedSpectrum\`. The positive filter theorem
\`pairedSpectrum_filter_positive\` recovers the exact original positive
multiset, so \`pairedSpectrum_injective\` proves that the construction
retains all values and multiplicities.

The aggregate frequency vanishes:
\[
  \sum_{\gamma\in P}\gamma+
  \sum_{\gamma\in P}(-\gamma)=0.
\]
Thus the phase channel
\[
  \exp\!\left(i t\sum_{\gamma\in\operatorname{Pair}(P)}\gamma\right)
\]
is identically \(1\), as proved by \`aggregatePhase_pairedSpectrum\`.
This is an exact information-loss result for the aggregate channel, not a
numerical observation.

The additive signal remains a sum of individual terms. The theorem
\`additiveSignal_pairedSpectrum\` decomposes it into each positive ordinate
and its negative partner. The paired characteristic polynomial is also
faithful: \`pairedSpectrumPolynomial_injective\` proves that different
positive multisets yield different polynomial fingerprints.

## 3. Newton identities over finite spectra

The power sum is defined occurrence-by-occurrence:
\[
  p_k(P)=\sum_{\gamma\in P}\gamma^k.
\]
Repeated ordinates contribute repeatedly. The Newton remainder uses the
elementary symmetric values \`P.esymm k\`. By evaluating
Mathlib's multivariate-polynomial Newton identity on the occurrences of a
finite multiset, \`spectrumNewtonIdentity\` proves
\[
  k e_k=(-1)^{k+1}
  \sum_{\substack{a+b=k\\a<k}}
  (-1)^a e_a p_b,
  \qquad e_0=1.
\]

Vieta's formula connects the elementary symmetric values to the actual
coefficients of \`spectrumPolynomial\`. The theorem
\`spectrumPolynomial_eq_of_powerSums\` formalizes the reconstruction step:
two finite real spectra with the same cardinality and the same first
\`card spectrum\` power sums have the same characteristic polynomial.
Combining that with polynomial-fingerprint injectivity gives
\`spectrum_eq_of_powerSums\`: those power sums uniquely determine the
entire finite multiset, including multiplicity.

This is a finite exact-data statement. It does not imply that finitely many
ordinary samples of the exponential signal are alias-free. The power sums
are the derivative data at zero, up to the known factors \(i^k\), and their
reconstruction presumes exact values and known collection size.

## 4. New verified declarations

- \`criticalLineZeroOfRH\`: conditional construction of a certified zeta zero.
- \`criticalLineZero_eq_ordinate\`: reconstruction from the real ordinate.
- \`criticalLineOrdinate_injective\`: injectivity of the coordinate.
- \`conjugateCriticalLineZero\`: conjugation symmetry on certified zeros.
- \`pairedSpectrum\`: positive-ordinate representation with negative partners.
- \`totalFrequency_pairedSpectrum\`: exact aggregate cancellation.
- \`aggregatePhase_pairedSpectrum\`: constant multiplicative phase.
- \`pairedSpectrumPolynomial_injective\`: lossless paired polynomial.
- \`spectrumNewtonIdentity\`: Newton identity for finite real multisets.
- \`spectrumPolynomial_eq_of_powerSums\`: reconstruction of polynomial.
- \`spectrum_eq_of_powerSums\`: uniqueness of the finite spectrum.

The Lean examples exercise aggregate cancellation, phase constancy, positive
filter recovery, polynomial separation, Newton's identity, and power-sum
reconstruction.
