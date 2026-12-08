import Mathlib
import VLMath.Core.ZetaSpectrum

namespace VLMath.Examples

open VLMath

def positiveSpectrumOne : PositiveSpectrum :=
  Multiset.singleton ⟨1, by norm_num⟩

def positiveSpectrumTwo : PositiveSpectrum :=
  Multiset.singleton ⟨2, by norm_num⟩

def sampleSpectrum : FiniteSpectrum :=
  Multiset.ofList [1, 2, 1]

def sampleSpectrumPermuted : FiniteSpectrum :=
  Multiset.ofList [2, 1, 1]

/-- Every generated conjugate-paired finite spectrum has zero total frequency. -/
theorem paired_one_has_zero_total :
    totalFrequency (pairedSpectrum positiveSpectrumOne) = 0 :=
  totalFrequency_pairedSpectrum positiveSpectrumOne

/-- The multiplicative phase is constant on the conjugate-paired spectrum. -/
theorem paired_one_has_constant_phase (t : ℝ) :
    aggregatePhase (pairedSpectrum positiveSpectrumOne) t = 1 :=
  aggregatePhase_pairedSpectrum positiveSpectrumOne t

/-- Positive filtering recovers the original positive-ordinate multiset. -/
theorem positive_filter_recovers_input :
    (pairedSpectrum positiveSpectrumTwo).filter (fun γ => 0 < γ) =
      positiveSpectrumTwo.map Subtype.val :=
  pairedSpectrum_filter_positive positiveSpectrumTwo

/-- The polynomial representation distinguishes different positive histories. -/
theorem paired_positive_histories_have_different_polynomials :
    pairedSpectrumPolynomial positiveSpectrumOne ≠
      pairedSpectrumPolynomial positiveSpectrumTwo := by
  intro h
  have hSpectra : pairedSpectrum positiveSpectrumOne =
      pairedSpectrum positiveSpectrumTwo :=
    pairedSpectrum_injective (spectrumPolynomial_injective h)
  have hAtOne := congrArg (fun s : FiniteSpectrum => s.count (1 : ℝ)) hSpectra
  norm_num [pairedSpectrum, positiveSpectrumOne,
    positiveSpectrumTwo] at hAtOne

/-- The formal Newton identity applies to a concrete repeated-frequency spectrum. -/
theorem sample_newton_identity :
    (2 : ℝ) * sampleSpectrum.esymm 2 =
      (-1 : ℝ) ^ 3 * spectrumNewtonRemainder sampleSpectrum 2 :=
  spectrumNewtonIdentity sampleSpectrum 2

/--
The first two positive power sums, with cardinality, determine the polynomial
of a two-element spectrum. This example exercises the general reconstruction
theorem on two orderings of the same repeated-frequency multiset.
-/
theorem sample_polynomial_reconstruction :
    spectrumPolynomial sampleSpectrum =
      spectrumPolynomial sampleSpectrumPermuted := by
  apply spectrumPolynomial_eq_of_powerSums
  · norm_num [sampleSpectrum, sampleSpectrumPermuted]
  · intro k hk
    norm_num [spectrumPowerSum, sampleSpectrum,
      sampleSpectrumPermuted]

/-- Conjugation sends a critical-line ordinate to its negative. -/
theorem conjugate_ordinate_is_negative (z : CriticalLineZetaZero) :
    criticalLineOrdinate (conjugateCriticalLineZero z) =
      -criticalLineOrdinate z :=
  criticalLineOrdinate_conjugate z

end VLMath.Examples
