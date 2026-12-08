import Mathlib
import VLMath.Core.FiniteSpectrum

namespace VLMath.Examples

open VLMath

/--
Two finite spectra with the same total frequency but different contents.
They expose the information lost by retaining only the aggregate sum.
-/
def sumCollisionLeft : FiniteSpectrum :=
  Multiset.ofList [0, 2]

def sumCollisionRight : FiniteSpectrum :=
  Multiset.ofList [1, 1]

theorem sumCollision_has_equal_total :
    totalFrequency sumCollisionLeft =
      totalFrequency sumCollisionRight := by
  norm_num [totalFrequency, sumCollisionLeft, sumCollisionRight]

theorem sumCollision_has_different_fingerprints :
    spectrumFingerprint sumCollisionLeft ≠
      spectrumFingerprint sumCollisionRight := by
  intro h
  have hAtZero :
      spectrumMultiplicity sumCollisionLeft 0 =
        spectrumMultiplicity sumCollisionRight 0 :=
    congrFun h 0
  norm_num [spectrumMultiplicity, sumCollisionLeft,
    sumCollisionRight] at hAtZero

/-- The exact fingerprint representation is faithful on all finite spectra. -/
theorem finiteSpectrumFingerprint_is_faithful :
    Function.Injective finiteSpectrumRepresentation.encode :=
  spectrumFingerprint_injective

theorem sumCollision_has_different_polynomials :
    spectrumPolynomial sumCollisionLeft ≠
      spectrumPolynomial sumCollisionRight := by
  intro h
  have hRoots := congrArg Polynomial.roots h
  have hSpectra : sumCollisionLeft = sumCollisionRight := by
    simpa only [spectrumPolynomial_roots] using hRoots
  have hAtZero := congrArg (fun spectrum : FiniteSpectrum =>
    spectrumMultiplicity spectrum 0) hSpectra
  norm_num [spectrumMultiplicity, sumCollisionLeft,
    sumCollisionRight] at hAtZero

/-- The coefficient-level polynomial representation is faithful. -/
theorem finiteSpectrumPolynomial_is_faithful :
    Function.Injective finiteSpectrumPolynomialRepresentation.encode :=
  spectrumPolynomial_injective

end VLMath.Examples
