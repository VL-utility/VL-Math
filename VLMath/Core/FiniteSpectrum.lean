import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Count
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import VLMath.Core.Representation

namespace VLMath

/--
An unordered finite collection of real frequencies. A multiset records each
frequency together with its multiplicity.
-/
abbrev FiniteSpectrum := Multiset ℝ

/-- The number of occurrences of a frequency in a finite spectrum. -/
noncomputable def spectrumMultiplicity (spectrum : FiniteSpectrum)
    (frequency : ℝ) : ℕ := by
  classical
  exact spectrum.count frequency

/--
The complete frequency histogram. Unlike a sum, it preserves every value
and its multiplicity.
-/
noncomputable def spectrumFingerprint (spectrum : FiniteSpectrum) :
    ℝ → ℕ :=
  fun frequency => spectrumMultiplicity spectrum frequency

/--
Two finite spectra have the same fingerprint exactly when they are the same
multiset, including multiplicity.
-/
theorem spectrumFingerprint_injective :
    Function.Injective spectrumFingerprint := by
  classical
  intro left right h
  apply Multiset.ext'
  intro frequency
  exact congrFun h frequency

theorem spectrumFingerprint_eq_iff
    (left right : FiniteSpectrum) :
    spectrumFingerprint left = spectrumFingerprint right ↔ left = right := by
  constructor
  · intro h
    exact spectrumFingerprint_injective h
  · intro h
    cases h
    rfl

/-- The total frequency retained by the multiplicative phase. -/
def totalFrequency (spectrum : FiniteSpectrum) : ℝ :=
  spectrum.sum

@[simp]
theorem totalFrequency_add (left right : FiniteSpectrum) :
    totalFrequency (left + right) =
      totalFrequency left + totalFrequency right := by
  simp [totalFrequency]

/-- The spectrum domain viewed as a VL-Math source structure. -/
def finiteSpectrumStructure : Structure where
  Carrier := FiniteSpectrum

/--
A representation that records the exact multiplicity of every real frequency.
Its code is a function with finite support.
-/
noncomputable def finiteSpectrumRepresentation :
    Representation finiteSpectrumStructure where
  Code := ℝ → ℕ
  encode := spectrumFingerprint

theorem finiteSpectrumRepresentation_faithful :
    finiteSpectrumRepresentation.faithful :=
  spectrumFingerprint_injective

/--
The monic polynomial whose roots are the frequencies, with multiplicity.
This is a finite coefficient encoding of the spectrum.
-/
noncomputable def spectrumPolynomial (spectrum : FiniteSpectrum) : Polynomial ℝ :=
  (spectrum.map fun frequency => Polynomial.X - Polynomial.C frequency).prod

/-- The roots of the spectrum polynomial recover the complete multiset. -/
theorem spectrumPolynomial_roots (spectrum : FiniteSpectrum) :
    (spectrumPolynomial spectrum).roots = spectrum := by
  classical
  exact Polynomial.roots_multiset_prod_X_sub_C spectrum

/--
The polynomial fingerprint is injective: equal polynomials have exactly the
same roots, including multiplicity.
-/
theorem spectrumPolynomial_injective :
    Function.Injective spectrumPolynomial := by
  intro left right h
  have hRoots := congrArg Polynomial.roots h
  simpa only [spectrumPolynomial_roots] using hRoots

/-- A finite polynomial is a faithful, coefficient-level spectrum code. -/
noncomputable def finiteSpectrumPolynomialRepresentation :
    Representation finiteSpectrumStructure where
  Code := Polynomial ℝ
  encode := spectrumPolynomial

theorem finiteSpectrumPolynomialRepresentation_faithful :
    finiteSpectrumPolynomialRepresentation.faithful :=
  spectrumPolynomial_injective

end VLMath
