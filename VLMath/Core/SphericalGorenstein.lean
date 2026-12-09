import Mathlib
import VLMath.Core.SphericalInvariant

/-!
# Gorenstein reciprocity for the ADE Hilbert series

The rational identity below is an evaluation-level form of
P(t⁻¹) = t² P(t).  Its hypotheses exclude zero and the poles of the
rational expression.  Multiplying by t gives the inversion-invariant
rescaled Hilbert function t P(t), which is the algebraic symmetry behind
the even rescaling used in the Laurent expansion.
-/

namespace VLMath.SphericalInvariant

/-- The Hilbert-series rational function evaluated at a rational point. -/
def hilbertValue (D : KleinDegrees) (t : ℚ) : ℚ :=
  (1 + t ^ coxeterIndex D) /
    ((1 - t ^ D.d1) * (1 - t ^ D.d2))

/-- The total denominator degree exceeds the numerator degree by two. -/
theorem coxeterIndex_add_two (D : KleinDegrees) :
    coxeterIndex D + 2 = D.d1 + D.d2 := by
  have hd1 := D.d1_pos
  have hd2 := D.d2_pos
  unfold coxeterIndex
  omega

/-- Inversion of one numerator factor, with the zero denominator excluded. -/
private theorem one_add_inv_pow (t : ℚ) (n : ℕ) (ht : t ≠ 0) :
    1 + (t⁻¹) ^ n = (1 + t ^ n) / (t ^ n) := by
  rw [inv_pow]
  field_simp [pow_ne_zero n ht]
  <;> ring

/-- Inversion of one denominator factor, with the zero denominator excluded. -/
private theorem one_sub_inv_pow (t : ℚ) (n : ℕ) (ht : t ≠ 0) :
    1 - (t⁻¹) ^ n = -(1 - t ^ n) / (t ^ n) := by
  rw [inv_pow]
  field_simp [pow_ne_zero n ht]
  <;> ring

/--
Gorenstein reciprocity for the rational Hilbert series:
P(t⁻¹) = t² P(t), away from zero and the poles.

The proof is entirely rational algebra.  It does not use an assumption about
a geometric operator or a spectral interpretation.
-/
theorem hilbertValue_gorenstein
    (D : KleinDegrees) (t : ℚ)
    (ht : t ≠ 0)
    (h1 : 1 - t ^ D.d1 ≠ 0)
    (h2 : 1 - t ^ D.d2 ≠ 0) :
    hilbertValue D t⁻¹ = t ^ 2 * hilbertValue D t := by
  unfold hilbertValue
  rw [one_add_inv_pow t (coxeterIndex D) ht,
    one_sub_inv_pow t D.d1 ht,
    one_sub_inv_pow t D.d2 ht]
  have hp1 : t ^ D.d1 ≠ 0 := pow_ne_zero _ ht
  have hp2 : t ^ D.d2 ≠ 0 := pow_ne_zero _ ht
  have hph : t ^ coxeterIndex D ≠ 0 := pow_ne_zero _ ht
  field_simp [hp1, hp2, hph, h1, h2]
  have hPow : t ^ D.d1 * t ^ D.d2 =
      t ^ coxeterIndex D * t ^ 2 := by
    calc
      t ^ D.d1 * t ^ D.d2 = t ^ (D.d1 + D.d2) := by
        rw [← pow_add]
      _ = t ^ (coxeterIndex D + 2) := by
        rw [coxeterIndex_add_two]
      _ = t ^ coxeterIndex D * t ^ 2 := by
        rw [pow_add]
  calc
    (1 + t ^ coxeterIndex D) * t ^ D.d1 * t ^ D.d2 =
        (1 + t ^ coxeterIndex D) * (t ^ D.d1 * t ^ D.d2) := by ring
    _ = (1 + t ^ coxeterIndex D) *
        (t ^ coxeterIndex D * t ^ 2) := by rw [hPow]
    _ = t ^ coxeterIndex D * (1 + t ^ coxeterIndex D) * t ^ 2 := by ring

/-- The rescaled Hilbert function t*P(t) is invariant under t ↦ t⁻¹. -/
theorem rescaledHilbertValue_invariant
    (D : KleinDegrees) (t : ℚ)
    (ht : t ≠ 0)
    (h1 : 1 - t ^ D.d1 ≠ 0)
    (h2 : 1 - t ^ D.d2 ≠ 0) :
    t⁻¹ * hilbertValue D t⁻¹ = t * hilbertValue D t := by
  rw [hilbertValue_gorenstein D t ht h1 h2]
  field_simp [ht]
  <;> ring

end VLMath.SphericalInvariant
