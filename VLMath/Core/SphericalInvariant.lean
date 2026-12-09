import Mathlib

/-!
# Exact kernel for ADE spherical 3-space-form invariant series

This module formalizes the rational algebra attached to two positive Klein
degrees. The link from these arithmetic expressions to geometric spectra
requires separate representation-theoretic and analytic theorems.
-/

namespace VLMath
namespace SphericalInvariant

/-- The two positive degrees in the invariant-series kernel. -/
structure KleinDegrees where
  d1 : ℕ
  d2 : ℕ
  d1_pos : 0 < d1
  d2_pos : 0 < d2
  deriving DecidableEq, Repr

/-- Numerator exponent in the complete-intersection Hilbert series. -/
def coxeterIndex (D : KleinDegrees) : ℕ := D.d1 + D.d2 - 2

/-- Rational group-order expression d1*d2/2. -/
def groupOrder (D : KleinDegrees) : ℚ :=
  (D.d1 : ℚ) * (D.d2 : ℚ) / 2

/-- Leading Laurent coefficient. -/
def residue (D : KleinDegrees) : ℚ :=
  2 / ((D.d1 : ℚ) * (D.d2 : ℚ))

/-- Constant Laurent coefficient. -/
def constantTerm (D : KleinDegrees) : ℚ :=
  (((coxeterIndex D : ℕ) : ℚ) ^ 2 -
    ((D.d1 : ℚ) ^ 2 + (D.d2 : ℚ) ^ 2) / 3) /
    (8 * groupOrder D)

/-- Second-order term from the reciprocal hyperbolic sines. -/
def sinhSecondTerm (D : KleinDegrees) : ℚ :=
  ((D.d1 : ℚ) ^ 2 + (D.d2 : ℚ) ^ 2) / 24

/-- Fourth-order term from the reciprocal hyperbolic sines. -/
def sinhFourthTerm (D : KleinDegrees) : ℚ :=
  ((D.d1 : ℚ) ^ 4 + (D.d2 : ℚ) ^ 4) / 1920 +
    ((D.d1 : ℚ) ^ 2 * (D.d2 : ℚ) ^ 2) / 576

/-- Second-order term in the normalized product. -/
def normalizedSecondTerm (D : KleinDegrees) : ℚ :=
  (((coxeterIndex D : ℕ) : ℚ) ^ 2) / 8 - sinhSecondTerm D

/-- Fourth-order term in the normalized product. -/
def normalizedFourthTerm (D : KleinDegrees) : ℚ :=
  (((coxeterIndex D : ℕ) : ℚ) ^ 4) / 384 -
    sinhFourthTerm D - sinhSecondTerm D * normalizedSecondTerm D

/-- Quadratic Laurent coefficient a₂. -/
def quadraticTerm (D : KleinDegrees) : ℚ :=
  2 * normalizedFourthTerm D /
    ((D.d1 : ℚ) * (D.d2 : ℚ))

/-- The three rational numbers in the compact Laurent kernel. -/
structure LaurentKernel where
  aMinusTwo : ℚ
  aZero : ℚ
  aTwo : ℚ
  deriving DecidableEq, Repr

def kernel (D : KleinDegrees) : LaurentKernel where
  aMinusTwo := residue D
  aZero := constantTerm D
  aTwo := quadraticTerm D

/-- The leading Laurent coefficient is the reciprocal group-order expression. -/
theorem residue_eq_groupOrder_inv (D : KleinDegrees) :
    residue D = (groupOrder D)⁻¹ := by
  have hd1 : (D.d1 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt D.d1_pos)
  have hd2 : (D.d2 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt D.d2_pos)
  unfold residue groupOrder
  field_simp [hd1, hd2]
  <;> ring

/-- Degrees for the round three-sphere. -/
def sphereDegrees : KleinDegrees where
  d1 := 2
  d2 := 1
  d1_pos := by norm_num
  d2_pos := by norm_num

/-- Degrees for L(p,1), p positive. -/
def lensDegrees (p : ℕ) (hp : 0 < p) : KleinDegrees where
  d1 := 2
  d2 := p
  d1_pos := by norm_num
  d2_pos := hp

/-- Degrees for the binary-dihedral family, n at least two. -/
def binaryDihedralDegrees (n : ℕ) (hn : 2 ≤ n) : KleinDegrees where
  d1 := 4
  d2 := 2 * n
  d1_pos := by norm_num
  d2_pos := by omega

/-- Degrees for the binary tetrahedral group. -/
def tetrahedralDegrees : KleinDegrees where
  d1 := 6
  d2 := 8
  d1_pos := by norm_num
  d2_pos := by norm_num

/-- Degrees for the binary octahedral group. -/
def octahedralDegrees : KleinDegrees where
  d1 := 8
  d2 := 12
  d1_pos := by norm_num
  d2_pos := by norm_num

/-- Degrees for the binary icosahedral group. -/
def icosahedralDegrees : KleinDegrees where
  d1 := 12
  d2 := 20
  d1_pos := by norm_num
  d2_pos := by norm_num

/-- Count nonnegative integer pairs i,j satisfying i*d1 + j*d2 = n. -/
def partitionCount (d1 d2 n : ℕ) : ℕ :=
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1)).product (Finset.range (n + 1))
  (pairs.filter (fun ij => ij.1 * d1 + ij.2 * d2 = n)).card

/-- Coefficient specification for (1+t^h)/((1-t^d1)(1-t^d2)). -/
def molienCoefficient (D : KleinDegrees) (n : ℕ) : ℕ :=
  partitionCount D.d1 D.d2 n +
    if coxeterIndex D ≤ n then
      partitionCount D.d1 D.d2 (n - coxeterIndex D)
    else 0

/-- A nonnegative half-integer spin represented by two times its value. -/
def spinParameter (twoS : ℕ) : ℚ := (twoS : ℚ) / 2

/-- The sign (-1)^(2s+1). -/
def casimirParitySign (twoS : ℕ) : ℚ :=
  if twoS % 2 = 1 then 1 else -1

/-- Finite correction in the proposed Casimir expression. -/
def casimirFiniteCorrection (D : KleinDegrees) (twoS : ℕ) : ℚ :=
  ∑ n ∈ Finset.range twoS,
    (molienCoefficient D n : ℚ) *
      ((n : ℚ) + 1 - (twoS : ℚ)) *
      ((n : ℚ) + 1 - spinParameter twoS)

/-- Exact rational evaluator for the supplied Casimir expression. -/
def casimirExpression (D : KleinDegrees) (twoS : ℕ) : ℚ :=
  if twoS = 0 then quadraticTerm D else
    casimirParitySign twoS / 2 *
      (-(spinParameter twoS ^ 4) / 2 * residue D -
        4 * spinParameter twoS ^ 2 * constantTerm D -
        4 * quadraticTerm D + casimirFiniteCorrection D twoS)

/-- Finite correction in the supplied eta-at-zero expression. -/
def etaZeroFiniteCorrection (D : KleinDegrees) (twoS : ℕ) : ℚ :=
  ∑ n ∈ Finset.range twoS,
    (molienCoefficient D n : ℚ) *
      ((twoS : ℚ) - 1 - (n : ℚ))

/-- Exact rational evaluator for the supplied eta-at-zero expression. -/
def etaZeroExpression (D : KleinDegrees) (twoS : ℕ) : ℚ :=
  if twoS = 0 then 0 else
    -(4 / 3 : ℚ) * spinParameter twoS ^ 3 * residue D -
      4 * spinParameter twoS * constantTerm D +
      etaZeroFiniteCorrection D twoS

/-- Finite correction in the supplied eta-at-minus-one expression. -/
def etaMinusOneFiniteCorrection (D : KleinDegrees) (twoS : ℕ) : ℚ :=
  ∑ n ∈ Finset.range twoS,
    (molienCoefficient D n : ℚ) *
      ((n : ℚ) + 1 - (twoS : ℚ)) *
      ((n : ℚ) + 1 - spinParameter twoS)

/-- Exact rational evaluator for the supplied eta-at-minus-one expression. -/
def etaMinusOneExpression (D : KleinDegrees) (twoS : ℕ) : ℚ :=
  if twoS = 0 then 0 else
    -etaMinusOneFiniteCorrection D twoS

end SphericalInvariant
end VLMath
