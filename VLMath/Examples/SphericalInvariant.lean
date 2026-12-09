import VLMath.Core.SphericalInvariant

namespace VLMath.Examples

open VLMath.SphericalInvariant

theorem sphere_kernel :
    kernel sphereDegrees = ⟨1, -(1 : ℚ) / 12, (1 : ℚ) / 240⟩ := by
  norm_num [kernel, sphereDegrees, residue, constantTerm, quadraticTerm,
    coxeterIndex, groupOrder, sinhSecondTerm, sinhFourthTerm,
    normalizedSecondTerm, normalizedFourthTerm]

theorem lens_two_kernel :
    kernel (lensDegrees 2 (by norm_num)) =
      ⟨(1 : ℚ) / 2, (1 : ℚ) / 12, -(7 : ℚ) / 240⟩ := by
  norm_num [kernel, lensDegrees, residue, constantTerm, quadraticTerm,
    coxeterIndex, groupOrder, sinhSecondTerm, sinhFourthTerm,
    normalizedSecondTerm, normalizedFourthTerm]

theorem binary_dihedral_two_kernel :
    kernel (binaryDihedralDegrees 2 (by norm_num)) =
      ⟨(1 : ℚ) / 8, (19 : ℚ) / 48, -(187 : ℚ) / 960⟩ := by
  norm_num [kernel, binaryDihedralDegrees, residue, constantTerm,
    quadraticTerm, coxeterIndex, groupOrder, sinhSecondTerm,
    sinhFourthTerm, normalizedSecondTerm, normalizedFourthTerm]

theorem tetrahedral_kernel :
    kernel tetrahedralDegrees =
      ⟨(1 : ℚ) / 24, (83 : ℚ) / 144, -(3761 : ℚ) / 8640⟩ := by
  norm_num [kernel, tetrahedralDegrees, residue, constantTerm,
    quadraticTerm, coxeterIndex, groupOrder, sinhSecondTerm,
    sinhFourthTerm, normalizedSecondTerm, normalizedFourthTerm]

theorem octahedral_kernel :
    kernel octahedralDegrees =
      ⟨(1 : ℚ) / 48, (191 : ℚ) / 288, -(11321 : ℚ) / 17280⟩ := by
  norm_num [kernel, octahedralDegrees, residue, constantTerm,
    quadraticTerm, coxeterIndex, groupOrder, sinhSecondTerm,
    sinhFourthTerm, normalizedSecondTerm, normalizedFourthTerm]

theorem poincare_kernel :
    kernel icosahedralDegrees =
      ⟨(1 : ℚ) / 120, (539 : ℚ) / 720, -(43553 : ℚ) / 43200⟩ := by
  norm_num [kernel, icosahedralDegrees, residue, constantTerm,
    quadraticTerm, coxeterIndex, groupOrder, sinhSecondTerm,
    sinhFourthTerm, normalizedSecondTerm, normalizedFourthTerm]

theorem poincare_residue_is_inverse_order :
    residue icosahedralDegrees = (groupOrder icosahedralDegrees)⁻¹ := by
  exact residue_eq_groupOrder_inv icosahedralDegrees

theorem poincare_molien_first_coefficients :
    molienCoefficient icosahedralDegrees 0 = 1 ∧
    molienCoefficient icosahedralDegrees 12 = 1 ∧
    molienCoefficient icosahedralDegrees 20 = 1 ∧
    molienCoefficient icosahedralDegrees 30 = 1 := by
  native_decide

theorem poincare_scalar_expression :
    casimirExpression icosahedralDegrees 0 = -(43553 : ℚ) / 43200 := by
  norm_num [casimirExpression, quadraticTerm, icosahedralDegrees,
    coxeterIndex, sinhSecondTerm, sinhFourthTerm,
    normalizedSecondTerm, normalizedFourthTerm]

theorem poincare_spinor_expression :
    casimirExpression icosahedralDegrees 1 =
      (567443 : ℚ) / 345600 := by
  norm_num [casimirExpression, casimirParitySign, casimirFiniteCorrection,
    spinParameter, molienCoefficient, partitionCount, icosahedralDegrees,
    coxeterIndex, residue, constantTerm, quadraticTerm, groupOrder,
    sinhSecondTerm, sinhFourthTerm, normalizedSecondTerm,
    normalizedFourthTerm]

theorem poincare_spin_one_expression :
    casimirExpression icosahedralDegrees 2 = -(349 : ℚ) / 675 := by
  norm_num [casimirExpression, casimirParitySign, casimirFiniteCorrection,
    spinParameter, molienCoefficient, partitionCount, icosahedralDegrees,
    coxeterIndex, residue, constantTerm, quadraticTerm, groupOrder,
    sinhSecondTerm, sinhFourthTerm, normalizedSecondTerm,
    normalizedFourthTerm, Finset.sum_range_succ]

theorem poincare_dirac_eta_expression :
    etaZeroExpression icosahedralDegrees 1 = -(1079 : ℚ) / 720 := by
  norm_num [etaZeroExpression, etaZeroFiniteCorrection, spinParameter,
    molienCoefficient, partitionCount, icosahedralDegrees,
    coxeterIndex, residue, constantTerm, quadraticTerm, groupOrder,
    sinhSecondTerm, sinhFourthTerm, normalizedSecondTerm,
    normalizedFourthTerm]

end VLMath.Examples
