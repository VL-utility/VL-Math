import VLMath.Core.SphericalGorenstein

namespace VLMath.Examples

open VLMath.SphericalInvariant

theorem poincare_coxeter_degree_shift :
    coxeterIndex icosahedralDegrees + 2 =
      icosahedralDegrees.d1 + icosahedralDegrees.d2 := by
  exact coxeterIndex_add_two icosahedralDegrees

theorem poincare_gorenstein_reciprocity_at_two :
    hilbertValue icosahedralDegrees (2 : ℚ)⁻¹ =
      (2 : ℚ) ^ 2 * hilbertValue icosahedralDegrees 2 := by
  apply hilbertValue_gorenstein
  · norm_num
  · norm_num [icosahedralDegrees]
  · norm_num [icosahedralDegrees]

end VLMath.Examples
