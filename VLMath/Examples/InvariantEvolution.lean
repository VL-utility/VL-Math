import VLMath.Core.InvariantEvolution
import VLMath.Examples.RepresentationFamilyEvolution
import VLMath.Examples.InvariantSpec

namespace VLMath.Examples

open VLMath

/-- A simple invariant to transport through the alternating moving frame. -/
def movingFrameConstantInvariant :
    InvariantSpec movingFrameStructure Nat where
  value := fun _ => 7

/-- A constant invariant is representable by every phase of the moving frame. -/
theorem movingFrame_constantInvariant_compatible (phase : Bool) :
    movingFrameEvolution.invariantCompatible phase
      movingFrameConstantInvariant := by
  intro left right h
  rfl

/--
The induced observer-quotient transition preserves the descended invariant
even though the observation frame and source coordinates both change.
-/
theorem movingFrame_quotient_preserves_constantInvariant (phase : Bool) :
    ∀ quotientState,
      (movingFrameEvolution.quotientInvariant (!phase)
          movingFrameConstantInvariant
          (movingFrame_constantInvariant_compatible (!phase))).value
          (movingFrameEvolution.quotientStep phase
            (movingFrame_kernelCompatible phase) quotientState) =
        (movingFrameEvolution.quotientInvariant phase
          movingFrameConstantInvariant
          (movingFrame_constantInvariant_compatible phase)).value
          quotientState :=
  movingFrameEvolution.quotientInvariant_preservedBy_quotientStep
    phase movingFrameConstantInvariant
    (movingFrame_kernelCompatible phase)
    (movingFrame_constantInvariant_compatible phase)
    (movingFrame_constantInvariant_compatible (!phase))
    (by intro source; rfl)

end VLMath.Examples
