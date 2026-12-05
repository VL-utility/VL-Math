import VLMath.Core.InvariantEvolution
import VLMath.Examples.RepresentationFamilyEvolution

namespace VLMath.Examples

open VLMath

/--
The invariant follows the coordinate currently exposed by the moving frame:
the first coordinate in the false phase and the second in the true phase.
-/
def movingFrameInvariant : Bool → InvariantSpec movingFrameStructure Bool :=
  fun phase =>
    { value := fun state => if phase then state.2 else state.1 }

/-- The time-indexed invariant is exactly the observation made by each frame. -/
theorem movingFrame_invariant_compatible (phase : Bool) :
    movingFrameEvolution.invariantCompatible phase movingFrameInvariant := by
  intro left right h
  simpa [movingFrameInvariant, phaseFamily] using h ()

/--
Swapping the source coordinates and advancing the observer phase preserves
the value currently being observed.
-/
theorem movingFrame_source_preserves_invariant
    (phase : Bool) (source : movingFrameStructure.Carrier) :
    (movingFrameInvariant (!phase)).value
        (swapFrameCoordinates source) =
      (movingFrameInvariant phase).value source := by
  cases phase <;> rfl

/--
The induced quotient transition preserves the nonconstant, time-indexed
invariant even though the observation frame, source coordinates, and
quotient carrier evolve together.
-/
theorem movingFrame_quotient_preserves_invariant (phase : Bool) :
    ∀ quotientState,
      (movingFrameEvolution.quotientInvariant (!phase)
          movingFrameInvariant
          (movingFrame_invariant_compatible (!phase))).value
          (movingFrameEvolution.quotientStep phase
            (movingFrame_kernelCompatible phase) quotientState) =
        (movingFrameEvolution.quotientInvariant phase
          movingFrameInvariant
          (movingFrame_invariant_compatible phase)).value
          quotientState :=
  movingFrameEvolution.quotientInvariant_preservedBy_quotientStep
    phase movingFrameInvariant
    (movingFrame_kernelCompatible phase)
    (movingFrame_invariant_compatible phase)
    (movingFrame_invariant_compatible (!phase))
    (movingFrame_source_preserves_invariant phase)

end VLMath.Examples
