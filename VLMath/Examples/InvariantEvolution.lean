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
  simpa [movingFrameInvariant, movingFrameEvolution, phaseFamily] using h ()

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



/-- Kernel compatibility repeats at every phase of the moving observer. -/
theorem movingFrame_kernelCompatible_atEveryStep :
    ∀ n, movingFrameEvolution.kernelCompatible
      (movingFrameEvolution.iterateTime false n) := by
  intro n
  exact movingFrame_kernelCompatible _

/-- The moving-frame invariant descends at every successive observer phase. -/
theorem movingFrame_invariantCompatible_atEveryStep :
    ∀ n, movingFrameEvolution.invariantCompatible
      (movingFrameEvolution.iterateTime false n) movingFrameInvariant := by
  intro n
  exact movingFrame_invariant_compatible _

/-- The source swap transports the phase-dependent invariant at every step. -/
theorem movingFrame_sourcePreserved_atEveryStep :
    ∀ n source,
      (movingFrameInvariant
          (movingFrameEvolution.iterateTime false (n + 1))).value
          (movingFrameEvolution.step
            (movingFrameEvolution.iterateTime false n) source) =
        (movingFrameInvariant
          (movingFrameEvolution.iterateTime false n)).value source := by
  intro n source
  change
    (movingFrameInvariant
        (! (movingFrameEvolution.iterateTime false n))).value
        (swapFrameCoordinates source) =
      (movingFrameInvariant
        (movingFrameEvolution.iterateTime false n)).value source
  exact movingFrame_source_preserves_invariant _ source

/--
The moving observer can be composed for any finite horizon: even though its
quotient alternates between different observation frames, the induced
quotient execution preserves the represented invariant exactly.
-/
theorem movingFrame_quotientIterate_preservesInvariant
    (n : Nat)
    (quotientState : (phaseFamily false).sourceQuotient) :
    (movingFrameEvolution.quotientInvariant
        (movingFrameEvolution.iterateTime false n)
        movingFrameInvariant
        (movingFrame_invariantCompatible_atEveryStep n)).value
      (movingFrameEvolution.quotientIterate false
        movingFrame_kernelCompatible_atEveryStep n quotientState) =
    (movingFrameEvolution.quotientInvariant false
        movingFrameInvariant
        (movingFrame_invariantCompatible_atEveryStep 0)).value
      quotientState :=
  movingFrameEvolution.quotientIterate_preservesInvariant
    false movingFrameInvariant
    movingFrame_kernelCompatible_atEveryStep
    movingFrame_invariantCompatible_atEveryStep
    movingFrame_sourcePreserved_atEveryStep
    n quotientState


/-- The second coordinate remains hidden in the fixed first-coordinate frame. -/
def hiddenCoordinateInvariant :
    Bool → InvariantSpec movingFrameStructure Bool :=
  fun _ => { value := fun state => state.2 }

/--
The hidden second-coordinate invariant is not constant on the fixed observer's
indistinguishability classes, so it cannot descend to that quotient.
-/
theorem hiddenCoordinate_not_compatible :
    ¬ fixedFrameEvolution.invariantCompatible false
        hiddenCoordinateInvariant := by
  intro compatible
  have hSame :
      (fixedFrameEvolution.family false).indistinguishable
        (false, false) (false, true) := by
    change (phaseFamily false).indistinguishable
      (false, false) (false, true)
    intro index
    cases index
    rfl
  have hValues := compatible (false, false) (false, true) hSame
  have hContradiction : false = true := by
    simpa [hiddenCoordinateInvariant] using hValues
  cases hContradiction

/-- The quotient descent criterion rejects the observer-erased coordinate. -/
theorem hiddenCoordinate_does_not_descend :
    ¬ ∃ quotientValue :
        (fixedFrameEvolution.family false).sourceQuotient → Bool,
      ∀ source,
        quotientValue
          (Quotient.mk (fixedFrameEvolution.family false).setoid source) =
            (hiddenCoordinateInvariant false).value source := by
  intro hDescends
  exact hiddenCoordinate_not_compatible
    ((fixedFrameEvolution.invariant_descends_iff_compatible
      false hiddenCoordinateInvariant).1 hDescends)

end VLMath.Examples
