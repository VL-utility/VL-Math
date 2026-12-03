import VLMath.Core.RepresentationFamilyEvolution

namespace VLMath.Examples

open VLMath

/-- The source state consists of two Boolean coordinates. -/
def movingFrameStructure : Structure where
  Carrier := Bool × Bool

/-- Exchange the two source coordinates. -/
def swapFrameCoordinates (state : movingFrameStructure.Carrier) :
    movingFrameStructure.Carrier :=
  (state.2, state.1)

/--
At phase false the observer reads the first coordinate; at phase true it
reads the second coordinate. The single component is sufficient here because
the example isolates a moving observation frame rather than observer fusion.
-/
def phaseFamily (phase : Bool) :
    RepresentationFamily movingFrameStructure Unit where
  component := fun _ =>
    { Code := Bool
      encode := fun state => if phase then state.2 else state.1 }

/--
The observation frame alternates in lockstep with the source coordinate
swap. This co-evolution should preserve the information quotient.
-/
def movingFrameEvolution :
    RepresentationFamilyEvolution movingFrameStructure Unit Bool where
  family := phaseFamily
  next := fun phase => !phase
  step := swapFrameCoordinates

/--
The moving frame is kernel-compatible at every phase: a coordinate hidden
now remains hidden after the source swap and observer-frame swap.
-/
theorem movingFrame_kernelCompatible (phase : Bool) :
    movingFrameEvolution.kernelCompatible phase := by
  intro left right hKernel
  cases phase with
  | false =>
      have hFirst : left.1 = right.1 := by
        simpa [phaseFamily] using hKernel ()
      simpa [phaseFamily, swapFrameCoordinates] using hFirst
  | true =>
      have hSecond : left.2 = right.2 := by
        simpa [phaseFamily] using hKernel ()
      simpa [phaseFamily, swapFrameCoordinates] using hSecond

/-- The induced quotient transition for the moving frame. -/
def movingFrameQuotientStep (phase : Bool) :
    (phaseFamily phase).sourceQuotient →
      (phaseFamily (!phase)).sourceQuotient :=
  movingFrameEvolution.quotientStep phase
    (movingFrame_kernelCompatible phase)

/-- The moving-frame quotient transition commutes with the source transition. -/
theorem movingFrameQuotientStep_commutes
    (phase : Bool) (source : movingFrameStructure.Carrier) :
    movingFrameQuotientStep phase
        (Quotient.mk (phaseFamily phase).setoid source) =
      Quotient.mk (phaseFamily (!phase)).setoid
        (swapFrameCoordinates source) :=
  movingFrameEvolution.quotientStep_mk phase
    (movingFrame_kernelCompatible phase) source

/--
A fixed first-coordinate observer does not remain compatible with the same
coordinate swap: information hidden before the step becomes visible after it.
-/
def fixedFrameEvolution :
    RepresentationFamilyEvolution movingFrameStructure Unit Bool where
  family := fun _ => phaseFamily false
  next := fun phase => !phase
  step := swapFrameCoordinates

theorem fixedFrame_kernel_not_compatible :
    ¬ fixedFrameEvolution.kernelCompatible false := by
  intro compatible
  have hBefore :
      (phaseFamily false).indistinguishable
        (false, false) (false, true) := by
    intro index
    cases index
    rfl
  have hAfter := compatible (false, false) (false, true) hBefore
  have hContradiction : false = true := by
    have hAtUnit := hAfter ()
    simpa [fixedFrameEvolution, phaseFamily, swapFrameCoordinates] using hAtUnit
  cases hContradiction

/--
By the exact descent criterion, the fixed-frame coordinate swap cannot be
implemented on its information quotient.
-/
theorem fixedFrame_transition_does_not_descend :
    ¬ ∃ quotientStep :
        (phaseFamily false).sourceQuotient →
          (phaseFamily false).sourceQuotient,
      ∀ source,
        quotientStep
            (Quotient.mk (phaseFamily false).setoid source) =
          Quotient.mk (phaseFamily false).setoid
            (swapFrameCoordinates source) := by
  intro hDescends
  exact fixedFrame_kernel_not_compatible
    ((fixedFrameEvolution.transition_descends_iff false).1 hDescends)

end VLMath.Examples
