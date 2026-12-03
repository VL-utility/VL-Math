import VLMath.Examples.RepresentationFamilyEvolution
import VLMath.Core.RepresentationFamilyContinuity

namespace VLMath.Examples

open VLMath

/--
The moving observer frame transports the representation-family kernel
exactly: the source swap carries the currently visible coordinate into the
next phase's visible coordinate, and conversely.
-/
theorem movingFrame_kernelEquivalentAlongStep (phase : Bool) :
    movingFrameEvolution.kernelEquivalentAlongStep phase := by
  intro left right
  cases phase with
  | false =>
      change
        (∀ _ : Unit, left.1 = right.1) ↔
          (∀ _ : Unit,
            (swapFrameCoordinates left).2 =
              (swapFrameCoordinates right).2)
      constructor
      · intro h index
        have hFirst := h ()
        simpa [swapFrameCoordinates] using hFirst
      · intro h index
        have hAfter := h ()
        simpa [swapFrameCoordinates] using hAfter
  | true =>
      change
        (∀ _ : Unit, left.2 = right.2) ↔
          (∀ _ : Unit,
            (swapFrameCoordinates left).1 =
              (swapFrameCoordinates right).1)
      constructor
      · intro h index
        have hSecond := h ()
        simpa [swapFrameCoordinates] using hSecond
      · intro h index
        have hAfter := h ()
        simpa [swapFrameCoordinates] using hAfter

/-- The coordinate swap is a bijection, hence in particular surjective. -/
theorem swapFrameCoordinates_surjective :
    Function.Surjective swapFrameCoordinates := by
  intro target
  refine ⟨swapFrameCoordinates target, ?_⟩
  cases target
  rfl

/--
The moving-frame quotient transition is a bijection at every phase. This is
a stronger result than mere well-definedness: the transition loses no
quotient distinctions.
-/
theorem movingFrame_quotientStep_bijective (phase : Bool) :
    Function.Bijective
      (movingFrameEvolution.quotientStep phase
        (movingFrame_kernelCompatible phase)) := by
  have hCompatible :
      (fun x y h =>
        (movingFrame_kernelEquivalentAlongStep phase x y).mp h) =
      movingFrame_kernelCompatible phase := Subsingleton.elim _ _
  rw [← hCompatible]
  exact movingFrameEvolution.quotientStep_bijective_of_kernelEquivalentAlongStep
    phase
    (movingFrame_kernelEquivalentAlongStep phase)
    swapFrameCoordinates_surjective

/-- Package the moving-frame quotient transition as an equivalence. -/
noncomputable def movingFrameQuotientEquiv (phase : Bool) :
    (phaseFamily phase).sourceQuotient ≃
      (phaseFamily (!phase)).sourceQuotient :=
  movingFrameEvolution.quotientEquivOfKernelEquivalentAlongStep
    phase
    (movingFrame_kernelEquivalentAlongStep phase)
    (by
      intro target
      refine ⟨swapFrameCoordinates target, ?_⟩
      cases target
      rfl)

/-- The quotient equivalence commutes with the coordinate-swap dynamics. -/
theorem movingFrameQuotientEquiv_commutes
    (phase : Bool) (source : movingFrameStructure.Carrier) :
    movingFrameQuotientEquiv phase
        (Quotient.mk (phaseFamily phase).setoid source) =
      Quotient.mk (phaseFamily (!phase)).setoid
        (swapFrameCoordinates source) :=
  movingFrameEvolution.quotientEquivOfKernelEquivalentAlongStep_mk
    phase
    (movingFrame_kernelEquivalentAlongStep phase)
    (by
      intro target
      refine ⟨swapFrameCoordinates target, ?_⟩
      cases target
      rfl)
    source

/--
The stationary observer does not transport its kernel exactly across the
coordinate swap: a pair hidden before the step is separated afterward.
-/
theorem fixedFrame_not_kernelEquivalentAlongStep :
    ¬ fixedFrameEvolution.kernelEquivalentAlongStep false := by
  intro exactKernel
  apply fixedFrame_kernel_not_compatible
  intro x y h
  exact (exactKernel x y).mp h

end VLMath.Examples
