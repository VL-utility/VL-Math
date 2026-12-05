import VLMath.Core.TimeVaryingFutureObserver
import VLMath.Examples.RepresentationFamilyEvolution
import VLMath.Examples.InvariantEvolution

namespace VLMath.Examples

open VLMath

/--
The moving-frame example from the time-varying quotient development, now
completed by all future observations of the co-evolving source and observer.
-/
def movingFrameFutureStep (phase : Bool) :
    (movingFrameEvolution.futureFamily phase).sourceQuotient →
      (movingFrameEvolution.futureFamily (!phase)).sourceQuotient :=
  movingFrameEvolution.futureQuotientStep phase

/-- The future quotient transition commutes with the coordinate swap. -/
theorem movingFrameFutureStep_commutes
    (phase : Bool) (source : movingFrameStructure.Carrier) :
    movingFrameFutureStep phase
        (Quotient.mk (movingFrameEvolution.futureFamily phase).setoid source) =
      Quotient.mk (movingFrameEvolution.futureFamily (!phase)).setoid
        (swapFrameCoordinates source) := by
  simpa [movingFrameFutureStep, movingFrameEvolution] using
    movingFrameEvolution.futureQuotientStep_mk phase source

/--
The stationary-frame counterexample is repaired by future completion: the
completed quotient always admits the scheduled transition, even when the
present-only quotient does not.
-/
theorem fixedFrame_future_kernel_is_compatible (phase : Bool) :
    (fixedFrameEvolution.futureEvolution).kernelCompatible phase :=
  fixedFrameEvolution.futureKernelCompatible phase

/-- The corresponding transition between the completed future quotients. -/
def fixedFrameFutureStep (phase : Bool) :
    (fixedFrameEvolution.futureFamily phase).sourceQuotient →
      (fixedFrameEvolution.futureFamily (!phase)).sourceQuotient :=
  fixedFrameEvolution.futureQuotientStep phase

/-- The completed transition follows the source coordinate swap exactly. -/
theorem fixedFrameFutureStep_commutes
    (phase : Bool) (source : movingFrameStructure.Carrier) :
    fixedFrameFutureStep phase
        (Quotient.mk (fixedFrameEvolution.futureFamily phase).setoid source) =
      Quotient.mk (fixedFrameEvolution.futureFamily (!phase)).setoid
        (swapFrameCoordinates source) :=
  fixedFrameEvolution.futureQuotientStep_mk phase source



/--
The fixed-frame future family recovers both Boolean coordinates. Horizon zero
observes the first coordinate; horizon one observes the second after the
source swap. Thus future completion restores joint faithfulness even though
the present-only observer is lossy.
-/
theorem fixedFrame_futureFamily_jointlyFaithful :
    (fixedFrameEvolution.futureFamily false).jointlyFaithful := by
  intro left right hFuture
  have hFirst : left.1 = right.1 := by
    have hAtZero :=
      (fixedFrameEvolution.futureIndistinguishable_iff
        false left right).1 hFuture 0 ()
    simpa [fixedFrameEvolution,
      RepresentationFamilyEvolution.futureTime,
      RepresentationFamilyEvolution.futureState, phaseFamily] using hAtZero
  have hSecond : left.2 = right.2 := by
    have hAtOne :=
      (fixedFrameEvolution.futureIndistinguishable_iff
        false left right).1 hFuture 1 ()
    simpa [fixedFrameEvolution,
      RepresentationFamilyEvolution.futureTime,
      RepresentationFamilyEvolution.futureState,
      phaseFamily, swapFrameCoordinates] using hAtOne
  exact Prod.ext hFirst hSecond

/-- The product code of the future-completed observer family is faithful. -/
theorem fixedFrame_futureProduct_faithful :
    (fixedFrameEvolution.futureFamily false).product.faithful :=
  (fixedFrameEvolution.futureFamily false).product_faithful_iff_jointly_faithful.mpr
    fixedFrame_futureFamily_jointlyFaithful

/--
The hidden second-coordinate invariant, rejected by the present fixed frame,
does descend through the future-completed observer quotient.
-/
theorem fixedFrame_hiddenCoordinate_descends_through_future :
    ∃ quotientValue :
        (fixedFrameEvolution.futureFamily false).sourceQuotient → Bool,
      ∀ source,
        quotientValue
          (Quotient.mk (fixedFrameEvolution.futureFamily false).setoid source) =
            (hiddenCoordinateInvariant false).value source :=
  (fixedFrameEvolution.futureInvariant_descends_iff_compatible
    false hiddenCoordinateInvariant).2 (by
      intro left right hFuture
      have hEqual := fixedFrame_futureFamily_jointlyFaithful left right hFuture
      simpa [hiddenCoordinateInvariant] using congrArg Prod.snd hEqual)

/--
A sharp present/future distinction: the second coordinate is unavailable on
the present quotient but is exactly representable after future completion.
-/
theorem fixedFrame_future_completion_recovers_hiddenCoordinate :
    (∃ quotientValue :
        (fixedFrameEvolution.futureFamily false).sourceQuotient → Bool,
      ∀ source,
        quotientValue
          (Quotient.mk (fixedFrameEvolution.futureFamily false).setoid source) =
            (hiddenCoordinateInvariant false).value source) ∧
    ¬ ∃ quotientValue :
        (fixedFrameEvolution.family false).sourceQuotient → Bool,
      ∀ source,
        quotientValue
          (Quotient.mk (fixedFrameEvolution.family false).setoid source) =
            (hiddenCoordinateInvariant false).value source :=
  ⟨fixedFrame_hiddenCoordinate_descends_through_future,
    hiddenCoordinate_does_not_descend⟩

end VLMath.Examples
