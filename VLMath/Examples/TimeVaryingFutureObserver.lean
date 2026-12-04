import VLMath.Core.TimeVaryingFutureObserver
import VLMath.Examples.RepresentationFamilyEvolution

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

end VLMath.Examples
