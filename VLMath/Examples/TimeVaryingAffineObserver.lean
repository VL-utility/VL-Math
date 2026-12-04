import VLMath.Core.TimeVaryingAffineObserver

namespace VLMath.Examples

open VLMath

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev F2 := ZMod 2
abbrev TwoCoordinateState := F2 × F2

/-- Exchange the two coordinates over the finite field F₂. -/
def affineFrameSwap : TwoCoordinateState →ₗ[F2] TwoCoordinateState where
  toFun state := (state.2, state.1)
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro scalar x
    rfl

/-- The first coordinate as a linear observer. -/
def affineFrameFirst : TwoCoordinateState →ₗ[F2] F2 where
  toFun := Prod.fst
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro scalar x
    rfl

/-- The second coordinate as a linear observer. -/
def affineFrameSecond : TwoCoordinateState →ₗ[F2] F2 where
  toFun := Prod.snd
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro scalar x
    rfl

/--
The source swaps its coordinates at every step, while the observer frame
alternates between the first and second coordinate. At the true phase an
affine offset is added to the first source coordinate.
-/
def rotatingAffineObserver :
    TimeVaryingAffineObserverSystem F2 TwoCoordinateState Unit Bool where
  next := fun phase => !phase
  linearPart := fun _ => affineFrameSwap
  bias := fun phase => if phase then (1, 0) else (0, 0)
  observe := fun phase _ =>
    if phase then affineFrameSecond else affineFrameFirst

/--
When the current phase is false, the source swap and the next observer frame
preserve the currently observed coordinate exactly.
-/
theorem falsePhase_observationPreserved (state : TwoCoordinateState) :
    rotatingAffineObserver.observe true ()
        (rotatingAffineObserver.sourceStep false state) =
      rotatingAffineObserver.observe false () state := by
  simp [rotatingAffineObserver, sourceStep, affineFrameSwap,
    affineFrameFirst, affineFrameSecond]

/--
When the current phase is true, the changing affine source adds one to the
coordinate read by the next observer frame.
-/
theorem truePhase_observationHasOffset (state : TwoCoordinateState) :
    rotatingAffineObserver.observe false ()
        (rotatingAffineObserver.sourceStep true state) =
      rotatingAffineObserver.observe true () state + 1 := by
  simp [rotatingAffineObserver, sourceStep, affineFrameSwap,
    affineFrameFirst, affineFrameSecond]

/--
Despite the moving frame and affine offset, the feature-code transition
commutes exactly with the source transition at every phase.
-/
theorem rotatingAffine_featureTransition_exact
    (phase : Bool) (state : TwoCoordinateState) :
    rotatingAffineObserver.project (!phase)
        (rotatingAffineObserver.sourceStep phase state) =
      rotatingAffineObserver.quotientAction phase
        (rotatingAffineObserver.project phase state) :=
  rotatingAffineObserver.project_sourceStep phase state

/--
A row observed in the next frame pulls back to the next-horizon row in the
current frame. This is the algebraic mechanism behind the moving-frame
future-observability recursion.
-/
theorem rotatingAffine_futureRowShift
    (phase : Bool) (horizon : Nat) :
    rotatingAffineObserver.covectorPullback phase
        (rotatingAffineObserver.futureRow horizon (!phase) ()) =
      rotatingAffineObserver.futureRow (horizon + 1) phase () :=
  rotatingAffineObserver.covectorPullback_futureRow phase horizon ()

/-- Every finite-future output is recovered from the current feature code and its scheduled affine offset. -/
theorem rotatingAffine_futureOutputFactors
    (phase : Bool) (horizon : Nat) (state : TwoCoordinateState) :
    rotatingAffineObserver.observe
        (rotatingAffineObserver.futureTime horizon phase) ()
        (rotatingAffineObserver.futureState horizon phase state) =
      rotatingAffineObserver.project phase state
          ⟨rotatingAffineObserver.futureRow horizon phase (),
            rotatingAffineObserver.futureRow_mem horizon phase ()⟩ +
        rotatingAffineObserver.observe
          (rotatingAffineObserver.futureTime horizon phase) ()
          (rotatingAffineObserver.futureBias horizon phase) :=
  rotatingAffineObserver.futureObservation_factors horizon phase () state

end VLMath.Examples
