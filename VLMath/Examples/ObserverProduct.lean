import VLMath.Core.ObserverProduct
import VLMath.Examples.Prediction

namespace VLMath.Examples

open VLMath

/-- A four-state source whose two coordinates can be observed separately. -/
def boolPairDomain : Structure where
  Carrier := Bool × Bool

/-- The identity representation retains the complete Boolean pair. -/
def boolPairIdentity : Representation boolPairDomain where
  Code := Bool × Bool
  encode := id

/-- The first observer sees only the first Boolean coordinate. -/
def firstCoordinateObserver : Observer boolPairIdentity where
  View := Bool
  observe := Prod.fst

/-- The second observer sees only the second Boolean coordinate. -/
def secondCoordinateObserver : Observer boolPairIdentity where
  View := Bool
  observe := Prod.snd

/-- The task asks for both hidden coordinates. -/
def boolPairIdentityTask : PredictionTask boolPairDomain where
  Answer := Bool × Bool
  target := id

/-- Neither individual coordinate is enough to predict the whole pair. -/
theorem firstCoordinate_cannot_predict_pair :
    ¬ Observer.predicts firstCoordinateObserver boolPairIdentityTask := by
  apply Observer.not_predicts_of_fiber_conflict
    firstCoordinateObserver boolPairIdentityTask
    (x := (false, false)) (y := (false, true)) rfl
  change (false, false) ≠ (false, true)
  decide

theorem secondCoordinate_cannot_predict_pair :
    ¬ Observer.predicts secondCoordinateObserver boolPairIdentityTask := by
  apply Observer.not_predicts_of_fiber_conflict
    secondCoordinateObserver boolPairIdentityTask
    (x := (false, false)) (y := (true, false)) rfl
  change (false, false) ≠ (true, false)
  decide

/-- A predictor can reconstruct the pair from the product observation. -/
def boolPairProductPredictor :
    Observer.Predictor
      (Observer.product firstCoordinateObserver secondCoordinateObserver)
      boolPairIdentityTask where
  predict := fun observed => observed.val

/--
The product observer is sufficient for the complete pair, although neither
component observer is sufficient on its own.
-/
theorem product_recovers_pair_when_neither_component_can :
    Observer.predicts
      (Observer.product firstCoordinateObserver secondCoordinateObserver)
      boolPairIdentityTask ∧
    ¬ Observer.predicts firstCoordinateObserver boolPairIdentityTask ∧
    ¬ Observer.predicts secondCoordinateObserver boolPairIdentityTask := by
  refine ⟨?_, firstCoordinate_cannot_predict_pair, secondCoordinate_cannot_predict_pair⟩
  refine ⟨boolPairProductPredictor, ?_⟩
  intro state
  rfl

/-- The product view factors to each original partial view by projection. -/
def boolPairProductRefinesFirst :
    Observer.Refinement
      (Observer.product firstCoordinateObserver secondCoordinateObserver)
      firstCoordinateObserver :=
  Observer.productRefinesFirst firstCoordinateObserver secondCoordinateObserver

def boolPairProductRefinesSecond :
    Observer.Refinement
      (Observer.product firstCoordinateObserver secondCoordinateObserver)
      secondCoordinateObserver :=
  Observer.productRefinesSecond firstCoordinateObserver secondCoordinateObserver

/-- The product observer is a strict common refinement for this task. -/
theorem product_is_strict_common_refinement :
    Observer.predicts
      (Observer.product firstCoordinateObserver secondCoordinateObserver)
      boolPairIdentityTask ∧
    (¬ Observer.predicts firstCoordinateObserver boolPairIdentityTask) ∧
    (¬ Observer.predicts secondCoordinateObserver boolPairIdentityTask) := by
  exact product_recovers_pair_when_neither_component_can

end VLMath.Examples
