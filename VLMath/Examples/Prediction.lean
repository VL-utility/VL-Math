import VLMath.Core.Prediction
import VLMath.Examples.Finite

namespace VLMath.Examples

open VLMath

/-- A fully distinguishing observer of the identity Boolean representation. -/
def identityBoolObserver : Observer identityBool where
  View := Bool
  observe := id

/-- A task whose required answer is the underlying Boolean value. -/
def booleanIdentityTask : PredictionTask boolDomain where
  Answer := Bool
  target := id

/-- The obvious predictor succeeds when the observer preserves both values. -/
def identityBoolPredictor :
    Observer.Predictor identityBoolObserver booleanIdentityTask where
  predict := fun observed => observed.val

/-- A perfect predictor exists for the identity observer and this task. -/
theorem identityBoolObserver_can_predict :
    Observer.predicts identityBoolObserver booleanIdentityTask := by
  refine ⟨identityBoolPredictor, ?_⟩
  intro value
  rfl

/--
This predictor is wrong at true even though the observer is fully adequate.
The failure is in the chosen predictor, not in the available representation.
-/
def alwaysFalsePredictor :
    Observer.Predictor identityBoolObserver booleanIdentityTask where
  predict := fun _ => false

theorem alwaysFalsePredictor_has_epistemic_error :
    Observer.Predictor.epistemicErrorAt alwaysFalsePredictor true := by
  change false ≠ true
  decide

/--
The observer-level collapse loses the distinction even though the underlying
identity representation still retains it.
-/
theorem unitObserver_cannot_predict_boolean_identity :
    ¬ Observer.predicts unitObserver booleanIdentityTask := by
  exact Observer.not_predicts_of_fiber_conflict
    unitObserver booleanIdentityTask
    (x := true) (y := false) rfl (by
      change true ≠ false
      decide)

/--
The constant representation erases the distinction before observation.
No downstream observer can recover it, and no predictor can solve this task.
-/
def constantCodeObserver : Observer constantBool where
  View := Unit
  observe := id

theorem constantRepresentation_cannot_predict_boolean_identity :
    ¬ Observer.predicts constantCodeObserver booleanIdentityTask := by
  exact Observer.not_predicts_of_fiber_conflict
    constantCodeObserver booleanIdentityTask
    (x := true) (y := false) rfl (by
      change true ≠ false
      decide)

end VLMath.Examples
