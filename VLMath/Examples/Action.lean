import VLMath.Core.Action
import VLMath.Examples.Prediction

namespace VLMath.Examples

open VLMath

/-- An action is valid only when it exactly matches the hidden Boolean state. -/
def exactBooleanActionTask : ActionTask boolDomain where
  Action := Bool
  valid := fun state action => action = state

/-- The identity observer can select the action matching the observed state. -/
def identityBoolSafePolicy :
    Observer.Policy identityBoolObserver exactBooleanActionTask where
  choose := fun observed => observed.val

theorem identityBoolObserver_has_safe_policy :
    Observer.hasSafePolicy identityBoolObserver exactBooleanActionTask := by
  refine ⟨identityBoolSafePolicy, ?_⟩
  intro state
  rfl

/--
The unit observer merges true and false. Since no Boolean action is valid for
both states, no policy using this view can be safe everywhere.
-/
theorem unitObserver_has_no_safe_exact_policy :
    ¬ Observer.hasSafePolicy unitObserver exactBooleanActionTask := by
  apply Observer.not_hasSafePolicy_of_no_common_action
    unitObserver exactBooleanActionTask
    (x := true) (y := false) rfl
  intro conflict
  rcases conflict with ⟨action, hTrue, hFalse⟩
  cases hTrue
  cases hFalse

/--
A lossy observer can still be action-sufficient for a task with a shared safe
fallback. The policy need not reconstruct the hidden state to act safely.
-/
def sharedFallbackTask : ActionTask boolDomain where
  Action := Bool
  valid := fun state action => action = false ∨ action = state

def sharedFallbackPolicy :
    Observer.Policy unitObserver sharedFallbackTask where
  choose := fun _ => false

theorem unitObserver_can_select_shared_safe_fallback :
    Observer.hasSafePolicy unitObserver sharedFallbackTask := by
  refine ⟨sharedFallbackPolicy, ?_⟩
  intro state
  change false = false ∨ false = state
  exact Or.inl rfl

end VLMath.Examples
