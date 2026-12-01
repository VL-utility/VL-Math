import VLMath.Core.ObserverRefinement
import VLMath.Examples.Action

namespace VLMath.Examples

open VLMath

/--
The identity Boolean observer refines the unit observer: the unit view can
be reconstructed from every identity view by the unique map to Unit.
-/
def identityRefinesUnit :
    Observer.Refinement identityBoolObserver unitObserver where
  mapView := fun _ => ()
  preserves := by
    intro code
    rfl

/-- Adding observer distinctions never destroys an existing prediction. -/
theorem identity_inherits_unit_prediction :
    Observer.predicts unitObserver booleanIdentityTask →
      Observer.predicts identityBoolObserver booleanIdentityTask :=
  identityRefinesUnit.predicts_preserved booleanIdentityTask

/--
For the Boolean identity task, the refined observer succeeds while the
coarse observer fails. This is a strict improvement, not merely monotonicity.
-/
theorem identity_is_strictly_more_predictive_than_unit :
    Observer.predicts identityBoolObserver booleanIdentityTask ∧
      ¬ Observer.predicts unitObserver booleanIdentityTask := by
  exact ⟨identityBoolObserver_can_predict,
    unitObserver_cannot_predict_boolean_identity⟩

/-- Existing safe fallbacks survive the same observer refinement. -/
theorem identity_inherits_unit_safe_fallback :
    Observer.hasSafePolicy unitObserver sharedFallbackTask →
      Observer.hasSafePolicy identityBoolObserver sharedFallbackTask :=
  identityRefinesUnit.safePolicy_preserved sharedFallbackTask

/--
The fine observer can safely use the policy lifted from the lossy unit
observer without reconstructing any distinctions that policy does not need.
-/
theorem identity_can_use_lifted_fallback :
    Observer.hasSafePolicy identityBoolObserver sharedFallbackTask :=
  identity_inherits_unit_safe_fallback
    unitObserver_can_select_shared_safe_fallback

end VLMath.Examples
