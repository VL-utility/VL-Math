import VLMath.Core.Action

namespace VLMath.Examples.OperationalScheduling

open VLMath

/--
A minimal scheduler world with two possible machine states.
The state is deliberately Boolean here so the example can isolate the
observer/action-sufficiency theorem.
-/
def SchedulerWorld : Structure where
  Carrier := Bool

/-- A faithful representation of the scheduler state. -/
def SchedulerEncoding : Representation SchedulerWorld where
  Code := Bool
  encode := id

/--
A coarse observer that merges both machine states into the same visible view.
It models a scheduler that cannot distinguish two operational conditions.
-/
def CollapsedObserver : Observer SchedulerEncoding where
  View := Unit
  observe := fun _ => ()

/-- An observer that exposes the machine-state distinction. -/
def StateObserver : Observer SchedulerEncoding where
  View := Bool
  observe := id

/--
The scheduler has two possible actions. In each of the two worlds, only the
action matching the world state is safe.
-/
def SchedulingTask : ActionTask SchedulerWorld where
  Action := Bool
  valid := fun state action => state = action

/--
The coarse observer cannot support a policy that is safe in both states:
both states have the same observed view, but their valid-action sets are
disjoint.
-/
theorem collapsedObserverHasNoSafePolicy :
    ¬ Observer.hasSafePolicy CollapsedObserver SchedulingTask := by
  apply Observer.not_hasSafePolicy_of_no_common_action
    CollapsedObserver SchedulingTask (x := true) (y := false)
  · rfl
  · intro hCommon
    rcases hCommon with ⟨action, hTrue, hFalse⟩
    change true = action at hTrue
    change false = action at hFalse
    cases action with
    | false => cases hTrue
    | true => cases hFalse

/--
Once the observer distinguishes the two states, each observed fiber has a
common safe action and an observation-based safe policy exists.
-/
theorem stateObserverHasSafePolicy :
    Observer.hasSafePolicy StateObserver SchedulingTask := by
  apply (Observer.hasSafePolicy_iff_fiber_action_sufficient
    StateObserver SchedulingTask).2
  intro view
  refine ⟨view.val, ?_⟩
  intro state hView
  change state = view.val
  have hValues := congrArg Subtype.val hView
  simpa [id, SchedulerWorld, Observer.observedView, Observer.view,
    StateObserver, SchedulerEncoding] using hValues

end VLMath.Examples.OperationalScheduling
