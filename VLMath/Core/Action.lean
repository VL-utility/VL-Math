import VLMath.Core.Prediction

universe u v w z

namespace VLMath

/--
An action task assigns a set of admissible actions to each source object.

Unlike a prediction task, an action task need not specify one uniquely
correct answer. Several actions may be valid, and validity may differ
between source objects.
-/
structure ActionTask (S : Structure.{u}) where
  Action : Type z
  valid : S.Carrier → Action → Prop

namespace Observer

variable {S : Structure.{u}} {R : Representation S}

/--
A policy selects an action using only an actually observed view.

The policy is not given the hidden source object. This keeps the distinction
between observation and action selection explicit.
-/
structure Policy (O : Observer R) (task : ActionTask S) where
  choose : O.ObservedView → task.Action

namespace Policy

variable {O : Observer R} {task : ActionTask S}

/-- The policy's selected action is valid at this source object. -/
def safeAt (P : Policy O task) (x : S.Carrier) : Prop :=
  task.valid x (P.choose (O.observedView x))

end Policy

/-- Some policy is valid at every source object. -/
def hasSafePolicy (O : Observer R) (task : ActionTask S) : Prop :=
  ∃ P : Policy O task, ∀ x, P.safeAt x

/--
Every observed fiber has a common safe action when each actually realized
view admits at least one action valid for every source object producing it.
-/
def fiberActionSufficient (O : Observer R) (task : ActionTask S) : Prop :=
  ∀ view : O.ObservedView,
    ∃ action : task.Action,
      ∀ x, O.observedView x = view → task.valid x action

/--
Exact action-sufficiency criterion.

A policy based only on observation can be safe for every hidden source object
if and only if every observation fiber has a nonempty intersection of valid
actions.
-/
theorem hasSafePolicy_iff_fiber_action_sufficient
    (O : Observer R) (task : ActionTask S) :
    hasSafePolicy O task ↔ fiberActionSufficient O task := by
  constructor
  · rintro ⟨P, hSafe⟩ view
    refine ⟨P.choose view, ?_⟩
    intro x hView
    have hx := hSafe x
    change task.valid x (P.choose (O.observedView x)) at hx
    rw [hView] at hx
    exact hx
  · intro hCommon
    classical
    refine ⟨⟨fun view => Classical.choose (hCommon view)⟩, ?_⟩
    intro x
    change
      task.valid x
        (Classical.choose (hCommon (O.observedView x)))
    exact (Classical.choose_spec (hCommon (O.observedView x))) x rfl

/--
A pair of observationally indistinguishable states with no shared valid
action is a direct obstruction to every observation-based safe policy.
-/
theorem not_hasSafePolicy_of_no_common_action
    (O : Observer R) (task : ActionTask S)
    {x y : S.Carrier}
    (hView : O.view x = O.view y)
    (hNoCommon :
      ¬ ∃ action : task.Action,
        task.valid x action ∧ task.valid y action) :
    ¬ hasSafePolicy O task := by
  intro hPolicy
  obtain ⟨P, hSafe⟩ := hPolicy
  have hObserved : O.observedView x = O.observedView y := by
    apply Subtype.ext
    exact hView
  apply hNoCommon
  refine ⟨P.choose (O.observedView x), ?_, ?_⟩
  · change task.valid x (P.choose (O.observedView x))
    exact hSafe x
  · have hy := hSafe y
    change task.valid y (P.choose (O.observedView y)) at hy
    rw [← hObserved] at hy
    exact hy

end Observer
end VLMath
