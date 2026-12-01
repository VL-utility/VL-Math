import VLMath.Core.Observer

universe u v w z

namespace VLMath

/--
A deterministic prediction task on a source domain.

The task specifies the answer that is correct for each source object. It is
independent of any particular representation, observer, or predictor.
-/
structure PredictionTask (S : Structure.{u}) where
  Answer : Type z
  target : S.Carrier → Answer

namespace Observer

variable {S : Structure.{u}} {R : Representation S}

/--
The subtype of observer views that are actually produced by source objects.

Restricting predictors to this range avoids arbitrary assumptions about
unobserved values in the observer's codomain.
-/
def ObservedView (O : Observer R) : Type w :=
  { value : O.View // ∃ x : S.Carrier, O.view x = value }

/-- The observed view associated with a particular source object. -/
def observedView (O : Observer R) (x : S.Carrier) : O.ObservedView :=
  ⟨O.view x, ⟨x, rfl⟩⟩

/--
A predictor reads only an actually observed view and returns an answer for
the task. It does not receive the underlying source object.
-/
structure Predictor (O : Observer R) (task : PredictionTask S) where
  predict : O.ObservedView → task.Answer

namespace Predictor

variable {O : Observer R} {task : PredictionTask S}

/-- The predictor returns the task's correct answer at this source object. -/
def correctAt (P : Predictor O task) (x : S.Carrier) : Prop :=
  P.predict (O.observedView x) = task.target x

/--
Epistemic error at a source object: this particular predictor's answer
differs from the task's specified target.
-/
def epistemicErrorAt (P : Predictor O task) (x : S.Carrier) : Prop :=
  P.predict (O.observedView x) ≠ task.target x

end Predictor

/--
The observer is adequate for a task when at least one predictor can answer
correctly at every source object using only the observed view.
-/
def predicts (O : Observer R) (task : PredictionTask S) : Prop :=
  ∃ P : Predictor O task, ∀ x, P.correctAt x

/--
A task is constant on the observer's fibers when objects with equal views
always have equal target answers.
-/
def fiberConsistent (O : Observer R) (task : PredictionTask S) : Prop :=
  ∀ x y, O.view x = O.view y → task.target x = task.target y

/--
Exact observer-relative prediction criterion.

A perfect predictor exists on the actually observed views if and only if the
task's target is constant on every fiber of the combined representation and
observation map.
-/
theorem predicts_iff_fiber_consistent
    (O : Observer R) (task : PredictionTask S) :
    predicts O task ↔ fiberConsistent O task := by
  constructor
  · rintro ⟨P, hP⟩ x y hView
    have hObserved : O.observedView x = O.observedView y := by
      apply Subtype.ext
      exact hView
    calc
      task.target x = P.predict (O.observedView x) := (hP x).symm
      _ = P.predict (O.observedView y) := congrArg P.predict hObserved
      _ = task.target y := hP y
  · intro hConsistent
    classical
    refine ⟨⟨fun view => task.target (Classical.choose view.property)⟩, ?_⟩
    intro x
    change
      task.target
        (Classical.choose
          (show ∃ y : S.Carrier, O.view y = O.view x from ⟨x, rfl⟩)) =
        task.target x
    exact hConsistent _ _ (Classical.choose_spec
      (show ∃ y : S.Carrier, O.view y = O.view x from ⟨x, rfl⟩))

/--
A single fiber collision with different target answers is a proof that no
predictor using the current observer view can solve the task everywhere.
-/
theorem not_predicts_of_fiber_conflict
    (O : Observer R) (task : PredictionTask S)
    {x y : S.Carrier}
    (hView : O.view x = O.view y)
    (hTarget : task.target x ≠ task.target y) :
    ¬ predicts O task := by
  intro hPredicts
  exact hTarget
    ((predicts_iff_fiber_consistent O task).mp hPredicts x y hView)

end Observer
end VLMath
