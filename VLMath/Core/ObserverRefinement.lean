import VLMath.Core.Action

universe u v wFine wCoarse z

namespace VLMath

/--
An observer refinement maps the finer observer's view to the coarser
observer's view and commutes with the representation code.

Thus every distinction visible to the coarse observer is recoverable from
the fine observer's view. The fine observer may retain additional
distinctions; the map need not be injective.
-/
structure Observer.Refinement
    {S : Structure.{u}} {R : Representation S}
    (Fine : Observer R) (Coarse : Observer R) where
  mapView : Fine.View → Coarse.View
  preserves : ∀ code : R.Code,
    Coarse.observe code = mapView (Fine.observe code)

namespace Observer.Refinement

variable {S : Structure.{u}} {R : Representation S}
variable {Fine Coarse : Observer R}

/--
Map an actually observed fine view to the corresponding actually observed
coarse view. The source witness is carried through the subtype; no choice
principle is required.
-/
def mapObserved
    (refinement : Observer.Refinement Fine Coarse)
    (fineView : Fine.ObservedView) :
    Coarse.ObservedView :=
  ⟨refinement.mapView fineView.val, by
    rcases fineView.property with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change Coarse.observe (R.encode x) = refinement.mapView fineView.val
    change Fine.observe (R.encode x) = fineView.val at hx
    rw [← hx]
    exact refinement.preserves (R.encode x)⟩

/-- The mapped fine view of a source object is its coarse view. -/
theorem mapObserved_observedView
    (refinement : Observer.Refinement Fine Coarse)
    (x : S.Carrier) :
    refinement.mapObserved (Fine.observedView x) =
      Coarse.observedView x := by
  apply Subtype.ext
  change refinement.mapView (Fine.view x) = Coarse.view x
  exact (refinement.preserves (R.encode x)).symm

/--
Indistinguishability for a fine observer implies indistinguishability for
the coarse observer. Refinement therefore reverses the inclusion of
observation kernels.
-/
theorem coarse_indistinguishable_of_fine
    (refinement : Observer.Refinement Fine Coarse)
    {x y : S.Carrier}
    (hFine : Fine.view x = Fine.view y) :
    Coarse.view x = Coarse.view y := by
  calc
    Coarse.view x = refinement.mapView (Fine.view x) :=
      refinement.preserves (R.encode x)
    _ = refinement.mapView (Fine.view y) :=
      congrArg refinement.mapView hFine
    _ = Coarse.view y :=
      (refinement.preserves (R.encode y)).symm

/--
Lift a coarse-observer predictor by first mapping the fine view down to the
coarse view. The old predictor is unchanged; it simply receives at least as
much information as before.
-/
def liftPredictor
    (refinement : Observer.Refinement Fine Coarse)
    {task : PredictionTask S}
    (predictor : Observer.Predictor Coarse task) :
    Observer.Predictor Fine task where
  predict := fun fineView => predictor.predict (refinement.mapObserved fineView)

/--
Prediction adequacy is monotone under observer refinement: every task that
admits a perfect coarse-observer predictor also admits a fine-observer
predictor.
-/
theorem predicts_preserved
    (refinement : Observer.Refinement Fine Coarse)
    (task : PredictionTask S) :
    Observer.predicts Coarse task → Observer.predicts Fine task := by
  rintro ⟨predictor, hPredictor⟩
  refine ⟨refinement.liftPredictor predictor, ?_⟩
  intro x
  change
    predictor.predict (refinement.mapObserved (Fine.observedView x)) =
      task.target x
  rw [refinement.mapObserved_observedView x]
  exact hPredictor x

/--
Lift a coarse-observer safe policy by mapping each fine view to the
corresponding coarse view before choosing an action.
-/
def liftPolicy
    (refinement : Observer.Refinement Fine Coarse)
    {task : ActionTask S}
    (policy : Observer.Policy Coarse task) :
    Observer.Policy Fine task where
  choose := fun fineView => policy.choose (refinement.mapObserved fineView)

/--
Safe-policy existence is monotone under observer refinement. Additional
view distinctions cannot remove an already available safe policy, provided
the policy class is unrestricted and the original actions remain admissible.
-/
theorem safePolicy_preserved
    (refinement : Observer.Refinement Fine Coarse)
    (task : ActionTask S) :
    Observer.hasSafePolicy Coarse task →
      Observer.hasSafePolicy Fine task := by
  rintro ⟨policy, hSafe⟩
  refine ⟨refinement.liftPolicy policy, ?_⟩
  intro x
  have hx := hSafe x
  change task.valid x
    (policy.choose (Coarse.observedView x)) at hx
  change task.valid x
    (policy.choose (refinement.mapObserved (Fine.observedView x)))
  rw [refinement.mapObserved_observedView x]
  exact hx

end Observer.Refinement
end VLMath
