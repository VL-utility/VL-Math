import VLMath.Core.ObserverAlgebra

universe u v wIndex

namespace VLMath

namespace Observer

variable {S : Structure.{u}} {R : Representation S}

/--
The indexed product of a family of observers over the same representation.
Its view is the dependent function of all component views, and its
observation map evaluates every component on the same representation code.
-/
def indexedProduct
    {Index : Type wIndex}
    (family : Index → Observer R) : Observer R where
  View := ∀ index, (family index).View
  observe := fun code index => (family index).observe code

namespace IndexedProduct

variable {Index : Type wIndex}
variable {family : Index → Observer R}
variable {Fine : Observer R}

/-- Project the indexed joint view onto any one component observer. -/
def projection (index : Index) :
    Observer.Refinement (Observer.indexedProduct family) (family index) where
  mapView := fun jointView => jointView index
  preserves := by
    intro code
    rfl

/--
Combine a family of factor maps from one fine observer into the indexed
product observer.
-/
def combineRefinements
    (factors : ∀ index, Observer.Refinement Fine (family index)) :
    Observer.Refinement Fine (Observer.indexedProduct family) where
  mapView := fun fineView index => (factors index).mapView fineView
  preserves := by
    intro code
    funext index
    exact (factors index).preserves code

/--
The indexed product is a universal common refinement: any observer refining
every member of the family factors into the joint observer.
-/
theorem exists_factorization
    (factors : ∀ index, Observer.Refinement Fine (family index)) :
    ∃ joint : Observer.Refinement Fine (Observer.indexedProduct family),
      ∀ index view,
        joint.mapView view index = (factors index).mapView view := by
  refine ⟨combineRefinements factors, ?_⟩
  intro index view
  rfl

/--
The factor map into an indexed product is unique once all its component
projections are fixed.
-/
theorem factorization_unique
    (factors : ∀ index, Observer.Refinement Fine (family index))
    (candidate : Observer.Refinement Fine (Observer.indexedProduct family))
    (hFactors : ∀ index view,
      candidate.mapView view index = (factors index).mapView view) :
    candidate.mapView = (combineRefinements factors).mapView := by
  funext view
  funext index
  exact hFactors index view

/--
Equal indexed joint views imply equal views for every observer in the family.
-/
theorem joint_indistinguishable_implies_each
    {x y : S.Carrier}
    (hJoint :
      (Observer.indexedProduct family).view x =
        (Observer.indexedProduct family).view y) :
    ∀ index, (family index).view x = (family index).view y := by
  intro index
  exact congrFun hJoint index

/--
Equality of indexed-product views is exactly component-wise equality across
the whole observer family.
-/
theorem view_eq_iff_component_views_eq
    {x y : S.Carrier} :
    (Observer.indexedProduct family).view x =
      (Observer.indexedProduct family).view y ↔
      ∀ index, (family index).view x = (family index).view y := by
  constructor
  · intro hJoint
    exact joint_indistinguishable_implies_each hJoint
  · intro hComponents
    funext index
    exact hComponents index

/-- A prediction target is consistent with an observer family when any two
source objects that agree in every component view have the same answer. -/
def fiberConsistent (task : PredictionTask S) : Prop :=
  ∀ x y,
    (∀ index, (family index).view x = (family index).view y) →
      task.target x = task.target y

/--
A perfect predictor from an indexed product exists exactly when the task
target is constant on states agreeing under every family member.
-/
theorem predicts_iff_fiber_consistent
    (task : PredictionTask S) :
    Observer.predicts (Observer.indexedProduct family) task ↔
      fiberConsistent (family := family) task := by
  rw [Observer.predicts_iff_fiber_consistent]
  constructor
  · intro h x y hComponents
    exact h x y ((view_eq_iff_component_views_eq (family := family) (x := x) (y := y)).2 hComponents)
  · intro h x y hJoint
    exact h x y ((view_eq_iff_component_views_eq (family := family) (x := x) (y := y)).1 hJoint)

/-- An action task is family-sufficient when every set of states agreeing
under all component observers has one action valid throughout that set. -/
def fiberActionSufficient (task : ActionTask S) : Prop :=
  ∀ x, ∃ action : task.Action,
    ∀ y,
      (∀ index, (family index).view y = (family index).view x) →
        task.valid y action

/--
A globally safe policy over an indexed observer product exists exactly when
every joint family fiber has a common valid action.
-/
theorem hasSafePolicy_iff_fiber_action_sufficient
    (task : ActionTask S) :
    Observer.hasSafePolicy (Observer.indexedProduct family) task ↔
      fiberActionSufficient (family := family) task := by
  rw [Observer.hasSafePolicy_iff_fiber_action_sufficient]
  constructor
  · intro h x
    obtain ⟨action, hAction⟩ := h ((Observer.indexedProduct family).observedView x)
    refine ⟨action, ?_⟩
    intro y hComponents
    apply hAction y
    apply Subtype.ext
    exact (view_eq_iff_component_views_eq (family := family) (x := y) (y := x)).2 hComponents
  · intro h view
    rcases view.property with ⟨x, hx⟩
    obtain ⟨action, hAction⟩ := h x
    refine ⟨action, ?_⟩
    intro y hObserved
    have hY : (Observer.indexedProduct family).view y = view.val :=
      congrArg Subtype.val hObserved
    have hJoint :
        (Observer.indexedProduct family).view y =
          (Observer.indexedProduct family).view x :=
      hY.trans hx.symm
    exact hAction y
      ((view_eq_iff_component_views_eq (family := family) (x := y) (y := x)).1 hJoint)

/-- Adequacy under any one family member is inherited by the full product. -/
theorem predicts_of_component
    (index : Index) (task : PredictionTask S) :
    Observer.predicts (family index) task →
      Observer.predicts (Observer.indexedProduct family) task :=
  Observer.Refinement.predicts_preserved
    (Observer.IndexedProduct.projection (family := family) index) task

/-- A safe policy for any one family member lifts to the full product. -/
theorem hasSafePolicy_of_component
    (index : Index) (task : ActionTask S) :
    Observer.hasSafePolicy (family index) task →
      Observer.hasSafePolicy (Observer.indexedProduct family) task :=
  Observer.Refinement.safePolicy_preserved
    (Observer.IndexedProduct.projection (family := family) index) task

end IndexedProduct
end Observer
end VLMath
