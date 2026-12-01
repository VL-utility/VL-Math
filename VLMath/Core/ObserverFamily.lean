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

end IndexedProduct
end Observer
end VLMath
