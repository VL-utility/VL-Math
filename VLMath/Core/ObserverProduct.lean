import VLMath.Core.ObserverRefinement

universe u v w₁ w₂ wFine

namespace VLMath

namespace Observer

variable {S : Structure.{u}} {R : Representation S}

/--
The product observer records both partial views of the same representation
code. Its view is a pair, and its observation map is the product of the two
component observation maps.
-/
def product (O₁ O₂ : Observer R) : Observer R where
  View := O₁.View × O₂.View
  observe := fun code => (O₁.observe code, O₂.observe code)

/-- The product observer always refines its first component. -/
def productRefinesFirst (O₁ O₂ : Observer R) :
    Observer.Refinement (product O₁ O₂) O₁ where
  mapView := Prod.fst
  preserves := by
    intro code
    rfl

/-- The product observer always refines its second component. -/
def productRefinesSecond (O₁ O₂ : Observer R) :
    Observer.Refinement (product O₁ O₂) O₂ where
  mapView := Prod.snd
  preserves := by
    intro code
    rfl

namespace Product

variable {O₁ O₂ : Observer R}
variable {Fine : Observer R}

/--
Combine two refinements from one fine observer into a refinement of the
product observer. The joint view contains exactly the two component views.
-/
def combineRefinements
    (first : Observer.Refinement Fine O₁)
    (second : Observer.Refinement Fine O₂) :
    Observer.Refinement Fine (Observer.product O₁ O₂) where
  mapView := fun view => (first.mapView view, second.mapView view)
  preserves := by
    intro code
    exact Prod.ext (first.preserves code) (second.preserves code)

/--
The product observer is the universal common refinement: any observer
refining both components maps to the product by pairing its two factor maps.
-/
theorem exists_factorization
    (first : Observer.Refinement Fine O₁)
    (second : Observer.Refinement Fine O₂) :
    ∃ joint : Observer.Refinement Fine (Observer.product O₁ O₂),
      (∀ view, (joint.mapView view).1 = first.mapView view) ∧
      (∀ view, (joint.mapView view).2 = second.mapView view) := by
  refine ⟨combineRefinements first second, ?_, ?_⟩
  · intro view
    rfl
  · intro view
    rfl

/--
The factor map into a product observer is unique once both component
projections are fixed.
-/
theorem factorization_unique
    (first : Observer.Refinement Fine O₁)
    (second : Observer.Refinement Fine O₂)
    (candidate : Observer.Refinement Fine (Observer.product O₁ O₂))
    (hFirst : ∀ view, (candidate.mapView view).1 = first.mapView view)
    (hSecond : ∀ view, (candidate.mapView view).2 = second.mapView view) :
    candidate.mapView =
      (combineRefinements first second).mapView := by
  funext view
  exact Prod.ext (hFirst view) (hSecond view)

/--
The joint observation distinguishes at least every distinction visible to
either component observer.
-/
theorem joint_indistinguishable_implies_both
    {x y : S.Carrier}
    (hJoint :
      (Observer.product O₁ O₂).view x =
        (Observer.product O₁ O₂).view y) :
    O₁.view x = O₁.view y ∧ O₂.view x = O₂.view y := by
  exact ⟨congrArg Prod.fst hJoint, congrArg Prod.snd hJoint⟩

end Product
end Observer
end VLMath
