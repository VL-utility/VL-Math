import VLMath.Core.RepresentationFamily
import VLMath.Core.RepresentationObserverBridge

namespace VLMath.Examples

open VLMath

/-- The source domain used to demonstrate complementary partial representations. -/
def boolPairStructure : Structure where
  Carrier := Bool × Bool

/-- The first component retains only the first Boolean coordinate. -/
def boolPairFirstRepresentation : Representation boolPairStructure where
  Code := Bool
  encode := Prod.fst

/-- The second component retains only the second Boolean coordinate. -/
def boolPairSecondRepresentation : Representation boolPairStructure where
  Code := Bool
  encode := Prod.snd

/--
Two individually lossy representations of the same source, indexed by the
coordinate that each preserves.
-/
def boolPairRepresentationFamily :
    RepresentationFamily boolPairStructure Bool where
  component := fun
    | false => boolPairFirstRepresentation
    | true => boolPairSecondRepresentation

/-- The first projection is not faithful: changing the second bit is invisible. -/
theorem boolPair_first_component_is_lossy :
    ¬ (boolPairRepresentationFamily.component false).faithful := by
  intro hFaithful
  have hCodesEqual :
      (boolPairRepresentationFamily.component false).encode (false, false) =
      (boolPairRepresentationFamily.component false).encode (false, true) := rfl
  have hStatesEqual : (false, false) = (false, true) :=
    hFaithful hCodesEqual
  cases hStatesEqual

/-- The second projection is not faithful: changing the first bit is invisible. -/
theorem boolPair_second_component_is_lossy :
    ¬ (boolPairRepresentationFamily.component true).faithful := by
  intro hFaithful
  have hCodesEqual :
      (boolPairRepresentationFamily.component true).encode (false, false) =
      (boolPairRepresentationFamily.component true).encode (true, false) := rfl
  have hStatesEqual : (false, false) = (true, false) :=
    hFaithful hCodesEqual
  cases hStatesEqual

/--
The pair of partial codes is faithful even though neither coordinate
representation is faithful on its own.
-/
theorem boolPair_family_product_is_faithful :
    boolPairRepresentationFamily.product.faithful := by
  apply
    (RepresentationFamily.product_faithful_iff_jointly_faithful
      boolPairRepresentationFamily).2
  intro left right hComponents
  exact Prod.ext (hComponents false) (hComponents true)

/--
Every pair of distinct Boolean-pair states differs in at least one component
code, as characterized by the indexed-family theorem.
-/
theorem boolPair_family_distinguishes_distinct_pairs :
    ∀ left right, left ≠ right →
      ∃ index,
        (boolPairRepresentationFamily.component index).encode left ≠
          (boolPairRepresentationFamily.component index).encode right :=
  (RepresentationFamily.product_faithful_iff_pairwise_distinguished
    boolPairRepresentationFamily).1
    boolPair_family_product_is_faithful


/--
The two-coordinate family distinguishes every Boolean pair. Its joint kernel
therefore coincides with ordinary equality on the source.
-/
theorem boolPair_family_kernel_iff_source_equality
    (left right : Bool × Bool) :
    boolPairRepresentationFamily.indistinguishable left right ↔
      left = right := by
  constructor
  · intro h
    exact Prod.ext (h false) (h true)
  · intro h
    cases h
    intro index
    rfl

/--
The canonical quotient by the Boolean-pair family's kernel has an injective
joint code, as guaranteed for every representation family.
-/
theorem boolPair_quotient_code_is_injective :
    Function.Injective boolPairRepresentationFamily.quotientEncode :=
  boolPairRepresentationFamily.quotientEncode_injective


/-- A task asking for the first coordinate of a Boolean-pair source. -/
def boolPairFirstCoordinateTask : PredictionTask boolPairStructure where
  Answer := Bool
  target := Prod.fst

/--
The representation-family prediction criterion reuses the observer algebra:
the joint observer predicts every target constant on the family kernel.
-/
theorem boolPair_first_coordinate_is_predictable :
    Observer.predicts
      boolPairRepresentationFamily.observerProduct
      boolPairFirstCoordinateTask := by
  apply (boolPairRepresentationFamily.predicts_iff_fiberConsistent
    boolPairFirstCoordinateTask).2
  intro left right hKernel
  have hEqual := (boolPair_family_kernel_iff_source_equality left right).1 hKernel
  cases hEqual
  rfl

/--
The predictor's target descends to the canonical family quotient, with the
same result on every representative.
-/
theorem boolPair_quotient_predictor_correct (source : Bool × Bool) :
    boolPairRepresentationFamily.quotientPredictor
      boolPairFirstCoordinateTask
      (by
        intro left right hKernel
        have hEqual :=
          (boolPair_family_kernel_iff_source_equality left right).1 hKernel
        cases hEqual
        rfl)
      (Quotient.mk boolPairRepresentationFamily.setoid source) =
        source.1 := by
  exact boolPairRepresentationFamily.quotientPredictor_correct
    boolPairFirstCoordinateTask
    (by
      intro left right hKernel
      have hEqual :=
        (boolPair_family_kernel_iff_source_equality left right).1 hKernel
      cases hEqual
      rfl)
    source


/-- The action is valid exactly when it equals the source's first coordinate. -/
def boolPairFirstCoordinateActionTask : ActionTask boolPairStructure where
  Action := Bool
  valid := fun source action => action = source.1

/--
A safe policy can be selected from the joint representation observer exactly
because all states in a family-kernel class agree on the first coordinate.
-/
theorem boolPair_first_coordinate_action_is_safe :
    Observer.hasSafePolicy
      boolPairRepresentationFamily.observerProduct
      boolPairFirstCoordinateActionTask := by
  apply (boolPairRepresentationFamily.hasSafePolicy_iff_fiberActionSufficient
    boolPairFirstCoordinateActionTask).2
  intro source
  refine ⟨source.1, ?_⟩
  intro other hKernel
  have hEqual :=
    (boolPair_family_kernel_iff_source_equality other source).1 hKernel
  cases hEqual
  rfl

end VLMath.Examples
