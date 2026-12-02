import VLMath.Core.RepresentationFamily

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
  have hEqual := hFaithful (false, false) (false, true) rfl
  cases hEqual

/-- The second projection is not faithful: changing the first bit is invisible. -/
theorem boolPair_second_component_is_lossy :
    ¬ (boolPairRepresentationFamily.component true).faithful := by
  intro hFaithful
  have hEqual := hFaithful (false, false) (true, false) rfl
  cases hEqual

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

end VLMath.Examples
