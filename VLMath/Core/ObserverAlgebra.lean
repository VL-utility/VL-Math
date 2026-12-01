import VLMath.Core.ObserverProduct

universe u v w

namespace VLMath

namespace Observer.Refinement

variable {S : Structure.{u}} {R : Representation S}

/-- Identity refinement: every observer refines itself. -/
def identity (O : Observer R) : Observer.Refinement O O where
  mapView := id
  preserves := by
    intro code
    rfl

/-- Compose a fine-to-middle and middle-to-coarse refinement. -/
def compose
    {Fine Middle Coarse : Observer R}
    (first : Observer.Refinement Fine Middle)
    (second : Observer.Refinement Middle Coarse) :
    Observer.Refinement Fine Coarse where
  mapView := fun view => second.mapView (first.mapView view)
  preserves := by
    intro code
    calc
      Coarse.observe code = second.mapView (Middle.observe code) :=
        second.preserves code
      _ = second.mapView (first.mapView (Fine.observe code)) :=
        congrArg second.mapView (first.preserves code)

/-- The refinement relation, viewed as a proposition. -/
def refines (Fine Coarse : Observer R) : Prop :=
  Nonempty (Observer.Refinement Fine Coarse)

end Observer.Refinement

/--
Two observers are equivalent up to a lossless change of view coordinates
when each refines the other.
-/
def Observer.equivalent
    {S : Structure.{u}} {R : Representation S}
    (O₁ O₂ : Observer R) : Prop :=
  Observer.Refinement.refines O₁ O₂ ∧
    Observer.Refinement.refines O₂ O₁

namespace Observer

variable {S : Structure.{u}} {R : Representation S}

/-- Refinement is reflexive. -/
theorem refines_refl (O : Observer R) :
    Observer.Refinement.refines O O :=
  ⟨Observer.Refinement.identity O⟩

/-- Refinement is transitive. -/
theorem refines_trans
    {O₁ O₂ O₃ : Observer R}
    (h₁₂ : Observer.Refinement.refines O₁ O₂)
    (h₂₃ : Observer.Refinement.refines O₂ O₃) :
    Observer.Refinement.refines O₁ O₃ := by
  rcases h₁₂ with ⟨r₁₂⟩
  rcases h₂₃ with ⟨r₂₃⟩
  exact ⟨Observer.Refinement.compose r₁₂ r₂₃⟩

/-- Observer equivalence is reflexive. -/
theorem equivalent_refl (O : Observer R) :
    Observer.equivalent O O :=
  ⟨refines_refl O, refines_refl O⟩

/-- Observer equivalence is symmetric. -/
theorem equivalent_symm
    {O₁ O₂ : Observer R}
    (h : Observer.equivalent O₁ O₂) :
    Observer.equivalent O₂ O₁ :=
  ⟨h.2, h.1⟩

/-- Observer equivalence is transitive. -/
theorem equivalent_trans
    {O₁ O₂ O₃ : Observer R}
    (h₁₂ : Observer.equivalent O₁ O₂)
    (h₂₃ : Observer.equivalent O₂ O₃) :
    Observer.equivalent O₁ O₃ :=
  ⟨refines_trans h₁₂.1 h₂₃.1, refines_trans h₂₃.2 h₁₂.2⟩

namespace Product

/--
Observer products are monotone: refining either input observer induces a
refinement of their joint product observer.
-/
def monotone
    {Fine₁ Coarse₁ Fine₂ Coarse₂ : Observer R}
    (first : Observer.Refinement Fine₁ Coarse₁)
    (second : Observer.Refinement Fine₂ Coarse₂) :
    Observer.Refinement
      (Observer.product Fine₁ Fine₂)
      (Observer.product Coarse₁ Coarse₂) where
  mapView := fun view => (first.mapView view.1, second.mapView view.2)
  preserves := by
    intro code
    exact Prod.ext (first.preserves code) (second.preserves code)

/-- Swap the coordinates of a product observer. -/
def swap (O₁ O₂ : Observer R) :
    Observer.Refinement
      (Observer.product O₁ O₂)
      (Observer.product O₂ O₁) where
  mapView := Prod.swap
  preserves := by
    intro code
    rfl

/-- Reassociate a left-nested triple product to the right. -/
def reassociateRight (O₁ O₂ O₃ : Observer R) :
    Observer.Refinement
      (Observer.product (Observer.product O₁ O₂) O₃)
      (Observer.product O₁ (Observer.product O₂ O₃)) where
  mapView := fun view => (view.1.1, (view.1.2, view.2))
  preserves := by
    intro code
    rfl

/-- Reassociate a right-nested triple product to the left. -/
def reassociateLeft (O₁ O₂ O₃ : Observer R) :
    Observer.Refinement
      (Observer.product O₁ (Observer.product O₂ O₃))
      (Observer.product (Observer.product O₁ O₂) O₃) where
  mapView := fun view => ((view.1, view.2.1), view.2.2)
  preserves := by
    intro code
    rfl

/-- Collapse the duplicate product of one observer to that observer. -/
def duplicateToSingle (O : Observer R) :
    Observer.Refinement (Observer.product O O) O where
  mapView := Prod.fst
  preserves := by
    intro code
    rfl

/-- Embed an observer into its duplicate product by the diagonal map. -/
def singleToDuplicate (O : Observer R) :
    Observer.Refinement O (Observer.product O O) where
  mapView := fun view => (view, view)
  preserves := by
    intro code
    rfl

/-- Product commutativity, up to observer equivalence. -/
theorem commutative (O₁ O₂ : Observer R) :
    Observer.equivalent
      (Observer.product O₁ O₂)
      (Observer.product O₂ O₁) :=
  ⟨⟨swap O₁ O₂⟩, ⟨swap O₂ O₁⟩⟩

/-- Product associativity, up to observer equivalence. -/
theorem associative (O₁ O₂ O₃ : Observer R) :
    Observer.equivalent
      (Observer.product (Observer.product O₁ O₂) O₃)
      (Observer.product O₁ (Observer.product O₂ O₃)) :=
  ⟨⟨reassociateRight O₁ O₂ O₃⟩,
    ⟨reassociateLeft O₁ O₂ O₃⟩⟩

/-- Product idempotence, up to observer equivalence. -/
theorem idempotent (O : Observer R) :
    Observer.equivalent (Observer.product O O) O :=
  ⟨⟨duplicateToSingle O⟩, ⟨singleToDuplicate O⟩⟩

end Product
end Observer
end VLMath
