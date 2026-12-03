import VLMath.Core.RepresentationFamilyDynamics

namespace VLMath.Examples

open VLMath

/-- The source state has two Boolean coordinates. -/
def dynamicsBoolPairStructure : Structure where
  Carrier := Bool × Bool

/--
A deliberately lossy family observes only the first coordinate and forgets
the second. Unit is the one-element shard/observer index.
-/
def firstCoordinateOnlyFamily :
    RepresentationFamily dynamicsBoolPairStructure Unit where
  component := fun _ =>
    { Code := Bool
      encode := Prod.fst }

/-- A state transition that changes only the unobserved coordinate. -/
def toggleSecondCoordinate (state : dynamicsBoolPairStructure.Carrier) : dynamicsBoolPairStructure.Carrier :=
  (state.1, !state.2)

/--
Changing only the hidden coordinate preserves the family kernel, so the
transition descends to the quotient state space.
-/
theorem toggleSecondCoordinate_is_compatible :
    firstCoordinateOnlyFamily.transitionCompatible
      toggleSecondCoordinate := by
  intro left right hKernel index
  simpa [toggleSecondCoordinate, firstCoordinateOnlyFamily] using hKernel index

/-- A transition that copies the hidden coordinate into the observed one. -/
def copySecondIntoFirst (state : dynamicsBoolPairStructure.Carrier) : dynamicsBoolPairStructure.Carrier :=
  (state.2, state.2)

/--
This transition does not preserve the family kernel: two states with the
same observed first coordinate can become distinguishable.
-/
theorem copySecondIntoFirst_is_not_compatible :
    ¬ firstCoordinateOnlyFamily.transitionCompatible
      copySecondIntoFirst := by
  intro hCompatible
  have hBefore :
      firstCoordinateOnlyFamily.indistinguishable
        (false, false) (false, true) := by
    intro index
    cases index
    rfl
  have hAfter := hCompatible (false, false) (false, true) hBefore
  have hContradiction : false = true := hAfter ()
  cases hContradiction

/-- The hidden-coordinate toggle has a well-defined quotient transition. -/
theorem toggleSecondCoordinate_descends :
    ∃ quotientStep :
        firstCoordinateOnlyFamily.sourceQuotient →
          firstCoordinateOnlyFamily.sourceQuotient,
      ∀ source,
        quotientStep
          (Quotient.mk firstCoordinateOnlyFamily.setoid source) =
        Quotient.mk firstCoordinateOnlyFamily.setoid
          (toggleSecondCoordinate source) :=
  (firstCoordinateOnlyFamily.transition_descends_iff
    toggleSecondCoordinate).2
    toggleSecondCoordinate_is_compatible

/--
The transition that copies the hidden bit cannot be implemented on this
quotient: it would require recovering information the representation erased.
-/
theorem copySecondIntoFirst_does_not_descend :
    ¬ ∃ quotientStep :
        firstCoordinateOnlyFamily.sourceQuotient →
          firstCoordinateOnlyFamily.sourceQuotient,
      ∀ source,
        quotientStep
          (Quotient.mk firstCoordinateOnlyFamily.setoid source) =
        Quotient.mk firstCoordinateOnlyFamily.setoid
          (copySecondIntoFirst source) := by
  intro hDescends
  exact copySecondIntoFirst_is_not_compatible
    ((firstCoordinateOnlyFamily.transition_descends_iff
      copySecondIntoFirst).1 hDescends)

/-- The property of having first coordinate true is visible to the family. -/
def firstCoordinateIsTrue (state : dynamicsBoolPairStructure.Carrier) : Prop :=
  state.1 = true

/-- This source predicate is constant on every first-coordinate kernel class. -/
theorem firstCoordinateIsTrue_is_compatible :
    firstCoordinateOnlyFamily.predicateCompatible
      firstCoordinateIsTrue := by
  intro left right hKernel
  have hFirst : left.1 = right.1 := by
    simpa [firstCoordinateOnlyFamily] using hKernel ()
  constructor <;> intro h <;> simpa [firstCoordinateIsTrue, hFirst] using h

/-- The predicate is therefore a well-defined property of quotient states. -/
def firstCoordinateQuotientPredicate :
    firstCoordinateOnlyFamily.sourceQuotient → Prop :=
  firstCoordinateOnlyFamily.quotientPredicate
    firstCoordinateIsTrue firstCoordinateIsTrue_is_compatible

/-- The quotient predicate agrees with the observed source property. -/
theorem firstCoordinateQuotientPredicate_correct
    (source : dynamicsBoolPairStructure.Carrier) :
    firstCoordinateQuotientPredicate
      (Quotient.mk firstCoordinateOnlyFamily.setoid source) ↔
        firstCoordinateIsTrue source := by
  change
    firstCoordinateOnlyFamily.quotientPredicate
      firstCoordinateIsTrue firstCoordinateIsTrue_is_compatible
      (Quotient.mk firstCoordinateOnlyFamily.setoid source) ↔
    firstCoordinateIsTrue source
  exact Iff.of_eq (firstCoordinateOnlyFamily.quotientPredicate_mk
    firstCoordinateIsTrue firstCoordinateIsTrue_is_compatible source)

/--
The visible first-coordinate property remains invariant under the induced
quotient dynamics that toggles only the hidden coordinate.
-/
theorem firstCoordinateQuotientPredicate_is_transition_invariant :
    ∀ quotientState,
      firstCoordinateOnlyFamily.quotientPredicate
          firstCoordinateIsTrue firstCoordinateIsTrue_is_compatible
          (firstCoordinateOnlyFamily.quotientTransition
            toggleSecondCoordinate toggleSecondCoordinate_is_compatible
            quotientState) ↔
        firstCoordinateOnlyFamily.quotientPredicate
          firstCoordinateIsTrue firstCoordinateIsTrue_is_compatible
          quotientState :=
  firstCoordinateOnlyFamily.quotientPredicate_invariant_under_transition
    toggleSecondCoordinate
    toggleSecondCoordinate_is_compatible
    firstCoordinateIsTrue
    firstCoordinateIsTrue_is_compatible
    (by
      intro source
      rfl)

end VLMath.Examples
