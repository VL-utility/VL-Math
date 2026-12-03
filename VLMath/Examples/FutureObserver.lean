import VLMath.Core.FutureObserver
import VLMath.Examples.RepresentationFamilyDynamics

namespace VLMath.Examples

open VLMath

/--
The same two states are indistinguishable to the present observer because
only their first Boolean coordinate is observed.
-/
theorem firstCoordinatePair_is_present_indistinguishable :
    firstCoordinateOnlyFamily.indistinguishable
      (false, false) (false, true) := by
  intro index
  cases index
  rfl

/--
After one application of the transition that copies the hidden coordinate
into the first coordinate, the two states become distinguishable. Therefore
they are separated by the future-observer kernel.
-/
theorem futureObserver_detects_later_relevance :
    ¬ (firstCoordinateOnlyFamily.futureFamily copySecondIntoFirst).indistinguishable
      (false, false) (false, true) := by
  intro h
  have hFuture :=
    (firstCoordinateOnlyFamily.futureIndistinguishable_iff
      copySecondIntoFirst (false, false) (false, true)).1 h
  have hAtOne := hFuture 1 ()
  change false = true at hAtOne
  cases hAtOne

/--
The two source states were merged by the current observer quotient, but the
future quotient keeps them distinct because their future observations differ.
-/
theorem futureObserver_refines_the_static_quotient :
    Quotient.mk firstCoordinateOnlyFamily.setoid (false, false) =
      Quotient.mk firstCoordinateOnlyFamily.setoid (false, true) ∧
    Quotient.mk
        (firstCoordinateOnlyFamily.futureFamily copySecondIntoFirst).setoid
        (false, false) ≠
      Quotient.mk
        (firstCoordinateOnlyFamily.futureFamily copySecondIntoFirst).setoid
        (false, true) := by
  constructor
  · exact Quotient.sound firstCoordinatePair_is_present_indistinguishable
  · intro h
    exact futureObserver_detects_later_relevance (Quotient.exact h)

/--
Even though the present observer quotient cannot represent the source
transition, the future-observer quotient always carries its induced step.
-/
def copySecondIntoFirstFutureQuotientTransition :
    (firstCoordinateOnlyFamily.futureFamily copySecondIntoFirst).sourceQuotient →
      (firstCoordinateOnlyFamily.futureFamily copySecondIntoFirst).sourceQuotient :=
  firstCoordinateOnlyFamily.futureQuotientTransition copySecondIntoFirst

/-- The induced future-quotient transition agrees with the source transition. -/
theorem copySecondIntoFirstFutureQuotientTransition_correct
    (source : dynamicsBoolPairStructure.Carrier) :
    copySecondIntoFirstFutureQuotientTransition
        (Quotient.mk
          (firstCoordinateOnlyFamily.futureFamily copySecondIntoFirst).setoid
          source) =
      Quotient.mk
        (firstCoordinateOnlyFamily.futureFamily copySecondIntoFirst).setoid
        (copySecondIntoFirst source) :=
  firstCoordinateOnlyFamily.futureQuotientTransition_mk
    copySecondIntoFirst source

/--
For a labelled transition system, the future quotient is stable under every
action. This example specializes that general result to one declared action.
-/
theorem copySecondIntoFirst_action_stable :
    (firstCoordinateOnlyFamily.actionFutureFamily
      (fun _ : Unit => copySecondIntoFirst)).transitionCompatible
        copySecondIntoFirst := by
  exact firstCoordinateOnlyFamily.actionFuture_transitionCompatible
    (fun _ : Unit => copySecondIntoFirst) ()

end VLMath.Examples
