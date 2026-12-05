import VLMath.Core.InvariantSpec
import VLMath.Core.RepresentationFamilyEvolution

universe u v wIndex wTime

namespace VLMath

namespace RepresentationFamilyEvolution

variable {S : Structure.{u}} {Index : Type wIndex} {Time : Type wTime}
variable (E : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)

/--
An invariant is compatible with the observer family at a time when its
value is constant on every source equivalence class induced by that family.
This is exactly the condition required for the invariant to descend to the
family's information quotient.
-/
def invariantCompatible
    (time : Time)
    {Value : Type v}
    (I : InvariantSpec S Value) : Prop :=
  ∀ x y,
    (E.family time).indistinguishable x y →
      I.value x = I.value y

/--
The value-valued invariant induced on the observer quotient at a given time.
The factor map is defined using the canonical representation-family quotient.
-/
def quotientInvariant
    (time : Time)
    {Value : Type v}
    (I : InvariantSpec S Value)
    (compatible : E.invariantCompatible time I) :
    InvariantSpec (E.family time).quotientStructure Value where
  value := (E.family time).factorThrough I.value compatible

/-- The quotient invariant agrees with the source invariant on every representative. -/
theorem quotientInvariant_mk
    (time : Time)
    {Value : Type v}
    (I : InvariantSpec S Value)
    (compatible : E.invariantCompatible time I)
    (source : S.Carrier) :
    (E.quotientInvariant time I compatible).value
      (Quotient.mk (E.family time).setoid source) =
        I.value source :=
  (E.family time).factorThrough_mk I.value compatible source

/--
An invariant factors through the observer quotient if and only if it is
constant on the observer's indistinguishability classes. This is the
quotient-level form of the representation-fiber criterion.
-/
theorem invariant_descends_iff_compatible
    (time : Time)
    {Value : Type v}
    (I : InvariantSpec S Value) :
    (∃ quotientValue : (E.family time).sourceQuotient → Value,
      ∀ source,
        quotientValue (Quotient.mk (E.family time).setoid source) =
          I.value source) ↔
      E.invariantCompatible time I := by
  constructor
  · rintro ⟨quotientValue, hValue⟩ x y hKernel
    have hClass :
        Quotient.mk (E.family time).setoid x =
          Quotient.mk (E.family time).setoid y :=
      Quotient.sound hKernel
    calc
      I.value x =
          quotientValue (Quotient.mk (E.family time).setoid x) :=
        (hValue x).symm
      _ = quotientValue (Quotient.mk (E.family time).setoid y) :=
        congrArg quotientValue hClass
      _ = I.value y := hValue y
  · intro compatible
    exact
      ⟨ (E.family time).factorThrough I.value compatible
      , (E.family time).factorThrough_mk I.value compatible ⟩

/--
If the source transition preserves an invariant, and that invariant is
representable at both adjacent times, then the induced quotient transition
preserves the corresponding quotient invariant. The quotient carriers may
differ between times.
-/
theorem quotientInvariant_preservedBy_quotientStep
    (time : Time)
    {Value : Type v}
    (I : InvariantSpec S Value)
    (stepCompatible : E.kernelCompatible time)
    (currentCompatible : E.invariantCompatible time I)
    (nextCompatible : E.invariantCompatible (E.next time) I)
    (sourcePreserved :
      ∀ source, I.value (E.step time source) = I.value source) :
    ∀ quotientState,
      (E.quotientInvariant (E.next time) I nextCompatible).value
          (E.quotientStep time stepCompatible quotientState) =
        (E.quotientInvariant time I currentCompatible).value quotientState := by
  intro quotientState
  induction quotientState using Quotient.inductionOn with
  | _ source =>
      rw [E.quotientStep_mk time stepCompatible source]
      rw [E.quotientInvariant_mk (E.next time) I nextCompatible
        (E.step time source)]
      rw [E.quotientInvariant_mk time I currentCompatible source]
      exact sourcePreserved source

end RepresentationFamilyEvolution
end VLMath
