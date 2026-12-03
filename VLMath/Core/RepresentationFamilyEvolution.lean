import VLMath.Core.RepresentationFamily

universe u v wIndex wTime

namespace VLMath

/--
A non-autonomous evolution whose information boundary may change at every
time step.

The source carrier is fixed, but the indexed representation family may vary
with time. The transition at time t maps source states into the next source
states, while `next` identifies the time at which the resulting state is
observed.
-/
structure RepresentationFamilyEvolution
    (S : Structure.{u}) (Index : Type wIndex) (Time : Type wTime) where
  family : Time → RepresentationFamily.{u, v, wIndex} S Index
  next : Time → Time
  step : Time → S.Carrier → S.Carrier

namespace RepresentationFamilyEvolution

variable {S : Structure.{u}} {Index : Type wIndex} {Time : Type wTime}
variable (E : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)

/--
The transition is kernel-compatible at time t when states identified by the
current representation family remain identified by the family at the next
time. This is the exact information-flow condition for quotient execution.
-/
def kernelCompatible (time : Time) : Prop :=
  ∀ x y,
    (E.family time).indistinguishable x y →
      (E.family (E.next time)).indistinguishable
        (E.step time x) (E.step time y)

/--
The transition induced between the two time-indexed information quotients.
The source and target quotient types may encode different partitions of the
same underlying carrier.
-/
def quotientStep
    (time : Time)
    (compatible : E.kernelCompatible time) :
    (E.family time).sourceQuotient →
      (E.family (E.next time)).sourceQuotient :=
  Quotient.lift
    (fun source =>
      Quotient.mk (E.family (E.next time)).setoid (E.step time source))
    (by
      intro x y hxy
      exact Quotient.sound (compatible x y hxy))

/-- The induced quotient transition commutes with the source quotient map. -/
theorem quotientStep_mk
    (time : Time)
    (compatible : E.kernelCompatible time)
    (source : S.Carrier) :
    E.quotientStep time compatible
        (Quotient.mk (E.family time).setoid source) =
      Quotient.mk (E.family (E.next time)).setoid (E.step time source) := by
  rfl

/--
The induced transition is unique among maps that commute with the quotient
constructors at the current and next times.
-/
theorem quotientStep_unique
    (time : Time)
    (compatible : E.kernelCompatible time)
    (candidate :
      (E.family time).sourceQuotient →
        (E.family (E.next time)).sourceQuotient)
    (candidate_commutes :
      ∀ source,
        candidate (Quotient.mk (E.family time).setoid source) =
          Quotient.mk (E.family (E.next time)).setoid (E.step time source)) :
    candidate = E.quotientStep time compatible := by
  funext quotientState
  induction quotientState using Quotient.inductionOn with
  | _ source =>
      rw [candidate_commutes source,
        E.quotientStep_mk time compatible source]

/--
A source transition descends between the time-indexed information quotients
if and only if it preserves the changing representation-family kernel.
This is the non-autonomous counterpart of the fixed-family criterion.
-/
theorem transition_descends_iff
    (time : Time) :
    (∃ quotientStep :
        (E.family time).sourceQuotient →
          (E.family (E.next time)).sourceQuotient,
      ∀ source,
        quotientStep (Quotient.mk (E.family time).setoid source) =
          Quotient.mk (E.family (E.next time)).setoid (E.step time source)) ↔
      E.kernelCompatible time := by
  constructor
  · rintro ⟨quotientStep, hCommutes⟩ x y hKernel
    have hClasses :
        Quotient.mk (E.family time).setoid x =
          Quotient.mk (E.family time).setoid y :=
      Quotient.sound hKernel
    have hAfterStep := congrArg quotientStep hClasses
    rw [hCommutes x, hCommutes y] at hAfterStep
    exact Quotient.exact hAfterStep
  · intro compatible
    exact
      ⟨ E.quotientStep time compatible
      , E.quotientStep_mk time compatible ⟩

/--
A time-indexed source predicate is compatible with the representation
family at time t when it is constant on every information class at t.
-/
def predicateCompatible
    (time : Time)
    (predicate : Time → S.Carrier → Prop) : Prop :=
  ∀ x y,
    (E.family time).indistinguishable x y →
      (predicate time x ↔ predicate time y)

/--
Descend a compatible time-indexed predicate to the corresponding quotient.
-/
def quotientPredicate
    (time : Time)
    (predicate : Time → S.Carrier → Prop)
    (compatible : E.predicateCompatible time predicate) :
    (E.family time).sourceQuotient → Prop :=
  Quotient.lift
    (fun source => predicate time source)
    (by
      intro x y hxy
      exact propext (compatible x y hxy))

/-- The quotient predicate agrees with the source predicate on representatives. -/
theorem quotientPredicate_mk
    (time : Time)
    (predicate : Time → S.Carrier → Prop)
    (compatible : E.predicateCompatible time predicate)
    (source : S.Carrier) :
    E.quotientPredicate time predicate compatible
        (Quotient.mk (E.family time).setoid source) =
      predicate time source := by
  rfl

 /--
A source predicate factors through the time-t information quotient if and only
if it is constant on every representation-family kernel class at that time.
-/
theorem predicate_factors_iff_compatible
    (time : Time)
    (predicate : Time → S.Carrier → Prop) :
    (∃ quotientPredicate :
        (E.family time).sourceQuotient → Prop,
      ∀ source,
        (quotientPredicate (Quotient.mk (E.family time).setoid source) ↔
          predicate time source)) ↔
      E.predicateCompatible time predicate := by
  constructor
  · rintro ⟨quotientPredicate, hFactors⟩ x y hKernel
    have hClasses :
        Quotient.mk (E.family time).setoid x =
          Quotient.mk (E.family time).setoid y :=
      Quotient.sound hKernel
    calc
      predicate time x ↔
          quotientPredicate (Quotient.mk (E.family time).setoid x) :=
        (hFactors x).symm
      _ ↔ quotientPredicate (Quotient.mk (E.family time).setoid y) := by
        rw [hClasses]
      _ ↔ predicate time y := hFactors y
  · intro compatible
    refine ⟨E.quotientPredicate time predicate compatible, ?_⟩
    intro source
    rw [E.quotientPredicate_mk time predicate compatible source]

/--
A source-level predicate invariant under one step induces an invariant
predicate across the corresponding quotient transition, provided it is
representable at both times and the transition descends.
-/
theorem quotientPredicate_invariant_under_step
    (time : Time)
    (predicate : Time → S.Carrier → Prop)
    (stepCompatible : E.kernelCompatible time)
    (currentCompatible : E.predicateCompatible time predicate)
    (nextCompatible : E.predicateCompatible (E.next time) predicate)
    (sourceInvariant :
      ∀ source,
        predicate (E.next time) (E.step time source) ↔
          predicate time source) :
    ∀ quotientState,
      E.quotientPredicate (E.next time) predicate nextCompatible
          (E.quotientStep time stepCompatible quotientState) ↔
        E.quotientPredicate time predicate currentCompatible quotientState := by
  intro quotientState
  induction quotientState using Quotient.inductionOn with
  | _ source =>
      rw [ E.quotientStep_mk time stepCompatible source
         , E.quotientPredicate_mk (E.next time) predicate nextCompatible
              (E.step time source)
         , E.quotientPredicate_mk time predicate currentCompatible source ]
      exact sourceInvariant source

end RepresentationFamilyEvolution
end VLMath
