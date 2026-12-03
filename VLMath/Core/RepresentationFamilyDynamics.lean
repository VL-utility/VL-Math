import VLMath.Core.RepresentationFamily

universe u v wIndex

namespace VLMath

namespace RepresentationFamily

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/--
A deterministic source transition is compatible with a representation family
when it preserves the family's indistinguishability relation.
-/
def transitionCompatible
    (step : S.Carrier → S.Carrier) : Prop :=
  ∀ x y, F.indistinguishable x y →
    F.indistinguishable (step x) (step y)

/--
The transition induced on the information quotient. It is defined by lifting
the source transition through the quotient constructor.
-/
def quotientTransition
    (step : S.Carrier → S.Carrier)
    (compatible : F.transitionCompatible step) :
    F.sourceQuotient → F.sourceQuotient :=
  fun quotientState =>
    quotientState.liftOn
      (fun source => Quotient.mk F.setoid (step source))
      (by
        intro x y h
        apply Quotient.sound
        exact compatible x y h)

/-- The quotient transition commutes with the canonical quotient map. -/
theorem quotientTransition_mk
    (step : S.Carrier → S.Carrier)
    (compatible : F.transitionCompatible step)
    (source : S.Carrier) :
    F.quotientTransition step compatible
        (Quotient.mk F.setoid source) =
      Quotient.mk F.setoid (step source) := by
  rfl

/--
The induced quotient transition is unique among all transitions that commute
with the quotient constructor.
-/
theorem quotientTransition_unique
    (step : S.Carrier → S.Carrier)
    (compatible : F.transitionCompatible step)
    (candidate : F.sourceQuotient → F.sourceQuotient)
    (candidate_commutes :
      ∀ source,
        candidate (Quotient.mk F.setoid source) =
          Quotient.mk F.setoid (step source)) :
    candidate = F.quotientTransition step compatible := by
  funext quotientState
  induction quotientState using Quotient.inductionOn with
  | _ source =>
    rw [candidate_commutes source,
      F.quotientTransition_mk step compatible source]

/--
A source transition descends to the information quotient exactly when it
preserves the representation-family kernel. This is the compatibility
criterion for implementing a deterministic state machine on the quotient.
-/
theorem transition_descends_iff
    (step : S.Carrier → S.Carrier) :
    (∃ quotientStep : F.sourceQuotient → F.sourceQuotient,
      ∀ source,
        quotientStep (Quotient.mk F.setoid source) =
          Quotient.mk F.setoid (step source)) ↔
      F.transitionCompatible step := by
  constructor
  · rintro ⟨quotientStep, hCommutes⟩ x y hKernel
    have hClasses : Quotient.mk F.setoid x = Quotient.mk F.setoid y :=
      Quotient.sound hKernel
    have hAfterStep :=
      congrArg quotientStep hClasses
    rw [hCommutes x, hCommutes y] at hAfterStep
    exact Quotient.exact hAfterStep
  · intro compatible
    exact
      ⟨ F.quotientTransition step compatible
      , F.quotientTransition_mk step compatible ⟩

/--
A predicate is family-invariant when it has the same truth value on every
pair of source states that the representation family cannot distinguish.
-/
def predicateCompatible
    (predicate : S.Carrier → Prop) : Prop :=
  ∀ x y, F.indistinguishable x y →
    (predicate x ↔ predicate y)

/--
Lift a family-invariant predicate to the information quotient. The predicate
is constant on quotient classes, so this definition is independent of the
chosen representative.
-/
def quotientPredicate
    (predicate : S.Carrier → Prop)
    (compatible : F.predicateCompatible predicate) :
    F.sourceQuotient → Prop :=
  fun quotientState =>
    quotientState.liftOn predicate (by
      intro x y h
      exact propext (compatible x y h))

/-- The lifted predicate agrees with the source predicate on every representative. -/
theorem quotientPredicate_mk
    (predicate : S.Carrier → Prop)
    (compatible : F.predicateCompatible predicate)
    (source : S.Carrier) :
    F.quotientPredicate predicate compatible
        (Quotient.mk F.setoid source) =
      predicate source := by
  rfl

/--
A source predicate factors through the information quotient if and only if
it is constant on every representation-family kernel class.
-/
theorem predicate_factors_iff_compatible
    (predicate : S.Carrier → Prop) :
    (∃ quotientPredicate : F.sourceQuotient → Prop,
      ∀ source,
        (quotientPredicate (Quotient.mk F.setoid source) ↔
          predicate source)) ↔
      F.predicateCompatible predicate := by
  constructor
  · rintro ⟨quotientPredicate, hFactors⟩ x y hKernel
    have hClasses : Quotient.mk F.setoid x = Quotient.mk F.setoid y :=
      Quotient.sound hKernel
    calc
      predicate x ↔ quotientPredicate (Quotient.mk F.setoid x) :=
        (hFactors x).symm
      _ ↔ quotientPredicate (Quotient.mk F.setoid y) := by
        rw [hClasses]
      _ ↔ predicate y := hFactors y
  · intro compatible
    refine ⟨F.quotientPredicate predicate compatible, ?_⟩
    intro source
    rw [F.quotientPredicate_mk predicate compatible source]

/--
If a source predicate is invariant under a compatible transition, its
quotient predicate is invariant under the induced quotient transition.
-/
theorem quotientPredicate_invariant_under_transition
    (step : S.Carrier → S.Carrier)
    (transitionCompatible : F.transitionCompatible step)
    (predicate : S.Carrier → Prop)
    (predicateCompatible : F.predicateCompatible predicate)
    (stepInvariant :
      ∀ source, predicate (step source) ↔ predicate source) :
    ∀ quotientState,
      F.quotientPredicate predicate predicateCompatible
          (F.quotientTransition step transitionCompatible quotientState) ↔
        F.quotientPredicate predicate predicateCompatible quotientState := by
  intro quotientState
  induction quotientState using Quotient.inductionOn with
  | _ source =>
    rw [ F.quotientTransition_mk step transitionCompatible source
       , F.quotientPredicate_mk predicate predicateCompatible (step source)
       , F.quotientPredicate_mk predicate predicateCompatible source ]
    exact stepInvariant source

end RepresentationFamily
end VLMath
