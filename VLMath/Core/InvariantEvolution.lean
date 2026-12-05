import VLMath.Core.InvariantSpec
import VLMath.Core.RepresentationFamilyEvolution
import VLMath.Core.TimeVaryingFutureObserver
import VLMath.Core.InvariantObstruction

universe u v wIndex wTime

namespace VLMath

namespace RepresentationFamilyEvolution

variable {S : Structure.{u}} {Index : Type wIndex} {Time : Type wTime}
variable (E : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)

/--
A time-indexed invariant is compatible with the observer family at a time
when its value is constant on every source equivalence class induced by that
family. This is exactly the condition required for the invariant to descend
to the family's information quotient at that time.
-/
def invariantCompatible
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value) : Prop :=
  ∀ x y,
    (E.family time).indistinguishable x y →
      (invariant time).value x = (invariant time).value y

/--
The time-indexed invariant induced on the observer quotient at a given time.
The factor map is defined using the canonical representation-family quotient.
-/
def quotientInvariant
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value)
    (compatible : E.invariantCompatible time invariant) :
    InvariantSpec (E.family time).quotientStructure Value where
  value := (E.family time).factorThrough
    (invariant time).value compatible

/-- The quotient invariant agrees with the time-indexed source invariant on representatives. -/
theorem quotientInvariant_mk
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value)
    (compatible : E.invariantCompatible time invariant)
    (source : S.Carrier) :
    (E.quotientInvariant time invariant compatible).value
      (Quotient.mk (E.family time).setoid source) =
        (invariant time).value source :=
  (E.family time).factorThrough_mk
    (invariant time).value compatible source

/--
A time-indexed invariant factors through the observer quotient if and only
if it is constant on the observer's indistinguishability classes. This is the
quotient-level form of the representation-fiber criterion.
-/
theorem invariant_descends_iff_compatible
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value) :
    (∃ quotientValue : (E.family time).sourceQuotient → Value,
      ∀ source,
        quotientValue (Quotient.mk (E.family time).setoid source) =
          (invariant time).value source) ↔
      E.invariantCompatible time invariant := by
  constructor
  · rintro ⟨quotientValue, hValue⟩ x y hKernel
    have hClass :
        Quotient.mk (E.family time).setoid x =
          Quotient.mk (E.family time).setoid y :=
      Quotient.sound hKernel
    calc
      (invariant time).value x =
          quotientValue (Quotient.mk (E.family time).setoid x) :=
        (hValue x).symm
      _ = quotientValue (Quotient.mk (E.family time).setoid y) :=
        congrArg quotientValue hClass
      _ = (invariant time).value y := hValue y
  · intro compatible
    exact
      ⟨ (E.family time).factorThrough
          (invariant time).value compatible
      , (E.family time).factorThrough_mk
          (invariant time).value compatible ⟩


/--
An invariant is compatible with the future-completed observer when equal
codes at every future horizon imply equal invariant values at the initial
time. The future family may distinguish states that the present family hides.
-/
def futureInvariantCompatible
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value) : Prop :=
  ∀ x y,
    (E.futureFamily time).indistinguishable x y →
      (invariant time).value x = (invariant time).value y

/--
Future completion refines the present observer, so every invariant already
representable by the present observer also descends through the future family.
-/
theorem futureInvariantCompatible_of_presentCompatible
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value)
    (presentCompatible : E.invariantCompatible time invariant) :
    E.futureInvariantCompatible time invariant := by
  intro x y hFuture
  exact presentCompatible x y (E.future_refines_present time hFuture)

/--
An invariant descends through the future-completed quotient exactly when it
is constant on the future family's joint indistinguishability classes.
-/
theorem futureInvariant_descends_iff_compatible
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value) :
    (∃ quotientValue : (E.futureFamily time).sourceQuotient → Value,
      ∀ source,
        quotientValue
          (Quotient.mk (E.futureFamily time).setoid source) =
            (invariant time).value source) ↔
      E.futureInvariantCompatible time invariant := by
  constructor
  · rintro ⟨quotientValue, hValue⟩ x y hKernel
    have hClass :
        Quotient.mk (E.futureFamily time).setoid x =
          Quotient.mk (E.futureFamily time).setoid y :=
      Quotient.sound hKernel
    calc
      (invariant time).value x =
          quotientValue (Quotient.mk (E.futureFamily time).setoid x) :=
        (hValue x).symm
      _ = quotientValue (Quotient.mk (E.futureFamily time).setoid y) :=
        congrArg quotientValue hClass
      _ = (invariant time).value y := hValue y
  · intro compatible
    exact
      ⟨ (E.futureFamily time).factorThrough
          (invariant time).value compatible
      , (E.futureFamily time).factorThrough_mk
          (invariant time).value compatible ⟩


/--
A value invariant factors through the joint product code of the future
observer family exactly when it is constant on future-indistinguishability
classes. The product code is the concrete representation of all finite
future observations taken together.
-/
theorem futureProduct_factorsThrough_iff_compatible
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value) :
    (invariant time).FactorsThrough (E.futureFamily time).product ↔
      E.futureInvariantCompatible time invariant := by
  rw [(invariant time).factorsThrough_iff_constantOnFibers
    (E.futureFamily time).product]
  constructor
  · intro hFibers x y hFuture
    have hProduct :
        (E.futureFamily time).product.encode x =
          (E.futureFamily time).product.encode y :=
      (E.futureFamily time).product_encode_eq_iff_componentwise x y |>.2 hFuture
    exact hFibers x y hProduct
  · intro compatible x y hCode
    have hFuture :
        (E.futureFamily time).indistinguishable x y :=
      (E.futureFamily time).product_encode_eq_iff_componentwise x y |>.1 hCode
    exact compatible x y hFuture

/--
If even the complete future observation family cannot represent an
invariant, the generic representation-fiber obstruction theorem returns two
states with identical future product codes but different invariant values.
This is a concrete certificate that no future-quotient value can recover it.
-/
theorem exists_futureFiberObstruction_of_not_compatible
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value)
    (notCompatible : ¬ E.futureInvariantCompatible time invariant) :
    Nonempty
      ((invariant time).FiberObstruction (E.futureFamily time).product) :=
  (invariant time).exists_fiberObstruction_of_not_factorsThrough
    (E.futureFamily time).product (by
      intro factors
      exact notCompatible
        ((E.futureProduct_factorsThrough_iff_compatible time invariant).1
          factors))


/-- The future-quotient invariant induced by a compatible time-indexed value. -/
def futureQuotientInvariant
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value)
    (compatible : E.futureInvariantCompatible time invariant) :
    InvariantSpec (E.futureFamily time).quotientStructure Value where
  value := (E.futureFamily time).factorThrough
    (invariant time).value compatible

/-- The future-quotient invariant agrees with the source invariant on representatives. -/
theorem futureQuotientInvariant_mk
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value)
    (compatible : E.futureInvariantCompatible time invariant)
    (source : S.Carrier) :
    (E.futureQuotientInvariant time invariant compatible).value
      (Quotient.mk (E.futureFamily time).setoid source) =
        (invariant time).value source :=
  (E.futureFamily time).factorThrough_mk
    (invariant time).value compatible source


/--
If the source evolution transports the current invariant value exactly to
the next invariant value, and each time-indexed invariant is representable
by its corresponding observer family, then the induced quotient transition
preserves the quotient invariants. The quotient carriers may differ between
times, and the invariant itself may change with time.
-/
theorem quotientInvariant_preservedBy_quotientStep
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value)
    (stepCompatible : E.kernelCompatible time)
    (currentCompatible : E.invariantCompatible time invariant)
    (nextCompatible : E.invariantCompatible (E.next time) invariant)
    (sourcePreserved :
      ∀ source,
        (invariant (E.next time)).value (E.step time source) =
          (invariant time).value source) :
    ∀ quotientState,
      (E.quotientInvariant (E.next time) invariant nextCompatible).value
          (E.quotientStep time stepCompatible quotientState) =
        (E.quotientInvariant time invariant currentCompatible).value quotientState := by
  intro quotientState
  induction quotientState using Quotient.inductionOn with
  | _ source =>
      rw [E.quotientStep_mk time stepCompatible source]
      rw [E.quotientInvariant_mk (E.next time) invariant nextCompatible
        (E.step time source)]
      rw [E.quotientInvariant_mk time invariant currentCompatible source]
      exact sourcePreserved source



/--
The observer phase after n successive transitions. Unlike a fixed-time
quotient, the quotient carrier at each index may be a different type because
the representation family itself may change.
-/
def iterateTime (E : RepresentationFamilyEvolution S Index Time) (time : Time) : Nat → Time
  | 0 => time
  | n + 1 => E.next (E.iterateTime time n)

/--
Compose the induced quotient transitions over a finite horizon. The result
maps the initial observer quotient into the quotient at the n-th observer
phase, preserving the dependent change of quotient carrier at every step.
-/
def quotientIterate
    (E : RepresentationFamilyEvolution S Index Time)
    (time : Time)
    (kernelCompatible :
      ∀ n, E.kernelCompatible (E.iterateTime time n)) :
    (n : Nat) →
      (E.family time).sourceQuotient →
        (E.family (E.iterateTime time n)).sourceQuotient
  | 0 => id
  | n + 1 => fun quotientState =>
      E.quotientStep (E.iterateTime time n) (kernelCompatible n)
        (E.quotientIterate time kernelCompatible n quotientState)

/-- One more iteration is exactly the next quotient transition after the prefix. -/
theorem quotientIterate_succ
    (time : Time)
    (kernelCompatible :
      ∀ n, E.kernelCompatible (E.iterateTime time n))
    (n : Nat)
    (quotientState : (E.family time).sourceQuotient) :
    E.quotientIterate time kernelCompatible (n + 1) quotientState =
      E.quotientStep (E.iterateTime time n) (kernelCompatible n)
        (E.quotientIterate time kernelCompatible n quotientState) :=
  rfl

/--
A value-valued invariant is preserved across every finite composition of
time-varying observer quotient transitions when it is representable at each
phase and the source evolution transports its value exactly at every step.

This is the finite-horizon composition theorem: it does not require the
observer partitions or quotient carriers to remain fixed.
-/
theorem quotientIterate_preservesInvariant
    (time : Time)
    {Value : Type v}
    (invariant : Time → InvariantSpec S Value)
    (kernelCompatible :
      ∀ n, E.kernelCompatible (E.iterateTime time n))
    (invariantCompatible :
      ∀ n, E.invariantCompatible (E.iterateTime time n) invariant)
    (sourcePreserved :
      ∀ n source,
        (invariant (E.iterateTime time (n + 1))).value
            (E.step (E.iterateTime time n) source) =
          (invariant (E.iterateTime time n)).value source) :
    ∀ n quotientState,
      (E.quotientInvariant (E.iterateTime time n) invariant
          (invariantCompatible n)).value
        (E.quotientIterate time kernelCompatible n quotientState) =
      (E.quotientInvariant time invariant (invariantCompatible 0)).value
        quotientState := by
  intro n
  induction n with
  | zero =>
      intro quotientState
      rfl
  | succ n ih =>
      intro quotientState
      rw [E.quotientIterate_succ time kernelCompatible n quotientState]
      have hOne :=
        E.quotientInvariant_preservedBy_quotientStep
          (E.iterateTime time n) invariant
          (kernelCompatible n)
          (invariantCompatible n)
          (by simpa [iterateTime] using invariantCompatible (n + 1))
          (sourcePreserved n)
          (E.quotientIterate time kernelCompatible n quotientState)
      exact hOne.trans (ih quotientState)

end RepresentationFamilyEvolution
end VLMath
