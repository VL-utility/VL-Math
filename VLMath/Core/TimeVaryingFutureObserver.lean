import VLMath.Core.RepresentationFamilyEvolution

universe u v wIndex wTime

namespace VLMath

namespace RepresentationFamilyEvolution

variable {S : Structure.{u}} {Index : Type wIndex} {Time : Type wTime}
variable (E : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)

/--
The time reached after n transitions of a time-varying evolution.
The recursion follows the same next-time schedule as the source dynamics.
-/
def futureTime : Nat → Time → Time
  | 0, time => time
  | n + 1, time => futureTime n (E.next time)

/--
The source state reached after n transitions, with each transition evaluated
at its own scheduled time.
-/
def futureState : Nat → Time → S.Carrier → S.Carrier
  | 0, _time, source => source
  | n + 1, time, source =>
      futureState n (E.next time) (E.step time source)

/--
The future-completed family at an initial time t.  Coordinate (n,i) observes
the i-th representation at the n-th future time and on the n-step source
state.  Unlike a stationary future family, both the observation frame and
the source transition may change at every step.
-/
def futureFamily (time : Time) :
    RepresentationFamily.{u, v, wIndex} S (Nat × Index) where
  component := fun horizonAndIndex =>
    { Code :=
        ((E.family (E.futureTime horizonAndIndex.1 time)).component
          horizonAndIndex.2).Code
      encode := fun source =>
        ((E.family (E.futureTime horizonAndIndex.1 time)).component
          horizonAndIndex.2).encode
          (E.futureState horizonAndIndex.1 time source) }

/--
Two states are future-indistinguishable from time t exactly when every
component observer agrees after every finite number of scheduled transitions.
-/
theorem futureIndistinguishable_iff
    (time : Time) (x y : S.Carrier) :
    (E.futureFamily time).indistinguishable x y ↔
      ∀ horizon index,
        ((E.family (E.futureTime horizon time)).component index).encode
            (E.futureState horizon time x) =
          ((E.family (E.futureTime horizon time)).component index).encode
            (E.futureState horizon time y) := by
  constructor
  · intro h horizon index
    exact h (horizon, index)
  · intro h horizonAndIndex
    exact h horizonAndIndex.1 horizonAndIndex.2

/-- Future completion never discards a distinction visible at the initial time. -/
theorem future_refines_present
    (time : Time) {x y : S.Carrier}
    (h : (E.futureFamily time).indistinguishable x y) :
    (E.family time).indistinguishable x y := by
  intro index
  exact (E.futureIndistinguishable_iff time x y).1 h 0 index

/--
Package the future-completed families as another time-varying evolution.
This reuses the generic quotient transition, uniqueness, and kernel-transport
theorems without duplicating their proofs.
-/
def futureEvolution :
    RepresentationFamilyEvolution.{u, v, wIndex, wTime}
      S (Nat × Index) Time where
  family := E.futureFamily
  next := E.next
  step := E.step

/--
The future-completed kernel is compatible across the changing observation
frame: shifting the source by one transition is exactly shifting the future
observation horizon by one.
-/
theorem futureKernelCompatible (time : Time) :
    (E.futureEvolution).kernelCompatible time := by
  intro x y h
  apply (E.futureIndistinguishable_iff (E.next time)
    (E.step time x) (E.step time y)).2
  intro horizon index
  exact (E.futureIndistinguishable_iff time x y).1 h
    (horizon + 1) index

/--
The induced transition between the future quotients at t and next(t).
Its source and target quotients are allowed to be different types because
their observation schedules begin at different times.
-/
def futureQuotientStep (time : Time) :
    (E.futureFamily time).sourceQuotient →
      (E.futureFamily (E.next time)).sourceQuotient :=
  (E.futureEvolution).quotientStep time (E.futureKernelCompatible time)

/-- The future quotient transition agrees with the scheduled source step. -/
theorem futureQuotientStep_mk
    (time : Time) (source : S.Carrier) :
    E.futureQuotientStep time
        (Quotient.mk (E.futureFamily time).setoid source) =
      Quotient.mk (E.futureFamily (E.next time)).setoid
        (E.step time source) :=
  (E.futureEvolution).quotientStep_mk time
    (E.futureKernelCompatible time) source

/--
Maximality of the evolving future kernel.  Any time-indexed relation that is
contained in the present observation kernel at every time and is preserved
by each scheduled source transition is contained in the future kernel.
No equivalence-relation assumption on relation is required.
-/
theorem stable_relation_subrelation_future
    (relation : Time → S.Carrier → S.Carrier → Prop)
    (present :
      ∀ time x y, relation time x y →
        (E.family time).indistinguishable x y)
    (stable :
      ∀ time x y, relation time x y →
        relation (E.next time) (E.step time x) (E.step time y))
    {time : Time} {x y : S.Carrier}
    (hxy : relation time x y) :
    (E.futureFamily time).indistinguishable x y := by
  have orbitStable :
      ∀ horizon time x y, relation time x y →
        relation (E.futureTime horizon time)
          (E.futureState horizon time x)
          (E.futureState horizon time y) := by
    intro horizon
    induction horizon with
    | zero =>
        intro time x y h
        simpa [futureTime, futureState] using h
    | succ horizon ih =>
        intro time x y h
        exact ih (E.next time) (E.step time x) (E.step time y)
          (stable time x y h)
  apply (E.futureIndistinguishable_iff time x y).2
  intro horizon index
  exact present (E.futureTime horizon time)
    (E.futureState horizon time x) (E.futureState horizon time y)
    (orbitStable horizon time x y hxy) index

end RepresentationFamilyEvolution

end VLMath
