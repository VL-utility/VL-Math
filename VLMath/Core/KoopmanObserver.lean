import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.ZMod.Basic

namespace VLMath

private instance instPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

/--
The Koopman pullback sends an observable on the state space to the same
observable evaluated after one system transition.
-/
def koopmanPullback
    {State : Type}
    (step : State → State) :
    (State → ZMod 2) →ₗ[ZMod 2] (State → ZMod 2) where
  toFun := fun observable state => observable (step state)
  map_add' := by
    intro left right
    funext state
    rfl
  map_smul' := by
    intro scalar observable
    funext state
    rfl

/-- Repeated Koopman pullback for a discrete transition. -/
def koopmanIterate
    {State : Type}
    (step : State → State) :
    Nat → (State → ZMod 2) → (State → ZMod 2)
  | 0 => fun observable => observable
  | horizon + 1 =>
      fun observable =>
        koopmanPullback step (koopmanIterate step horizon observable)

/--
A subspace of observables is Koopman-stable when it is preserved by the
one-step pullback. This is the exact closure condition needed for finite
observable coordinates to describe all later pullbacks.
-/
def KoopmanPullbackStable
    {State : Type}
    (step : State → State)
    (features : Submodule (ZMod 2) (State → ZMod 2)) : Prop :=
  ∀ observable, observable ∈ features →
    koopmanPullback step observable ∈ features

/--
**Koopman closure theorem.** If an observable subspace is stable under one
pullback, every finite future pullback of every feature remains in that
subspace.
-/
theorem koopmanStable_iterates
    {State : Type}
    (step : State → State)
    (features : Submodule (ZMod 2) (State → ZMod 2))
    (stable : KoopmanPullbackStable step features)
    (observable : State → ZMod 2)
    (initial : observable ∈ features) :
    ∀ horizon, koopmanIterate step horizon observable ∈ features := by
  intro horizon
  induction horizon with
  | zero =>
      simpa [koopmanIterate] using initial
  | succ horizon ih =>
      simpa [koopmanIterate] using stable _ ih

/--
An exact Koopman observer consists of a designated feature subspace together
with a proof that the dynamics preserve it. If the feature subspace is
finite-dimensional, its finite basis is sufficient for all future readings
of its observables.
-/
structure KoopmanInvariantObserver (State : Type) where
  transition : State → State
  features : Submodule (ZMod 2) (State → ZMod 2)
  stable : KoopmanPullbackStable transition features
  finiteDimensional : FiniteDimensional (ZMod 2) features

/-- Encode a Boolean coordinate as an element of the field with two elements. -/
def boolAsF2 : Bool → ZMod 2
  | false => 0
  | true => 1

/-- The two-coordinate Boolean state used by the moving-frame observer. -/
abbrev BooleanObserverState := Bool × Bool

/-- Swap the two Boolean coordinates. -/
def booleanCoordinateSwap (state : BooleanObserverState) :
    BooleanObserverState :=
  (state.2, state.1)

/-- First-coordinate observable. -/
def booleanFirstObservable :
    BooleanObserverState → ZMod 2 :=
  fun state => boolAsF2 state.1

/-- Second-coordinate observable. -/
def booleanSecondObservable :
    BooleanObserverState → ZMod 2 :=
  fun state => boolAsF2 state.2

/-- The Koopman pullback of the first coordinate is the second coordinate. -/
theorem booleanSwap_pullback_first :
    koopmanPullback booleanCoordinateSwap booleanFirstObservable =
      booleanSecondObservable := by
  ext state
  cases state with
  | mk first second =>
      cases first <;> cases second <;> rfl

/-- The Koopman pullback of the second coordinate is the first coordinate. -/
theorem booleanSwap_pullback_second :
    koopmanPullback booleanCoordinateSwap booleanSecondObservable =
      booleanFirstObservable := by
  ext state
  cases state with
  | mk first second =>
      cases first <;> cases second <;> rfl

/--
The two coordinate observables form a Koopman-stable feature subspace for the
swap dynamics. This subspace contains exactly the information recovered by
the two-horizon future completion in the finite observer fixture.
-/
def booleanCoordinateFeatureSpace :
    Submodule (ZMod 2) (BooleanObserverState → ZMod 2) :=
  Submodule.span (ZMod 2)
    ({booleanFirstObservable, booleanSecondObservable} :
      Set (BooleanObserverState → ZMod 2))

/-- The Boolean coordinate feature space is closed under the swap pullback. -/
theorem booleanCoordinateFeatureSpace_stable :
    KoopmanPullbackStable booleanCoordinateSwap
      booleanCoordinateFeatureSpace := by
  intro observable hObservable
  induction hObservable using Submodule.span_induction with
  | mem feature hFeature =>
      rcases Set.mem_insert_iff.mp hFeature with hFirst | hSecond
      · rw [hFirst, booleanSwap_pullback_first]
        exact Submodule.subset_span (by simp [booleanCoordinateFeatureSpace])
      · rw [Set.mem_singleton_iff] at hSecond
        rw [hSecond, booleanSwap_pullback_second]
        exact Submodule.subset_span (by simp [booleanCoordinateFeatureSpace])
  | zero =>
      exact Submodule.zero_mem _
  | add left right _ _ hLeft hRight =>
      exact Submodule.add_mem _ hLeft hRight
  | smul scalar feature _ hFeature =>
      exact Submodule.smul_mem _ scalar hFeature

/--
Every horizon of the first-coordinate sensor lies in the two-coordinate
invariant feature space. Thus the future-completed observer does not need to
store an unbounded sequence of unrelated functions: its exact future family
is contained in a finite-dimensional invariant subspace.
-/
theorem booleanFirst_future_pullbacks_stay_compact :
    ∀ horizon,
      koopmanIterate booleanCoordinateSwap horizon
        booleanFirstObservable ∈ booleanCoordinateFeatureSpace :=
  koopmanStable_iterates booleanCoordinateSwap
    booleanCoordinateFeatureSpace
    booleanCoordinateFeatureSpace_stable
    booleanFirstObservable
    (Submodule.subset_span (by simp [booleanCoordinateFeatureSpace]))

/-- The Boolean observable ambient space is finite-dimensional. -/
theorem booleanObserver_ambient_finiteDimensional :
    FiniteDimensional (ZMod 2)
      (BooleanObserverState → ZMod 2) := by
  infer_instance

/-- The invariant coordinate feature space is finite-dimensional as a subspace. -/
theorem booleanCoordinateFeatureSpace_finiteDimensional :
    FiniteDimensional (ZMod 2) booleanCoordinateFeatureSpace := by
  infer_instance

/--
The Boolean coordinate swap is an involution, so its Koopman pullback is
also an involution on observables.
-/
theorem booleanSwap_pullback_involutive
    (observable : BooleanObserverState → ZMod 2) :
    koopmanPullback booleanCoordinateSwap
      (koopmanPullback booleanCoordinateSwap observable) = observable := by
  funext state
  rcases state with ⟨first, second⟩
  rfl

/--
The Koopman orbit of any Boolean observable under coordinate swap has period
dividing two. This exact two-step recurrence is the observable-space analogue
of the finite lasso certificate in the time-varying observer development.
-/
theorem booleanSwap_koopmanIterate_periodic_two
    (horizon : Nat) (observable : BooleanObserverState → ZMod 2) :
    koopmanIterate booleanCoordinateSwap (horizon + 2) observable =
      koopmanIterate booleanCoordinateSwap horizon observable := by
  change
    koopmanPullback booleanCoordinateSwap
      (koopmanPullback booleanCoordinateSwap
        (koopmanIterate booleanCoordinateSwap horizon observable)) =
      koopmanIterate booleanCoordinateSwap horizon observable
  exact booleanSwap_pullback_involutive _

/--
The future pullbacks of the first-coordinate observable repeat with period
two. Therefore the stable feature space stores two coordinate sensors rather
than an unbounded list of horizon-specific observables.
-/
theorem booleanFirst_futurePullbacks_periodic_two (horizon : Nat) :
    koopmanIterate booleanCoordinateSwap (horizon + 2)
      booleanFirstObservable =
    koopmanIterate booleanCoordinateSwap horizon
      booleanFirstObservable :=
  booleanSwap_koopmanIterate_periodic_two horizon booleanFirstObservable

end VLMath
