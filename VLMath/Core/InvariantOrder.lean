import VLMath.Core.InvariantSpec
import Mathlib.Order.Basic

universe u v

namespace VLMath

namespace InvariantSpec

variable {S : Structure.{u}} {Value : Type v}
variable (I : InvariantSpec.{u, v} S Value)

/--
An invariant is non-increasing under a transition when its value after the
transition is below or equal to its current value. This orientation is
suitable for rank descent and resource consumption.
-/
def NonIncreasingBy [Preorder Value]
    (step : S.Carrier → S.Carrier) : Prop :=
  ∀ source, I.value (step source) ≤ I.value source

/--
An invariant is non-decreasing under a transition when its value after the
transition is above or equal to its current value. This orientation is
suitable for accumulated progress and monotone counters.
-/
def NonDecreasingBy [Preorder Value]
    (step : S.Carrier → S.Carrier) : Prop :=
  ∀ source, I.value source ≤ I.value (step source)

/-- A one-step non-increasing law composes over every finite iterate. -/
theorem iterate_nonIncreasing
    [Preorder Value]
    (step : S.Carrier → S.Carrier)
    (hStep : I.NonIncreasingBy step)
    (n : Nat)
    (source : S.Carrier) :
    I.value (iterateState step n source) ≤ I.value source := by
  revert source
  induction n with
  | zero =>
      intro source
      simp [iterateState]
  | succ n ih =>
      intro source
      change I.value (iterateState step n (step source)) ≤ I.value source
      exact le_trans (ih (step source)) (hStep source)

/-- A one-step non-decreasing law composes over every finite iterate. -/
theorem iterate_nonDecreasing
    [Preorder Value]
    (step : S.Carrier → S.Carrier)
    (hStep : I.NonDecreasingBy step)
    (n : Nat)
    (source : S.Carrier) :
    I.value source ≤ I.value (iterateState step n source) := by
  revert source
  induction n with
  | zero =>
      intro source
      simp [iterateState]
  | succ n ih =>
      intro source
      change I.value source ≤ I.value (iterateState step n (step source))
      exact le_trans (hStep source) (ih (step source))

/--
A non-increasing invariant remains below its initial value after any finite
number of steps. This is a pointwise bound along one trajectory, not a
global bound over unrelated source states.
-/
theorem iterate_below_initial
    [Preorder Value]
    (step : S.Carrier → S.Carrier)
    (hStep : I.NonIncreasingBy step)
    (n : Nat)
    (source : S.Carrier) :
    I.value (iterateState step n source) ≤ I.value source :=
  I.iterate_nonIncreasing step hStep n source

/--
A non-decreasing invariant remains above its initial value after any finite
number of steps.
-/
theorem iterate_above_initial
    [Preorder Value]
    (step : S.Carrier → S.Carrier)
    (hStep : I.NonDecreasingBy step)
    (n : Nat)
    (source : S.Carrier) :
    I.value source ≤ I.value (iterateState step n source) :=
  I.iterate_nonDecreasing step hStep n source

end InvariantSpec
end VLMath
