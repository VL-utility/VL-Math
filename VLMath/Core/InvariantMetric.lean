import VLMath.Core.InvariantSpec
import Mathlib.Topology.MetricSpace.Basic

universe u v w

namespace VLMath

namespace InvariantSpec

variable {S : Structure.{u}} {Value : Type v}
variable (I : InvariantSpec.{u, v} S Value)

/--
A transition is epsilon-preserving for an invariant when each single-step
change in invariant value is bounded by epsilon in the declared metric.
-/
def DeviationAtMost
    [PseudoMetricSpace Value]
    (step : S.Carrier → S.Carrier)
    (epsilon : ℝ) : Prop :=
  ∀ source, dist (I.value (step source)) (I.value source) ≤ epsilon

/-- Exact preservation is the zero-error case of metric preservation. -/
theorem deviationAtMost_zero_of_preservedBy
    [PseudoMetricSpace Value]
    (step : S.Carrier → S.Carrier)
    (hPreserved : I.PreservedBy step) :
    I.DeviationAtMost step 0 := by
  intro source
  rw [hPreserved source]
  simp

/--
A per-step error budget accumulates at most linearly over n transitions.
No independence or probabilistic assumptions are made; this is a direct
triangle-inequality bound.
-/
theorem iterate_deviationAtMost
    [PseudoMetricSpace Value]
    (step : S.Carrier → S.Carrier)
    (epsilon : ℝ)
    (hStep : I.DeviationAtMost step epsilon)
    (n : Nat)
    (source : S.Carrier) :
    dist (I.value (iterateState step n source)) (I.value source) ≤
      (n : ℝ) * epsilon := by
  revert source
  induction n with
  | zero =>
      intro source
      simp [iterateState]
  | succ n ih =>
      intro source
      change
        dist (I.value (iterateState step n (step source)))
          (I.value source) ≤
          ((n + 1 : Nat) : ℝ) * epsilon
      calc
        dist (I.value (iterateState step n (step source)))
            (I.value source) ≤
            dist (I.value (iterateState step n (step source)))
                (I.value (step source)) +
              dist (I.value (step source)) (I.value source) :=
          dist_triangle _ _ _
        _ ≤ (n : ℝ) * epsilon + epsilon :=
          add_le_add (ih (step source)) (hStep source)
        _ = ((n + 1 : Nat) : ℝ) * epsilon := by
          push_cast
          ring

end InvariantSpec

/--
A non-expansive map between metric spaces cannot enlarge the distance
between two represented values. This is the basic uncertainty-transport
contract for coordinate changes and representation bridges.
-/
def NonExpansiveMap
    {A : Type v} {B : Type w}
    [PseudoMetricSpace A] [PseudoMetricSpace B]
    (map : A → B) : Prop :=
  ∀ x y, dist (map x) (map y) ≤ dist x y

/-- A non-expansive coordinate map transports an existing error radius. -/
theorem NonExpansiveMap.transportsBound
    {A : Type v} {B : Type w}
    [PseudoMetricSpace A] [PseudoMetricSpace B]
    (map : A → B)
    (hMap : NonExpansiveMap map)
    (x y : A)
    (epsilon : ℝ)
    (hBound : dist x y ≤ epsilon) :
    dist (map x) (map y) ≤ epsilon :=
  le_trans (hMap x y) hBound


/--
A map is Lipschitz with constant K when it expands distances by at most
multiplicative factor K. The constant is required to be nonnegative when
transporting an upper error bound.
-/
def LipschitzMap
    {A : Type v} {B : Type w}
    [PseudoMetricSpace A] [PseudoMetricSpace B]
    (constant : ℝ)
    (map : A → B) : Prop :=
  ∀ x y, dist (map x) (map y) ≤ constant * dist x y

/--
A K-Lipschitz coordinate map transports an input error radius epsilon
to at most K times epsilon. This includes amplification when K > 1.
-/
theorem LipschitzMap.transportsBound
    {A : Type v} {B : Type w}
    [PseudoMetricSpace A] [PseudoMetricSpace B]
    (constant : ℝ)
    (map : A → B)
    (hMap : LipschitzMap constant map)
    (hConstant : 0 ≤ constant)
    (x y : A)
    (epsilon : ℝ)
    (hBound : dist x y ≤ epsilon) :
    dist (map x) (map y) ≤ constant * epsilon :=
  le_trans (hMap x y)
    (mul_le_mul_of_nonneg_left hBound hConstant)

end VLMath
