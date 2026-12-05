import VLMath.Examples.InvariantSpec
import VLMath.Core.InvariantOrder
import VLMath.Core.InvariantMetric
import Mathlib.Topology.MetricSpace.Pseudo.Real

namespace VLMath

/-- Natural-number rank measured exactly. -/
theorem natRank_pred_is_nonIncreasing :
    exactNatInvariant.NonIncreasingBy Nat.pred := by
  intro rank
  exact Nat.pred_le rank

/-- A natural-number rank cannot increase under predecessor steps. -/
theorem natRank_pred_iterates_do_not_increase
    (steps rank : Nat) :
    exactNatInvariant.value (iterateState Nat.pred steps rank) ≤
      exactNatInvariant.value rank :=
  exactNatInvariant.iterate_nonIncreasing Nat.pred
    natRank_pred_is_nonIncreasing steps rank


/-- A three-coordinate resource vector, keeping cost dimensions separate. -/
def resourceVectorInvariant : InvariantSpec natStructure (Fin 3 → Nat) where
  value := fun size _ => size

/-- Predecessor steps weakly improve every coordinate of the resource vector. -/
theorem resourceVector_pred_is_paretoNonIncreasing :
    resourceVectorInvariant.ParetoNonIncreasingBy Nat.pred := by
  intro size coordinate
  exact Nat.pred_le size

/-- Componentwise resource descent is preserved along the entire finite path. -/
theorem resourceVector_pred_iterates_are_paretoNonIncreasing
    (steps size : Nat) :
    ∀ coordinate,
      resourceVectorInvariant.value (iterateState Nat.pred steps size) coordinate ≤
        resourceVectorInvariant.value size coordinate :=
  resourceVectorInvariant.iterate_paretoNonIncreasing Nat.pred
    resourceVector_pred_is_paretoNonIncreasing steps size

/-- Natural-number position embedded into the real metric space. -/
def natRealInvariant : InvariantSpec natStructure ℝ where
  value := fun position => (position : ℝ)

/-- Advancing a natural position by one changes its real value by distance one. -/
theorem natRealInvariant_succ_deviation :
    natRealInvariant.DeviationAtMost Nat.succ 1 := by
  intro position
  change Nat at position
  change dist ((Nat.succ position : Nat) : ℝ) (position : ℝ) ≤ (1 : ℝ)
  rw [Nat.cast_succ, Real.dist_eq]
  have h : (position : ℝ) + 1 - (position : ℝ) = 1 := by ring
  rw [h]
  norm_num

/-- The error budget for repeated successor steps accumulates linearly. -/
theorem natRealInvariant_succ_iterated_deviation
    (steps position : Nat) :
    dist
        (natRealInvariant.value (iterateState Nat.succ steps position))
        (natRealInvariant.value position) ≤ (steps : ℝ) := by
  simpa using
    natRealInvariant.iterate_deviationAtMost Nat.succ 1
      natRealInvariant_succ_deviation steps position

/-- Identity coordinate transport is non-expansive. -/
theorem identity_real_nonExpansive :
    NonExpansiveMap (fun x : ℝ => x) := by
  intro x y
  rfl


/-- Doubling coordinates is Lipschitz with amplification factor two. -/
theorem double_real_is_two_lipschitz :
    LipschitzMap 2 (fun x : ℝ => 2 * x) := by
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rfl

/-- A doubled coordinate map doubles any certified input error radius. -/
theorem double_real_transports_error
    (x y epsilon : ℝ)
    (hBound : dist x y ≤ epsilon) :
    dist (2 * x) (2 * y) ≤ 2 * epsilon :=
  LipschitzMap.transportsBound 2 (fun value : ℝ => 2 * value)
    double_real_is_two_lipschitz (by norm_num) x y epsilon hBound

end VLMath
