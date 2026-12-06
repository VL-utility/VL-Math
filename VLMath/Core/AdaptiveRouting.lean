import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

namespace VLMath

/--
Sufficient statistics for one solver perspective in one structural regime.
Obstruction failures are a subset of failed trials.
-/
structure RegimeRoutingCounts where
  trials : Nat
  successes : Nat
  obstructionFailures : Nat
  successes_le_trials : successes ≤ trials
  obstructions_le_failures : obstructionFailures ≤ trials - successes

/--
The Beta-Bernoulli posterior mean used by the adaptive routing calibrator.
The priors are supplied explicitly so positivity and the cold-start contract
remain visible in theorem statements.
-/
def betaPosteriorSuccess
    (priorSuccess priorFailure : ℚ)
    (counts : RegimeRoutingCounts) : ℚ :=
  (priorSuccess + counts.successes) /
    (priorSuccess + priorFailure + counts.trials)

/-- Positive priors yield a strictly positive posterior success estimate. -/
theorem betaPosteriorSuccess_pos
    (priorSuccess priorFailure : ℚ)
    (counts : RegimeRoutingCounts)
    (hPriorSuccess : 0 < priorSuccess)
    (hPriorFailure : 0 < priorFailure) :
    0 < betaPosteriorSuccess priorSuccess priorFailure counts := by
  unfold betaPosteriorSuccess
  apply div_pos
  · positivity
  · positivity

/--
A proper Beta prior and a valid sample count keep the posterior success
estimate strictly below one.
-/
theorem betaPosteriorSuccess_lt_one
    (priorSuccess priorFailure : ℚ)
    (counts : RegimeRoutingCounts)
    (hPriorSuccess : 0 < priorSuccess)
    (hPriorFailure : 0 < priorFailure) :
    betaPosteriorSuccess priorSuccess priorFailure counts < 1 := by
  unfold betaPosteriorSuccess
  have hSuccess :
      (counts.successes : ℚ) ≤ (counts.trials : ℚ) := by
    exact_mod_cast counts.successes_le_trials
  rw [div_lt_iff₀ (by positivity : 0 < priorSuccess + priorFailure + counts.trials)]
  linarith

/--
With the same number of regime trials, additional successful observations
cannot reduce the Beta-Bernoulli posterior mean.
-/
theorem betaPosteriorSuccess_mono_successes
    (priorSuccess priorFailure : ℚ)
    (left right : RegimeRoutingCounts)
    (hPriorSuccess : 0 ≤ priorSuccess)
    (hPriorFailure : 0 ≤ priorFailure)
    (hSameTrials : left.trials = right.trials)
    (hSuccesses : left.successes ≤ right.successes) :
    betaPosteriorSuccess priorSuccess priorFailure left ≤
      betaPosteriorSuccess priorSuccess priorFailure right := by
  unfold betaPosteriorSuccess
  rw [hSameTrials]
  have hSuccessRat :
      (left.successes : ℚ) ≤ (right.successes : ℚ) := by
    exact_mod_cast hSuccesses
  apply div_le_div_of_nonneg_right
  · exact add_le_add_left hSuccessRat priorSuccess
  · positivity

/--
The fraction of regime trials tagged with an obstruction. AlgoSolve uses a
smoothed denominator so a regime with no prior trials has a defined rate.
-/
def routingObstructionRate (counts : RegimeRoutingCounts) : ℚ :=
  (counts.obstructionFailures : ℚ) / (counts.trials + 1)

/-- At a fixed trial count, more obstruction evidence cannot lower its rate. -/
theorem routingObstructionRate_mono
    (left right : RegimeRoutingCounts)
    (hSameTrials : left.trials = right.trials)
    (hObstructions : left.obstructionFailures ≤ right.obstructionFailures) :
    routingObstructionRate left ≤ routingObstructionRate right := by
  unfold routingObstructionRate
  rw [hSameTrials]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast hObstructions
  · positivity

/--
The multiplicative obstruction adjustment in AlgoSolve's candidate score.
A larger value makes the candidate less attractive, all other factors fixed.
-/
def routingObstructionPenalty
    (gamma : ℚ) (counts : RegimeRoutingCounts) : ℚ :=
  1 + gamma * routingObstructionRate counts

/-- The obstruction penalty is monotone in obstruction evidence. -/
theorem routingObstructionPenalty_mono
    (gamma : ℚ) (left right : RegimeRoutingCounts)
    (hGamma : 0 ≤ gamma)
    (hSameTrials : left.trials = right.trials)
    (hObstructions : left.obstructionFailures ≤ right.obstructionFailures) :
    routingObstructionPenalty gamma left ≤
      routingObstructionPenalty gamma right := by
  unfold routingObstructionPenalty
  have hRate := routingObstructionRate_mono left right
    hSameTrials hObstructions
  simpa [add_comm] using
    (add_le_add_left
      (mul_le_mul_of_nonneg_left hRate hGamma) 1)

/-- Risk score with the obstruction penalty and a fixed nonnegative base score. -/
def obstructionAdjustedRoutingScore
    (baseScore gamma : ℚ) (counts : RegimeRoutingCounts) : ℚ :=
  baseScore * routingObstructionPenalty gamma counts

/--
At fixed trial count, adding obstruction evidence cannot improve a candidate's
obstruction-adjusted routing score. This is a monotonicity guarantee for the
routing policy, not a claim that the solver is incorrect or that a solution
does not exist.
-/
theorem obstructionAdjustedRoutingScore_mono
    (baseScore gamma : ℚ)
    (left right : RegimeRoutingCounts)
    (hBase : 0 ≤ baseScore)
    (hGamma : 0 ≤ gamma)
    (hSameTrials : left.trials = right.trials)
    (hObstructions : left.obstructionFailures ≤ right.obstructionFailures) :
    obstructionAdjustedRoutingScore baseScore gamma left ≤
      obstructionAdjustedRoutingScore baseScore gamma right := by
  unfold obstructionAdjustedRoutingScore
  exact mul_le_mul_of_nonneg_left
    (routingObstructionPenalty_mono gamma left right
      hGamma hSameTrials hObstructions) hBase

end VLMath
