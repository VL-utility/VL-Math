import VLMath.Core.InvariantTermination

universe u v w

namespace VLMath

/--
A navigation contract combines goal-reaching rank descent with an independent
safety predicate and a vector of Pareto-monotone costs.

The processor only has to satisfy its step obligations while enabled. A
disabled state is certified to be a goal, and no assumption is made about
what the partial processor might do after halting.
-/
structure NavigationContract
    (S : Structure.{u}) (Index : Type v) (Cost : Type w)
    [Preorder Cost] where
  rank : InvariantSpec S Nat
  costs : InvariantSpec S (Index → Cost)
  goal : S.Carrier → Prop
  safe : S.Carrier → Prop
  enabled : S.Carrier → Prop
  step : S.Carrier → S.Carrier
  goal_of_disabled : ∀ state, ¬ enabled state → goal state
  rank_strictly_decreases :
    ∀ state, enabled state →
      rank.value (step state) < rank.value state
  safe_preserved :
    ∀ state, enabled state → safe state → safe (step state)
  pareto_nonIncreasing :
    ∀ state, enabled state → ∀ index,
      costs.value (step state) index ≤ costs.value state index

namespace NavigationContract

variable {S : Structure.{u}} {Index : Type v} {Cost : Type w}
variable [Preorder Cost]
variable (N : NavigationContract S Index Cost)

/--
Every execution trace that follows the processor while enabled reaches a
goal state that remains safe, while every declared cost coordinate remains
bounded by its initial value.

This is a trajectory-level synthesis of the NCI-001 shortest-progress
contract: well-founded rank descent supplies the finite stopping index;
safety and Pareto bounds are propagated along the enabled prefix.
-/
theorem exists_goal_safe_with_paretoBound
    (trace : Nat → S.Carrier)
    (hTrace : ∀ n, N.enabled (trace n) →
      trace (n + 1) = N.step (trace n))
    (hSafeInitial : N.safe (trace 0)) :
    ∃ stop,
      N.goal (trace stop) ∧
      N.safe (trace stop) ∧
      ∀ index,
        N.costs.value (trace stop) index ≤
          N.costs.value (trace 0) index := by
  obtain ⟨stop, hStop, hEarlierEnabled⟩ :=
    N.rank.exists_first_disabled_index_of_strictDescent
      Nat.lt_wfRel.wf
      N.enabled
      N.step
      (by
        intro state hEnabled
        exact N.rank_strictly_decreases state hEnabled)
      trace hTrace
  have hSafePrefix :
      ∀ n, n ≤ stop → N.safe (trace n) := by
    intro n
    induction n with
    | zero =>
        intro _
        exact hSafeInitial
    | succ n ih =>
        intro hBound
        have hEnabled : N.enabled (trace n) :=
          hEarlierEnabled n (Nat.lt_of_succ_le hBound)
        rw [hTrace n hEnabled]
        exact N.safe_preserved (trace n) hEnabled
          (ih (Nat.le_of_succ_le hBound))
  have hCostPrefix :
      ∀ n, n ≤ stop →
        ∀ index,
          N.costs.value (trace n) index ≤
            N.costs.value (trace 0) index := by
    intro n
    induction n with
    | zero =>
        intro _ index
        exact le_rfl
    | succ n ih =>
        intro hBound index
        have hEnabled : N.enabled (trace n) :=
          hEarlierEnabled n (Nat.lt_of_succ_le hBound)
        calc
          N.costs.value (trace (n + 1)) index =
              N.costs.value (N.step (trace n)) index := by
                rw [hTrace n hEnabled]
          _ ≤ N.costs.value (trace n) index :=
            N.pareto_nonIncreasing (trace n) hEnabled index
          _ ≤ N.costs.value (trace 0) index :=
            ih (Nat.le_of_succ_le hBound) index
  exact
    ⟨stop, N.goal_of_disabled (trace stop) hStop,
      hSafePrefix stop le_rfl,
      hCostPrefix stop le_rfl⟩

end NavigationContract
end VLMath
