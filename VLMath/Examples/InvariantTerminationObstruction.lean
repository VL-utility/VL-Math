import VLMath.Core.InvariantTermination
import VLMath.Core.InvariantNavigation
import VLMath.Core.InvariantObstruction
import VLMath.Core.InvariantTrap
import VLMath.Examples.InvariantSpec
import VLMath.Examples.InvariantOrderMetric
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic

namespace VLMath

/-- A natural-number execution that consumes one unit of rank per step. -/
def descendingNatTrace (initial n : Nat) : Nat :=
  initial - n

/-- Each enabled step of the trace is exactly predecessor. -/
theorem descendingNatTrace_step (initial n : Nat) :
    descendingNatTrace initial (n + 1) =
      Nat.pred (descendingNatTrace initial n) := by
  change initial - (n + 1) = Nat.pred (initial - n)
  exact Nat.sub_succ initial n

/--
The predecessor processor reaches a disabled state. The rank is the natural
number itself, and the enabled region is the positive naturals.
-/
theorem predecessor_trace_terminates (initial : Nat) :
    ∃ n, ¬ 0 < descendingNatTrace initial n :=
  exactNatInvariant.exists_disabled_index_of_strictDescent
    Nat.lt_wfRel.wf
    (fun state => 0 < state)
    Nat.pred
    (by
      intro state hEnabled
      exact Nat.pred_lt (Nat.ne_of_gt hEnabled))
    (descendingNatTrace initial)
    (by
      intro n hEnabled
      exact descendingNatTrace_step initial n)


/--
At the first disabled state, every coordinate of the Pareto cost vector is
still bounded by its initial value.
-/
theorem predecessor_trace_terminates_with_resource_bound
    (initial : Nat) :
    ∃ stop, ¬ 0 < descendingNatTrace initial stop ∧
      ∀ coordinate,
        resourceVectorInvariant.value
            (descendingNatTrace initial stop) coordinate ≤
          resourceVectorInvariant.value initial coordinate :=
  exactNatInvariant.exists_first_disabled_with_paretoBound
    Nat.lt_wfRel.wf
    resourceVectorInvariant
    (fun state => 0 < state)
    Nat.pred
    (by
      intro state hEnabled
      exact Nat.pred_lt (Nat.ne_of_gt hEnabled))
    (by
      intro state hEnabled coordinate
      exact Nat.pred_le state)
    (descendingNatTrace initial)
    (by
      intro n hEnabled
      exact descendingNatTrace_step initial n)


/--
A shortest-progress predecessor processor, with its initial interval as a
safety region and the three-coordinate resource vector from the Pareto
examples.
-/
def predecessorNavigation (initial : Nat) :
    NavigationContract natStructure (Fin 3) Nat where
  rank := exactNatInvariant
  costs := resourceVectorInvariant
  goal := fun state => state = 0
  safe := fun state => state ≤ initial
  enabled := fun state => 0 < state
  step := Nat.pred
  goal_of_disabled := by
    intro state hDisabled
    change ¬ 0 < state at hDisabled
    exact Nat.eq_zero_of_not_pos hDisabled
  rank_strictly_decreases := by
    intro state hEnabled
    exact Nat.pred_lt (Nat.ne_of_gt hEnabled)
  safe_preserved := by
    intro state _ hSafe
    exact le_trans (Nat.pred_le state) hSafe
  pareto_nonIncreasing := by
    intro state _ coordinate
    exact Nat.pred_le state

/--
The navigation contract reaches a goal while remaining safe and preserving
the initial Pareto upper bounds.
-/
theorem predecessor_navigation_reaches_safe_goal
    (initial : Nat) :
    ∃ stop,
      descendingNatTrace initial stop = 0 ∧
      descendingNatTrace initial stop ≤ initial ∧
      ∀ coordinate,
        resourceVectorInvariant.value
          (descendingNatTrace initial stop) coordinate ≤
            resourceVectorInvariant.value initial coordinate := by
  have h :=
    (predecessorNavigation initial).exists_goal_safe_with_paretoBound
      (descendingNatTrace initial)
      (by
        intro n hEnabled
        exact descendingNatTrace_step initial n)
      (by simp [descendingNatTrace, predecessorNavigation])
  simpa [predecessorNavigation, descendingNatTrace] using h

/--
The exact natural-number invariant's failure to descend through the erased
representation has a concrete pair of colliding source states as witness.
-/
theorem erasedNat_has_concrete_fiberObstruction :
    Nonempty
      (exactNatInvariant.FiberObstruction erasedNatRepresentation) :=
  exactNatInvariant.exists_fiberObstruction_of_not_factorsThrough
    erasedNatRepresentation
    exactNat_not_factorsThrough_erasedRepresentation


/-- A tiny directed transition graph whose two non-goal states form a trap. -/
def twoStateTrapEdge (source target : Nat) : Prop :=
  (source = 1 ∧ target = 2) ∨ (source = 2 ∧ target = 2)

/-- A closed-trap certificate: the allowed start is 1 and the only goal is 0. -/
def twoStateTrapCertificate :
    ClosedTrapCertificate natStructure
      (fun state => state = 1)
      (fun state => state = 0)
      twoStateTrapEdge where
  initialState := 1
  initialIsAllowed := rfl
  trapped := {1, 2}
  initialInTrap := by simp
  noGoalInTrap := by
    intro state hTrap
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hTrap
    rcases hTrap with hOne | hTwo
    · subst state
      norm_num
    · subst state
      norm_num
  closedUnderAllowedStep := by
    intro state _ next hEdge
    rcases hEdge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Every allowed trajectory from the trapped start avoids goal zero forever. -/
theorem twoStateTrap_blocks_all_goal_reachability
    (trace : Nat → Nat)
    (hStart : trace 0 = 1)
    (hEdges : ∀ n, twoStateTrapEdge (trace n) (trace (n + 1)))
    (stop : Nat) :
    trace stop ≠ 0 :=
  twoStateTrapCertificate.no_finite_goal_reachable
    trace hStart hEdges stop

section SheafCycleWitness

/--
The two edge readings induced by two vertex potentials:
edge 1 records right minus left; edge 2 records left minus right.
Any genuine global potential makes the two readings sum to zero.
-/
def cycleCoboundary : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun potential :=
    (potential.2 - potential.1, potential.1 - potential.2)
  map_add' left right := by
    ext <;> simp <;> ring
  map_smul' scalar potential := by
    ext <;> simp <;> ring

/-- The cycle-sum functional adds the two edge readings. -/
def cycleHolonomy : (ℚ × ℚ) →ₗ[ℚ] ℚ where
  toFun reading := reading.1 + reading.2
  map_add' left right := by
    simp
    ring
  map_smul' scalar reading := by
    simp
    ring

/-- Every coboundary has zero cycle holonomy. -/
theorem cycleHolonomy_annihilatesCoboundary :
    cycleHolonomy.comp cycleCoboundary = 0 := by
  ext <;> simp [cycleHolonomy, cycleCoboundary]

/--
An explicit proof-carrying certificate for the inconsistent edge readings.
Its functional is the cycle-sum observable; its residual is exactly one.
-/
def inconsistent_cycle_certificate :
    LinearObstruction.DualObstructionCertificate
      cycleCoboundary ((1 : ℚ), (0 : ℚ)) where
  functional := cycleHolonomy
  annihilatesCoboundary := cycleHolonomy_annihilatesCoboundary
  detectsOffset := by
    norm_num [cycleHolonomy]

/-- Forgetting the proof-carrying record yields the proposition-level contract. -/
theorem inconsistent_cycle_offsets_have_dualObstruction :
    LinearObstruction.HasDualObstruction
      cycleCoboundary ((1 : ℚ), (0 : ℚ)) :=
  inconsistent_cycle_certificate.toHasDualObstruction


/-- The contradictory cycle offsets are outside the coboundary image. -/
theorem inconsistent_cycle_offset_not_in_range :
    ((1 : ℚ), (0 : ℚ)) ∉ LinearMap.range cycleCoboundary := by
  rintro ⟨potential, hPotential⟩
  have hCycle := congrArg
    (fun reading : ℚ × ℚ => reading.1 + reading.2) hPotential
  have hContradiction : (0 : ℚ) = 1 := by
    calc
      (0 : ℚ) =
          (cycleCoboundary potential).1 +
            (cycleCoboundary potential).2 := by
              simp [cycleCoboundary]
      _ = 1 := by simpa using hCycle
  exact zero_ne_one hContradiction

/--
The general division-ring alternative derives the existence of a dual
obstruction from the failure of a global section, independently of the
explicit cycle-sum witness above.
-/
theorem inconsistent_cycle_dualObstruction_by_separation :
    LinearObstruction.HasDualObstruction
      cycleCoboundary ((1 : ℚ), (0 : ℚ)) :=
  (LinearObstruction.dualObstruction_iff_not_mem_range
    cycleCoboundary ((1 : ℚ), (0 : ℚ))).2
      inconsistent_cycle_offset_not_in_range

/-- No global section can satisfy the contradictory pair of edge readings. -/
theorem inconsistent_cycle_has_no_globalSection :
    ¬ ∃ potential : ℚ × ℚ,
      cycleCoboundary potential = ((1 : ℚ), (0 : ℚ)) :=
  LinearObstruction.no_globalSection_of_certificate
    cycleCoboundary ((1 : ℚ), (0 : ℚ))
    inconsistent_cycle_certificate

end SheafCycleWitness
end VLMath
