import VLMath.Core.InvariantNavigation
import Mathlib.Topology.MetricSpace.Basic

universe u v w z

namespace VLMath

/--
A geometric refinement of a goal-reaching navigation contract.

The declared monoid acts on the source carrier as its symmetry family. The
contract records exactly the structural obligations used by symmetry-aware
finite processors: invariance of rank/goal/safety and a conserved observable,
equivariance of the transition, isometry of the action, goal absorption, and
a per-step locality bound.
-/
structure NavigationGeometryContract
    {S : Structure.{u}} {Index : Type v} {Cost : Type w}
    (G : Type z) [Preorder Cost] [Monoid G]
    [MulAction G S.Carrier] [PseudoMetricSpace S.Carrier]
    (N : NavigationContract S Index Cost)
    (Label : Type*) where
  conserved : InvariantSpec S Label
  rank_invariant : ∀ (symmetry : G) (state : S.Carrier),
    N.rank.value (symmetry • state) = N.rank.value state
  goal_invariant : ∀ (symmetry : G) (state : S.Carrier),
    N.goal (symmetry • state) ↔ N.goal state
  safety_invariant : ∀ (symmetry : G) (state : S.Carrier),
    N.safe (symmetry • state) ↔ N.safe state
  enabled_invariant : ∀ (symmetry : G) (state : S.Carrier),
    N.enabled (symmetry • state) ↔ N.enabled state
  symmetry_isometric : ∀ (symmetry : G) (left right : S.Carrier),
    dist (symmetry • left) (symmetry • right) = dist left right
  transition_equivariant : ∀ (symmetry : G) (state : S.Carrier),
    N.enabled state →
      N.step (symmetry • state) = symmetry • N.step state
  transition_conserves : ∀ state,
    N.enabled state →
      conserved.value (N.step state) = conserved.value state
  symmetry_preserves_conserved : ∀ (symmetry : G) (state : S.Carrier),
    conserved.value (symmetry • state) = conserved.value state
  goal_absorbing : ∀ state,
    N.goal state → N.step state = state
  locality_radius : ℝ
  locality_radius_nonnegative : 0 ≤ locality_radius
  transition_is_local : ∀ state,
    N.enabled state →
      dist (N.step state) state ≤ locality_radius

namespace NavigationGeometryContract

variable {S : Structure.{u}} {Index : Type v} {Cost : Type w}
variable (G : Type z) [Preorder Cost] [Monoid G]
variable [MulAction G S.Carrier] [PseudoMetricSpace S.Carrier]
variable {N : NavigationContract S Index Cost}
variable {Label : Type*}
variable (C : NavigationGeometryContract G N Label)

/--
A symmetry-transformed enabled state retains strict rank progress. This is
the key compatibility law between equivariant transitions and
symmetry-invariant progress measures.
-/
theorem rank_strictly_decreases_after_symmetry
    (symmetry : G) (state : S.Carrier)
    (hEnabled : N.enabled state) :
    N.rank.value (N.step (symmetry • state)) <
      N.rank.value (symmetry • state) := by
  calc
    N.rank.value (N.step (symmetry • state)) =
        N.rank.value (symmetry • N.step state) := by
          rw [VLMath.NavigationGeometryContract.transition_equivariant G N Label C symmetry state hEnabled]
    _ = N.rank.value (N.step state) :=
      VLMath.NavigationGeometryContract.rank_invariant G N Label C symmetry (N.step state)
    _ < N.rank.value state :=
      N.rank_strictly_decreases state hEnabled
    _ = N.rank.value (symmetry • state) :=
      (VLMath.NavigationGeometryContract.rank_invariant G N Label C symmetry state).symm


/-- Symmetry transports an enabled state to another enabled state. -/
theorem symmetry_preserves_enabled
    (symmetry : G) (state : S.Carrier)
    (hEnabled : N.enabled state) :
    N.enabled (symmetry • state) :=
  (VLMath.NavigationGeometryContract.enabled_invariant G N Label C symmetry state).2 hEnabled

/--
Equivariance plus isometry transports the same locality bound to every
symmetry-transformed representative.
-/
theorem step_respects_locality_after_symmetry
    (symmetry : G) (state : S.Carrier)
    (hEnabled : N.enabled state) :
    dist (N.step (symmetry • state)) (symmetry • state) ≤
      VLMath.NavigationGeometryContract.locality_radius G N Label C := by
  calc
    dist (N.step (symmetry • state)) (symmetry • state) =
        dist (symmetry • N.step state) (symmetry • state) := by
          rw [VLMath.NavigationGeometryContract.transition_equivariant G N Label C symmetry state hEnabled]
    _ = dist (N.step state) state :=
      VLMath.NavigationGeometryContract.symmetry_isometric G N Label C symmetry (N.step state) state
    _ ≤ VLMath.NavigationGeometryContract.locality_radius G N Label C :=
      VLMath.NavigationGeometryContract.transition_is_local G N Label C state hEnabled

/-- Conserved observable value is unchanged by an enabled transition. -/
theorem conserved_value_after_step
    (state : S.Carrier) (hEnabled : N.enabled state) :
    (VLMath.NavigationGeometryContract.conserved G N Label C).value (N.step state) =
      (VLMath.NavigationGeometryContract.conserved G N Label C).value state :=
  VLMath.NavigationGeometryContract.transition_conserves G N Label C state hEnabled

/-- A goal state is a fixed point of the declared transition. -/
theorem step_fixes_goal
    (state : S.Carrier) (hGoal : N.goal state) :
    N.step state = state :=
  VLMath.NavigationGeometryContract.goal_absorbing G N Label C state hGoal

/-- Every enabled transition respects the declared geometric locality radius. -/
theorem step_respects_locality
    (state : S.Carrier) (hEnabled : N.enabled state) :
    dist (N.step state) state ≤ VLMath.NavigationGeometryContract.locality_radius G N Label C :=
  VLMath.NavigationGeometryContract.transition_is_local G N Label C state hEnabled

end NavigationGeometryContract
end VLMath
