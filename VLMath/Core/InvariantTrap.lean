import VLMath.Core.InvariantGeometry

universe u

namespace VLMath

/--
A graph-level obstruction certificate for goal navigation.

The certificate identifies an admissible starting state and a set containing
it. The set excludes all goals and is closed under every transition admitted
by the declared edge relation. It therefore rules out goal reachability for
all legal transition choices, not merely for one chosen processor.
-/
structure ClosedTrapCertificate
    (S : Structure.{u})
    (initialAllowed : S.Carrier → Prop)
    (goal : S.Carrier → Prop)
    (allowedStep : S.Carrier → S.Carrier → Prop) where
  initialState : S.Carrier
  initialIsAllowed : initialAllowed initialState
  trapped : Set S.Carrier
  initialInTrap : initialState ∈ trapped
  noGoalInTrap : ∀ state, state ∈ trapped → ¬ goal state
  closedUnderAllowedStep : ∀ state, state ∈ trapped →
    ∀ next, allowedStep state next → next ∈ trapped

namespace ClosedTrapCertificate

variable {S : Structure.{u}}
variable {initialAllowed : S.Carrier → Prop}
variable {goal : S.Carrier → Prop}
variable {allowedStep : S.Carrier → S.Carrier → Prop}
variable (C : ClosedTrapCertificate S initialAllowed goal allowedStep)

/--
Every trajectory beginning at the certificate's admissible initial state and
using only allowed edges remains trapped and never reaches a goal.
-/
theorem all_allowed_paths_remain_trapped
    (trace : Nat → S.Carrier)
    (startsAtInitial : trace 0 = C.initialState)
    (followsAllowedEdges : ∀ n,
      allowedStep (trace n) (trace (n + 1))) :
    ∀ n, trace n ∈ C.trapped ∧ ¬ goal (trace n) := by
  have hTrapped : ∀ n, trace n ∈ C.trapped := by
    intro n
    induction n with
    | zero =>
        rw [startsAtInitial]
        exact C.initialInTrap
    | succ n ih =>
        exact C.closedUnderAllowedStep (trace n) ih
          (trace (n + 1)) (followsAllowedEdges n)
  intro n
  exact ⟨hTrapped n, C.noGoalInTrap (trace n) (hTrapped n)⟩

/--
A closed-trap certificate contradicts any claim that an allowed path from its
chosen initial state reaches a goal at a finite index.
-/
theorem no_finite_goal_reachable
    (trace : Nat → S.Carrier)
    (startsAtInitial : trace 0 = C.initialState)
    (followsAllowedEdges : ∀ n,
      allowedStep (trace n) (trace (n + 1)))
    (stop : Nat) :
    ¬ goal (trace stop) :=
  (C.all_allowed_paths_remain_trapped
    trace startsAtInitial followsAllowedEdges stop).2


/--
A closed-trap certificate contradicts any processor that is required to
terminate by well-founded rank descent, declare disabled states as goals,
and use only edges from the supplied allowed-transition relation.

This is the bridge from a graph-level trap witness to refusal of an entire
class of otherwise progress-guaranteeing navigation processors.
-/
theorem no_wellFounded_navigation_trace_from_closedTrap
    {Index : Type v} {Cost : Type w} [Preorder Cost]
    (N : NavigationContract S Index Cost)
    (C : ClosedTrapCertificate S initialAllowed N.goal allowedStep)
    (trace : Nat → S.Carrier)
    (startsAtInitial : trace 0 = C.initialState)
    (followsProcessor : ∀ n, N.enabled (trace n) →
      trace (n + 1) = N.step (trace n))
    (processorUsesAllowedEdges : ∀ state, N.enabled state →
      allowedStep state (N.step state)) :
    False := by
  obtain ⟨stop, hStop, hEarlierEnabled⟩ :=
    N.rank.exists_first_disabled_index_of_strictDescent
      Nat.lt_wfRel.wf
      N.enabled
      N.step
      (by
        intro state hEnabled
        exact N.rank_strictly_decreases state hEnabled)
      trace followsProcessor
  have hTrapPrefix : ∀ n, n ≤ stop → trace n ∈ C.trapped := by
    intro n
    induction n with
    | zero =>
        intro _
        rw [startsAtInitial]
        exact C.initialInTrap
    | succ n ih =>
        intro hBound
        have hEnabled : N.enabled (trace n) :=
          hEarlierEnabled n (Nat.lt_of_succ_le hBound)
        calc
          trace (n + 1) = N.step (trace n) :=
            followsProcessor n hEnabled
          _ ∈ C.trapped :=
            C.closedUnderAllowedStep (trace n)
              (ih (Nat.le_of_succ_le hBound))
              (N.step (trace n))
              (processorUsesAllowedEdges (trace n) hEnabled)
  have hGoal : N.goal (trace stop) :=
    N.goal_of_disabled (trace stop) hStop
  exact C.noGoalInTrap (trace stop)
    (hTrapPrefix stop le_rfl) hGoal

end ClosedTrapCertificate

/--
A symmetry-refined trap is a closed trap whose set consists of complete
symmetry orbits. This is the certificate shape used when an obstruction is
reported for a symmetry-constrained processor family.
-/
structure SymmetryClosedTrapCertificate
    (S : Structure.{u})
    (initialAllowed : S.Carrier → Prop)
    (goal : S.Carrier → Prop)
    (allowedStep : S.Carrier → S.Carrier → Prop)
    (G : Type*) [Monoid G] [MulAction G S.Carrier] where
  base : ClosedTrapCertificate S initialAllowed goal allowedStep
  symmetryInvariant : ∀ (symmetry : G) (state : S.Carrier),
    state ∈ base.trapped ↔ symmetry • state ∈ base.trapped

end VLMath
