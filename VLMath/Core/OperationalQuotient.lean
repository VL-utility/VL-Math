import VLMath.Core.OperationalLogic

universe u v w

namespace VLMath

namespace Evidence

/--
An operation is admitted by this evidence policy only when support is present
and refutation is absent. This is a fail-closed policy over the four evidence
states; it does not authenticate the source of evidence or grant host authority.
-/
def admitsOperation (e : Evidence) : Bool :=
  e.supports && !e.refutes

/-- Exactly the support-only evidence state is admitted by this policy. -/
theorem admitsOperation_iff_supportOnly (e : Evidence) :
    admitsOperation e = true ↔ status e = Status.supportOnly := by
  cases e with
  | mk supports refutes =>
      cases supports <;> cases refutes <;> decide

end Evidence

/--
The result of one attempted operation in a partial operational system.

The three outcomes deliberately keep distinct:
* refused: the permission evidence is not support-only;
* unavailable: permission is support-only, but the declared transition has no
  successor;
* performed: permission is support-only and a successor was produced.

The evidence is retained in every case, including neither and conflict.
-/
inductive OperationalTrace (View : Type w) where
  | terminal (view : View)
  | refused (view : View) (permission : Evidence)
  | unavailable (view : View) (permission : Evidence)
  | performed (view : View) (permission : Evidence)
      (continuation : OperationalTrace View)

namespace OperationalTrace

variable {View : Type w}

/-- The view at the beginning of a trace. -/
def currentView : OperationalTrace View → View
  | .terminal view => view
  | .refused view _ => view
  | .unavailable view _ => view
  | .performed view _ _ => view

/-- Permission evidence associated with the first attempted operation. -/
def initialPermission : OperationalTrace View → Option Evidence
  | .terminal _ => none
  | .refused _ permission => some permission
  | .unavailable _ permission => some permission
  | .performed _ permission _ => some permission

/-- The continuation exists precisely when the first operation was performed. -/
def continuation : OperationalTrace View → Option (OperationalTrace View)
  | .performed _ _ rest => some rest
  | _ => none

end OperationalTrace

/--
A deterministic partial operational system.

Permission reports the evidence available for an operation.
Transition describes the declared successor relation and may return none.
The transition function is consulted only when the evidence-admission rule
accepts the operation.
-/
structure PartialOperationalSystem
    (State : Type u) (Action : Type v) (View : Type w) where
  observe : State → View
  permission : State → Action → Evidence
  transition : State → Action → Option State

namespace PartialOperationalSystem

variable {State : Type u} {Action : Type v} {View : Type w}

/--
Execute a finite action word as an observation trace.

Execution stops at the first refused or unavailable operation. A successful
operation records its current view and evidence, then continues from its
successor. Thus a trace preserves both the operation boundary and every
subsequent observation.
-/
def trace (M : PartialOperationalSystem State Action View) :
    List Action → State → OperationalTrace View
  | [], state => .terminal (M.observe state)
  | action :: rest, state =>
      let permission := M.permission state action
      if Evidence.admitsOperation permission = true then
        match M.transition state action with
        | none => .unavailable (M.observe state) permission
        | some next =>
            .performed (M.observe state) permission (trace M rest next)
      else
        .refused (M.observe state) permission

/-- The empty action word observes the present state. -/
@[simp] theorem trace_nil
    (M : PartialOperationalSystem State Action View) (state : State) :
    M.trace [] state = .terminal (M.observe state) := rfl

/--
A one-action trace always retains that action's exact permission evidence,
regardless of whether the action is refused, unavailable, or performed.
-/
theorem initialPermission_trace_singleton
    (M : PartialOperationalSystem State Action View)
    (state : State) (action : Action) :
    (M.trace [action] state).initialPermission =
      some (M.permission state action) := by
  by_cases hAdmit : Evidence.admitsOperation (M.permission state action) = true
  · cases hStep : M.transition state action <;>
      simp [trace, hAdmit, hStep, OperationalTrace.initialPermission]
  · simp [trace, hAdmit, OperationalTrace.initialPermission]

/--
Two states are operationally future-equivalent when every finite action word
produces exactly the same trace, including current views, permission
evidence, refusal/unavailability, and all successful continuations.
-/
def futureEquivalent
    (M : PartialOperationalSystem State Action View)
    (left right : State) : Prop :=
  ∀ actions, M.trace actions left = M.trace actions right

/-- The all-finite-continuations equivalence relation of an operational system. -/
def futureSetoid
    (M : PartialOperationalSystem State Action View) : Setoid State where
  r := M.futureEquivalent
  iseqv := {
    refl := by
      intro state actions
      rfl
    symm := by
      intro left right h actions
      exact (h actions).symm
    trans := by
      intro first second third hFirst hSecond actions
      exact (hFirst actions).trans (hSecond actions)
  }

/-- Future-equivalent states have the same current observer view. -/
theorem observe_eq_of_futureEquivalent
    (M : PartialOperationalSystem State Action View)
    {left right : State}
    (h : M.futureEquivalent left right) :
    M.observe left = M.observe right := by
  have hEmpty := h []
  exact congrArg OperationalTrace.currentView hEmpty

/-- Future-equivalent states report exactly the same permission evidence. -/
theorem permission_eq_of_futureEquivalent
    (M : PartialOperationalSystem State Action View)
    {left right : State}
    (h : M.futureEquivalent left right)
    (action : Action) :
    M.permission left action = M.permission right action := by
  have hTrace := h [action]
  have hPermission :=
    congrArg OperationalTrace.initialPermission hTrace
  rw [M.initialPermission_trace_singleton left action,
    M.initialPermission_trace_singleton right action] at hPermission
  exact Option.some.inj hPermission

/--
If equivalent states admit an operation and one produces a successor, the
other produces a successor in the same future-equivalence class.

This is the partial-transition analogue of action compatibility for the
future-observer quotient.
-/
theorem successor_equivalent_of_futureEquivalent
    (M : PartialOperationalSystem State Action View)
    {left right nextLeft : State}
    (h : M.futureEquivalent left right)
    (action : Action)
    (hAdmit : Evidence.admitsOperation (M.permission left action) = true)
    (hLeft : M.transition left action = some nextLeft) :
    ∃ nextRight,
      M.transition right action = some nextRight ∧
      M.futureEquivalent nextLeft nextRight := by
  have hPermission :=
    M.permission_eq_of_futureEquivalent h action
  have hAdmitRight :
      Evidence.admitsOperation (M.permission right action) = true := by
    rw [← hPermission]
    exact hAdmit
  cases hRight : M.transition right action with
  | none =>
      have hTrace := h [action]
      simp [trace, hPermission, hAdmit, hAdmitRight, hLeft, hRight] at hTrace
  | some nextRight =>
      refine ⟨nextRight, hRight, ?_⟩
      intro word
      have hTrace := h (action :: word)
      have hContinuation :=
        congrArg OperationalTrace.continuation hTrace
      have hSome :
          some (M.trace word nextLeft) =
            some (M.trace word nextRight) := by
        simpa [trace, hPermission, hAdmit, hAdmitRight,
          hLeft, hRight, OperationalTrace.continuation] using hContinuation
      exact Option.some.inj hSome

/--
The action result is well-defined on future-equivalence classes.

The result pairs the exact permission evidence with either no quotient
successor or the successor class. A refused operation therefore cannot be
silently confused with an admitted operation whose transition is unavailable.
-/
theorem quotientAction_respects
    (M : PartialOperationalSystem State Action View)
    (action : Action)
    {left right : State}
    (h : M.futureEquivalent left right) :
    (M.permission left action,
      if Evidence.admitsOperation (M.permission left action) = true then
        Option.map (Quotient.mk M.futureSetoid)
          (M.transition left action)
      else none) =
    (M.permission right action,
      if Evidence.admitsOperation (M.permission right action) = true then
        Option.map (Quotient.mk M.futureSetoid)
          (M.transition right action)
      else none) := by
  have hPermission :=
    M.permission_eq_of_futureEquivalent h action
  by_cases hAdmit :
      Evidence.admitsOperation (M.permission left action) = true
  · have hAdmitRight :
        Evidence.admitsOperation (M.permission right action) = true := by
      rw [← hPermission]
      exact hAdmit
    cases hLeft : M.transition left action with
    | none =>
        have hRight : M.transition right action = none := by
          cases hStepRight : M.transition right action with
          | none => rfl
          | some nextRight =>
              have hTrace := h [action]
              simp [trace, hPermission, hAdmit, hAdmitRight,
                hLeft, hStepRight] at hTrace
        simp [hPermission, hAdmit, hAdmitRight, hLeft, hRight]
    | some nextLeft =>
        obtain ⟨nextRight, hRight, hFuture⟩ :=
          M.successor_equivalent_of_futureEquivalent
            h action hAdmit hLeft
        have hQuotient :
            Quotient.mk M.futureSetoid nextLeft =
              Quotient.mk M.futureSetoid nextRight :=
          Quotient.sound hFuture
        simp [hPermission, hAdmit, hAdmitRight,
          hLeft, hRight, hQuotient]
  · have hNotAdmitRight :
        Evidence.admitsOperation (M.permission right action) ≠ true := by
      simpa [hPermission] using hAdmit
    simp [hPermission, hAdmit, hNotAdmitRight]

/--
The quotient state space identifies precisely those states with the same
finite operational traces under every declared action continuation.
-/
abbrev QuotientState
    (M : PartialOperationalSystem State Action View) :=
  Quotient M.futureSetoid

/--
Every declared action descends to the operational quotient.

The quotient-level result preserves exact permission evidence and maps a
successful source transition to its future-equivalence class.
-/
def quotientAction
    (M : PartialOperationalSystem State Action View)
    (action : Action) :
    M.QuotientState → Evidence × Option M.QuotientState :=
  Quotient.lift
    (fun state =>
      let permission := M.permission state action
      (permission,
        if Evidence.admitsOperation permission = true then
          Option.map (Quotient.mk M.futureSetoid)
            (M.transition state action)
        else none))
    (by
      intro left right h
      exact M.quotientAction_respects action h)

/-- The quotient action agrees with the source action on every representative. -/
@[simp] theorem quotientAction_mk
    (M : PartialOperationalSystem State Action View)
    (action : Action) (state : State) :
    M.quotientAction action (Quotient.mk M.futureSetoid state) =
      (M.permission state action,
        if Evidence.admitsOperation (M.permission state action) = true then
          Option.map (Quotient.mk M.futureSetoid)
            (M.transition state action)
        else none) := by
  simp [quotientAction]

/--
The state produced by a finite action word, provided every action is admitted
and every declared transition supplies a successor.
-/
def runState (M : PartialOperationalSystem State Action View) :
    List Action → State → Option State
  | [], state => some state
  | action :: rest, state =>
      if Evidence.admitsOperation (M.permission state action) = true then
        match M.transition state action with
        | none => none
        | some next => runState M rest next
      else
        none

/--
A state invariant is preserved by every successful admitted transition.
The invariant is a separate contract: the operational system does not infer
it from permission evidence.
-/
structure OperationalInvariant
    (M : PartialOperationalSystem State Action View) where
  holds : State → Prop
  transition_preserves :
    ∀ state action next,
      holds state →
      Evidence.admitsOperation (M.permission state action) = true →
      M.transition state action = some next →
      holds next

/--
If an action word completes successfully, every invariant valid initially
remains valid at its final state.

The theorem applies to arbitrary state and action types and to action words of
arbitrary finite length.
-/
theorem invariant_preserved_by_run
    (M : PartialOperationalSystem State Action View)
    (I : M.OperationalInvariant)
    (actions : List Action)
    (initial final : State)
    (hInitial : I.holds initial)
    (hRun : M.runState actions initial = some final) :
    I.holds final := by
  induction actions generalizing initial final with
  | nil =>
      simp [runState] at hRun
      cases hRun
      exact hInitial
  | cons action rest ih =>
      by_cases hAdmit :
          Evidence.admitsOperation (M.permission initial action) = true
      · cases hStep : M.transition initial action with
        | none =>
            simp [runState, hAdmit, hStep] at hRun
        | some next =>
            have hTail : M.runState rest next = some final := by
              simpa [runState, hAdmit, hStep] using hRun
            exact ih next final
              (I.transition_preserves initial action next
                hInitial hAdmit hStep)
              hTail
      · simp [runState, hAdmit] at hRun

end PartialOperationalSystem

end VLMath
