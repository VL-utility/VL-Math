import VLMath.Core.OperationalQuotient

universe u v w

namespace VLMath

namespace OperationalTrace

variable {View : Type w}

/--
A finite operational trace completes only when every attempted operation in
the trace was performed and the trace reaches a terminal observation.
-/
def completes : OperationalTrace View → Prop
  | .terminal _ => True
  | .refused _ _ => False
  | .unavailable _ _ => False
  | .performed _ _ continuation => completes continuation

/--
A completed trace satisfies a task when the task accepts the entire trace.
Tasks may inspect every intermediate observation, every permission-evidence
value, and the final observation.
-/
def satisfies
    (trace : OperationalTrace View)
    (task : OperationalTrace View → Prop) : Prop :=
  completes trace ∧ task trace

end OperationalTrace

/--
A nondeterministic partial operational system.

Unlike PartialOperationalSystem, transition is a relation rather than a
function. A state/action pair may have zero, one, or arbitrarily many
successors. The relation need not be decidable or finitely branching.
-/
structure NondeterministicPartialOperationalSystem
    (State : Type u) (Action : Type v) (View : Type w) where
  observe : State → View
  permission : State → Action → Evidence
  transition : State → Action → State → Prop

namespace NondeterministicPartialOperationalSystem

variable {State : Type u} {Action : Type v} {View : Type w}

/--
One possible operational trace of a finite action word.

The relation branches once for every possible successor. An admitted action
with no successor produces an unavailable leaf; a non-admitted action
produces a refused leaf. The evidence value is retained in every outcome.
-/
inductive trace
    (M : NondeterministicPartialOperationalSystem State Action View) :
    List Action → State → OperationalTrace View → Prop where
  | terminal (state : State) :
      trace M [] state (.terminal (M.observe state))
  | refused {state : State} {action : Action} {rest : List Action}
      (hRefused :
        Evidence.admitsOperation (M.permission state action) ≠ true) :
      trace M (action :: rest) state
        (.refused (M.observe state) (M.permission state action))
  | unavailable {state : State} {action : Action} {rest : List Action}
      (hAdmitted :
        Evidence.admitsOperation (M.permission state action) = true)
      (hNoSuccessor :
        ∀ next, ¬ M.transition state action next) :
      trace M (action :: rest) state
        (.unavailable (M.observe state) (M.permission state action))
  | performed {state : State} {action : Action} {rest : List Action}
      (next : State) (continuation : OperationalTrace View)
      (hAdmitted :
        Evidence.admitsOperation (M.permission state action) = true)
      (hSuccessor : M.transition state action next)
      (hContinuation : trace M rest next continuation) :
      trace M (action :: rest) state
        (.performed (M.observe state) (M.permission state action) continuation)

/--
Every finite action word has at least one possible operational trace.

This prevents universal ("must") properties from becoming true merely because
the relation of possible traces is empty. The proof uses classical choice to
select one successor when one exists; it makes no finite-branching assumption.
-/
theorem trace_exists
    (M : NondeterministicPartialOperationalSystem State Action View) :
    ∀ actions state, ∃ result, M.trace actions state result := by
  classical
  intro actions
  induction actions with
  | nil =>
      intro state
      exact ⟨.terminal (M.observe state), trace.terminal state⟩
  | cons action rest ih =>
      intro state
      let permission := M.permission state action
      by_cases hAdmitted : Evidence.admitsOperation permission = true
      · by_cases hHasSuccessor : ∃ next, M.transition state action next
        · obtain ⟨next, hSuccessor⟩ := hHasSuccessor
          obtain ⟨continuation, hContinuation⟩ := ih next
          exact ⟨.performed (M.observe state) permission continuation,
            trace.performed next continuation hAdmitted hSuccessor hContinuation⟩
        · have hNoSuccessor :
              ∀ next, ¬ M.transition state action next := by
            intro next hNext
            exact hHasSuccessor ⟨next, hNext⟩
          exact ⟨.unavailable (M.observe state) permission,
            trace.unavailable hAdmitted hNoSuccessor⟩
      · exact ⟨.refused (M.observe state) permission,
          trace.refused hAdmitted⟩

/--
May satisfaction: at least one possible execution completes and satisfies
the task. The task can inspect the complete evidence-bearing trace.
-/
def maySatisfy
    (M : NondeterministicPartialOperationalSystem State Action View)
    (actions : List Action) (state : State)
    (task : OperationalTrace View → Prop) : Prop :=
  ∃ result, M.trace actions state result ∧ result.satisfies task

/--
Must satisfaction: every possible execution completes and satisfies the task.

A single refused or unavailable branch falsifies a must claim, even when
another branch successfully completes the task.
-/
def mustSatisfy
    (M : NondeterministicPartialOperationalSystem State Action View)
    (actions : List Action) (state : State)
    (task : OperationalTrace View → Prop) : Prop :=
  ∀ result, M.trace actions state result → result.satisfies task



/--
A successful execution branch for a finite action word.

Unlike trace, executes records only branches in which every operation was
admitted and every selected transition has a successor. Nondeterministic
branching is represented by the multiple possible derivations of this relation.
-/
inductive executes
    (M : NondeterministicPartialOperationalSystem State Action View) :
    List Action → State → State → Prop where
  | nil (state : State) :
      executes M [] state state
  | step {state : State} {action : Action} {rest : List Action}
      (next final : State)
      (hAdmitted :
        Evidence.admitsOperation (M.permission state action) = true)
      (hSuccessor : M.transition state action next)
      (hContinuation : executes M rest next final) :
      executes M (action :: rest) state final

/--
An operational invariant is preserved by every admitted successor, not only
by one selected deterministic transition.
-/
structure OperationalInvariant
    (M : NondeterministicPartialOperationalSystem State Action View) where
  holds : State → Prop
  transition_preserves :
    ∀ state action next,
      holds state →
      Evidence.admitsOperation (M.permission state action) = true →
      M.transition state action next →
      holds next

/--
Every successful branch of every finite action word preserves the invariant.

The final state is universally quantified by the execution relation: the
theorem applies independently to every possible nondeterministic path.
-/
theorem invariant_preserved_by_every_successful_branch
    (M : NondeterministicPartialOperationalSystem State Action View)
    (I : M.OperationalInvariant) :
    ∀ {actions initial final},
      I.holds initial →
      M.executes actions initial final →
      I.holds final := by
  intro actions
  induction actions with
  | nil =>
      intro initial final hInitial hExecution
      cases hExecution
      exact hInitial
  | cons action rest ih =>
      intro initial final hInitial hExecution
      cases hExecution with
      | step next final hAdmitted hSuccessor hContinuation =>
          apply ih (initial := next) (final := final)
          · exact I.transition_preserves initial action next
              hInitial hAdmitted hSuccessor
          · exact hContinuation



/--
Must satisfaction implies may satisfaction.

The proof uses trace_exists to rule out an empty set of possible branches.
This is the formal non-vacuity bridge between the universal and existential
modalities.
-/
theorem mustSatisfy_implies_maySatisfy
    (M : NondeterministicPartialOperationalSystem State Action View)
    (actions : List Action) (state : State)
    (task : OperationalTrace View → Prop)
    (hMust : M.mustSatisfy actions state task) :
    M.maySatisfy actions state task := by
  obtain ⟨result, hTrace⟩ := M.trace_exists actions state
  exact ⟨result, hTrace, hMust result hTrace⟩

/--
A may-task can hold while its must-task fails when another possible branch
does not complete. This establishes a general separation of the modalities.
-/
theorem maySatisfy_not_must_of_incomplete_branch
    (M : NondeterministicPartialOperationalSystem State Action View)
    (actions : List Action) (state : State)
    (task : OperationalTrace View → Prop)
    (hMay : M.maySatisfy actions state task)
    {blocked : OperationalTrace View}
    (hBlocked : M.trace actions state blocked)
    (hIncomplete : ¬ OperationalTrace.completes blocked) :
    M.maySatisfy actions state task ∧
      ¬ M.mustSatisfy actions state task := by
  refine ⟨hMay, ?_⟩
  intro hMust
  exact hIncomplete (hMust blocked hBlocked).1

/-- May future equivalence: the same tasks are achievable on at least one branch. -/
def mayEquivalent
    (M : NondeterministicPartialOperationalSystem State Action View)
    (left right : State) : Prop :=
  ∀ actions task,
    M.maySatisfy actions left task ↔
      M.maySatisfy actions right task

/-- Must future equivalence: the same tasks hold on every possible branch. -/
def mustEquivalent
    (M : NondeterministicPartialOperationalSystem State Action View)
    (left right : State) : Prop :=
  ∀ actions task,
    M.mustSatisfy actions left task ↔
      M.mustSatisfy actions right task

/-- Both existential and universal future-task semantics are preserved. -/
def mayMustEquivalent
    (M : NondeterministicPartialOperationalSystem State Action View)
    (left right : State) : Prop :=
  M.mayEquivalent left right ∧ M.mustEquivalent left right

/--
A setoid relation is an operational bisimulation when equivalent states have
the same current observation and permission evidence, and every admitted
successor of either state can be matched by a related successor of the other.

This is the congruence obligation that makes a branching action descend to a
quotient. It is stronger than equality of present observations or equality of
one-step may outcomes.
-/
def IsOperationalBisimulation
    (M : NondeterministicPartialOperationalSystem State Action View)
    (R : Setoid State) : Prop :=
  ∀ left right, R.r left right →
    M.observe left = M.observe right ∧
    ∀ action,
      M.permission left action = M.permission right action ∧
      (Evidence.admitsOperation (M.permission left action) = true →
        (∀ nextLeft, M.transition left action nextLeft →
          ∃ nextRight,
            M.transition right action nextRight ∧ R.r nextLeft nextRight) ∧
        (∀ nextRight, M.transition right action nextRight →
          ∃ nextLeft,
            M.transition left action nextLeft ∧ R.r nextLeft nextRight))

/--
A proof-carrying operational quotient.

The supplied equivalence relation is not trusted merely because it is an
equivalence relation: the certificate must also prove that it is a
bisimulation for the actual observations, evidence, and transition relation.
-/
structure OperationalBisimulationCertificate
    (M : NondeterministicPartialOperationalSystem State Action View) where
  equivalence : Setoid State
  bisimulation : M.IsOperationalBisimulation equivalence

namespace OperationalBisimulationCertificate

variable {M : NondeterministicPartialOperationalSystem State Action View}
variable (Q : OperationalBisimulationCertificate M)

/-- The quotient state space certified by Q. -/
abbrev QuotientState := Quotient Q.equivalence

/--
One-step matching of complete trace branches.

For related source states, every left-side possible trace has an exactly
equal right-side trace. The reverse direction follows by symmetry of the
certified setoid relation.
-/
theorem trace_matches
    {left right : State}
    (hRelated : Q.equivalence.r left right)
    (actions : List Action)
    {leftTrace : OperationalTrace View}
    (hLeft : M.trace actions left leftTrace) :
    ∃ rightTrace,
      M.trace actions right rightTrace ∧ rightTrace = leftTrace := by
  revert left right hRelated leftTrace
  induction actions with
  | nil =>
      intro left right hRelated leftTrace hTrace
      cases hTrace
      obtain ⟨hObserve, _⟩ := Q.bisimulation left right hRelated
      exact ⟨.terminal (M.observe right),
        trace.terminal right,
        by simp [hObserve]⟩
  | cons action rest ih =>
      intro left right hRelated leftTrace hTrace
      cases hTrace with
      | refused hRefused =>
          obtain ⟨hObserve, hActions⟩ :=
            Q.bisimulation left right hRelated
          obtain ⟨hPermission, _⟩ := hActions action
          have hRefusedRight :
              Evidence.admitsOperation (M.permission right action) ≠ true := by
            simpa [hPermission] using hRefused
          exact ⟨.refused (M.observe right) (M.permission right action),
            trace.refused hRefusedRight,
            by simp [hObserve, hPermission]⟩
      | unavailable hAdmitted hNoSuccessor =>
          obtain ⟨hObserve, hActions⟩ :=
            Q.bisimulation left right hRelated
          obtain ⟨hPermission, hMatch⟩ := hActions action
          have hAdmittedRight :
              Evidence.admitsOperation (M.permission right action) = true := by
            simpa [hPermission] using hAdmitted
          obtain ⟨_hForward, hBackward⟩ := hMatch hAdmitted
          have hNoSuccessorRight :
              ∀ nextRight, ¬ M.transition right action nextRight := by
            intro nextRight hNextRight
            obtain ⟨nextLeft, hNextLeft, _hRelatedNext⟩ :=
              hBackward nextRight hNextRight
            exact hNoSuccessor nextLeft hNextLeft
          exact ⟨.unavailable (M.observe right) (M.permission right action),
            trace.unavailable hAdmittedRight hNoSuccessorRight,
            by simp [hObserve, hPermission]⟩
      | performed nextLeft leftContinuation hAdmitted hSuccessor hContinuation =>
          obtain ⟨hObserve, hActions⟩ :=
            Q.bisimulation left right hRelated
          obtain ⟨hPermission, hMatch⟩ := hActions action
          have hAdmittedRight :
              Evidence.admitsOperation (M.permission right action) = true := by
            simpa [hPermission] using hAdmitted
          obtain ⟨hForward, _hBackward⟩ := hMatch hAdmitted
          obtain ⟨nextRight, hSuccessorRight, hRelatedNext⟩ :=
            hForward nextLeft hSuccessor
          obtain ⟨rightContinuation, hRightContinuation, hContinuationEq⟩ :=
            @ih nextLeft nextRight hRelatedNext leftContinuation hContinuation
          exact ⟨.performed (M.observe right) (M.permission right action)
              rightContinuation,
            trace.performed nextRight rightContinuation hAdmittedRight hSuccessorRight hRightContinuation,
            by simp [hObserve, hPermission, hContinuationEq]⟩

/-- Bisimulation preserves all may-satisfaction queries. -/
theorem maySatisfy_iff
    {left right : State}
    (hRelated : Q.equivalence.r left right)
    (actions : List Action)
    (task : OperationalTrace View → Prop) :
    M.maySatisfy actions left task ↔
      M.maySatisfy actions right task := by
  constructor
  · rintro ⟨leftTrace, hLeftTrace, hSatisfied⟩
    obtain ⟨rightTrace, hRightTrace, hTraceEq⟩ :=
      Q.trace_matches hRelated actions hLeftTrace
    exact ⟨rightTrace, hRightTrace, by simpa [hTraceEq] using hSatisfied⟩
  · rintro ⟨rightTrace, hRightTrace, hSatisfied⟩
    obtain ⟨leftTrace, hLeftTrace, hTraceEq⟩ :=
      Q.trace_matches (Q.equivalence.symm hRelated) actions hRightTrace
    exact ⟨leftTrace, hLeftTrace, by simpa [hTraceEq] using hSatisfied⟩

/-- Bisimulation preserves all must-satisfaction queries. -/
theorem mustSatisfy_iff
    {left right : State}
    (hRelated : Q.equivalence.r left right)
    (actions : List Action)
    (task : OperationalTrace View → Prop) :
    M.mustSatisfy actions left task ↔
      M.mustSatisfy actions right task := by
  constructor
  · intro hMust rightTrace hRightTrace
    obtain ⟨leftTrace, hLeftTrace, hTraceEq⟩ :=
      Q.trace_matches (Q.equivalence.symm hRelated) actions hRightTrace
    have hSatisfied := hMust leftTrace hLeftTrace
    simpa [hTraceEq] using hSatisfied
  · intro hMust leftTrace hLeftTrace
    obtain ⟨rightTrace, hRightTrace, hTraceEq⟩ :=
      Q.trace_matches hRelated actions hLeftTrace
    have hSatisfied := hMust rightTrace hRightTrace
    simpa [hTraceEq] using hSatisfied

/-- A certified quotient preserves existential future-task behaviour. -/
theorem bisimulation_preserves_may
    {left right : State}
    (hRelated : Q.equivalence.r left right) :
    M.mayEquivalent left right := by
  intro actions task
  exact Q.maySatisfy_iff hRelated actions task

/-- A certified quotient preserves universal future-task behaviour. -/
theorem bisimulation_preserves_must
    {left right : State}
    (hRelated : Q.equivalence.r left right) :
    M.mustEquivalent left right := by
  intro actions task
  exact Q.mustSatisfy_iff hRelated actions task

/--
The set of successor equivalence classes for one action.

If evidence does not admit the operation, the set is empty. If support-only
evidence admits the operation but no successor exists, the set is also empty;
the evidence coordinate in quotientAction keeps these two outcomes distinct.
-/
def successorClasses
    (action : Action) (state : State) : Set Q.QuotientState :=
  { target |
      Evidence.admitsOperation (M.permission state action) = true ∧
      ∃ next, M.transition state action next ∧
        target = Quotient.mk Q.equivalence next }

/-- Bisimilar representatives have exactly the same successor-class set. -/
theorem successorClasses_eq
    (action : Action) {left right : State}
    (hRelated : Q.equivalence.r left right) :
    Q.successorClasses action left =
      Q.successorClasses action right := by
  apply Set.ext
  intro target
  obtain ⟨_hObserve, hActions⟩ :=
    Q.bisimulation left right hRelated
  obtain ⟨hPermission, hMatch⟩ := hActions action
  constructor
  · rintro ⟨hAdmitted, nextLeft, hSuccessorLeft, hTarget⟩
    have hAdmittedRight :
        Evidence.admitsOperation (M.permission right action) = true := by
      simpa [hPermission] using hAdmitted
    obtain ⟨hForward, _hBackward⟩ := hMatch hAdmitted
    obtain ⟨nextRight, hSuccessorRight, hRelatedNext⟩ :=
      hForward nextLeft hSuccessorLeft
    refine ⟨hAdmittedRight, nextRight, hSuccessorRight, ?_⟩
    calc
      target = Quotient.mk Q.equivalence nextLeft := hTarget
      _ = Quotient.mk Q.equivalence nextRight :=
        Quotient.sound hRelatedNext
  · rintro ⟨hAdmitted, nextRight, hSuccessorRight, hTarget⟩
    have hAdmittedLeft :
        Evidence.admitsOperation (M.permission left action) = true := by
      simpa [hPermission] using hAdmitted
    obtain ⟨_hForward, hBackward⟩ := hMatch hAdmittedLeft
    obtain ⟨nextLeft, hSuccessorLeft, hRelatedNext⟩ :=
      hBackward nextRight hSuccessorRight
    refine ⟨hAdmittedLeft, nextLeft, hSuccessorLeft, ?_⟩
    calc
      target = Quotient.mk Q.equivalence nextRight := hTarget
      _ = Quotient.mk Q.equivalence nextLeft :=
        (Quotient.sound hRelatedNext).symm

/--
The quotient action returns the exact permission evidence and the set of
possible successor classes. It is independent of the chosen representative.
-/
def quotientAction
    (action : Action) :
    Q.QuotientState → Evidence × Set Q.QuotientState :=
  Quotient.lift
    (fun state =>
      (M.permission state action, Q.successorClasses action state))
    (by
      intro left right hRelated
      obtain ⟨_hObserve, hActions⟩ :=
        Q.bisimulation left right hRelated
      obtain ⟨hPermission, _hMatch⟩ := hActions action
      exact Prod.ext hPermission (Q.successorClasses_eq action hRelated))

/-- The quotient action agrees with its source operation on every representative. -/
@[simp] theorem quotientAction_mk
    (action : Action) (state : State) :
    Q.quotientAction action (Quotient.mk Q.equivalence state) =
      (M.permission state action, Q.successorClasses action state) := by
  rfl

end OperationalBisimulationCertificate

end NondeterministicPartialOperationalSystem

end VLMath
