# Nondeterministic May/Must Operational Quotients

## Purpose

This development extends the evidence-preserving partial operational system to
**genuine branching transitions**.

A deterministic partial transition has at most one declared successor for a
state/action pair. A nondeterministic transition is a relation: the same
state/action pair may have no successor, one successor, or arbitrarily many
successors. The relation need not be decidable or finitely branching.

The formalization separates two questions:

- **May:** does at least one possible execution complete the task?
- **Must:** does every possible execution complete the task?

A successful branch does not establish a must-property when another possible
branch refuses, becomes unavailable, or fails the task.

## 1. Nondeterministic operational system

A system is a triple of typed functions/relations:

\[
M=(O,P,\Delta)
\]

where:

- \(O:X\to V\) is the observer;
- \(P:X\times A\to E\) returns four-valued permission evidence;
- \(\Delta\subseteq X\times A\times X\) is the successor relation.

There is no cardinality restriction on the state or action types, and no
finite-branching requirement on \(\Delta\).

The existing evidence policy admits only support-only evidence:

\[
\operatorname{admits}(e)=
e.supports\land\neg e.refutes.
\]

A refused operation is not allowed to use any successor edges. An admitted
operation with no successor is unavailable. An admitted operation with one or
more successors branches over every declared successor.

## 2. Operational traces

The module VLMath/Core/NondeterministicOperationalQuotient.lean reuses the
existing OperationalTrace datatype. Its trace relation describes one possible
branch through a finite action word.

A trace records, at each attempted operation:

- the observer's current view;
- the exact permission evidence;
- whether the operation was refused, unavailable, or performed;
- the continuation trace, when a successor was selected.

For an admitted state/action pair with successors, each successor yields a
separate possible continuation. If there are no successors, the branch
terminates with an unavailable outcome.

The theorem trace_exists proves that every finite action word has at least
one possible trace. The proof uses classical choice to select a successor when
one exists. It does not assume that all successors can be enumerated.

## 3. May and must task semantics

A task is a predicate over the complete evidence-bearing operational trace:

\[
\Phi: \operatorname{OperationalTrace}(V)\to\operatorname{Prop}.
\]

A trace satisfies a task only if the trace completes and the task accepts the
whole trace. Thus a refusal or unavailable leaf cannot satisfy a completion
task, and a task may inspect intermediate views and permission evidence.

For an action word \(w\):

\[
\operatorname{May}(M,x,w,\Phi)
\iff
\exists \rho,\;
\operatorname{Trace}(M,x,w,\rho)
\land
\operatorname{Completes}(\rho)
\land
\Phi(\rho).
\]

\[
\operatorname{Must}(M,x,w,\Phi)
\iff
\forall \rho,\;
\operatorname{Trace}(M,x,w,\rho)
\Rightarrow
(\operatorname{Completes}(\rho)\land\Phi(\rho)).
\]

The non-emptiness theorem matters: without trace_exists, the universal
definition could hold vacuously if no traces existed.

These are distinct modalities, not two names for ordinary transition
reachability. One successful branch establishes a may-property. A single
unsuccessful or task-violating branch defeats the corresponding must-property.

The Lean theorems make the relationship exact:

- mustSatisfy_implies_maySatisfy uses trace_exists to prove that must
  satisfaction cannot hold vacuously over an empty branch set;
- maySatisfy_not_must_of_incomplete_branch proves that a task may be
  achievable while the corresponding must claim fails whenever another
  possible branch does not complete.


The relations mayEquivalent and mustEquivalent compare all finite action
words and all trace tasks under their respective modalities.
mayMustEquivalent packages both conditions without identifying them.

## 4. Invariants across every successful branch

The new relation executes records a successful path from an initial state to
a final state. Its derivations branch over every successor admitted by the
transition relation.

An OperationalInvariant supplies a preservation obligation for each
admitted successor. The theorem
invariant_preserved_by_every_successful_branch proves that every final state
reachable by any successful finite branch satisfies the invariant whenever
the initial state does.

This is stronger than checking one selected path. The final state is
universally quantified by the execution relation, so no nondeterministic
successor can be omitted from the preservation argument.

Refused and unavailable branches do not produce a successful final state.
Their failure remains visible in the operational trace and defeats a must
completion task.

## 5. Why trace equivalence alone is insufficient for a quotient

For nondeterministic transitions, matching one successful trace is not enough
to define a quotient transition. The quotient must preserve the entire
successor branching structure.

A relation \(R\), packaged as a Lean Setoid, is an operational bisimulation
when related states satisfy all of the following:

1. Their current observer values are equal.
2. Their exact permission evidence is equal for every action.
3. If an action is admitted, each successor of the first state has a related
   matching successor of the second.
4. The same matching condition holds in the reverse direction.

The two matching directions preserve both possible and unavoidable
operational distinctions. In particular, an admitted action is unavailable
on one representative exactly when it is unavailable on the other.

This is deliberately a certificate contract. A proposed compression must
supply an equivalence relation and prove that the actual transition relation
respects it. A merely observationally plausible partition is not accepted as
a quotient.

## 6. Trace preservation

OperationalBisimulationCertificate.trace_matches proves that every
possible finite trace from one representative has an exactly equal trace from
the other representative. Setoid symmetry provides the reverse direction.

The exact trace equality preserves every intermediate view, every evidence
value, every refusal/unavailability outcome, and every branch continuation.

From this result, the development proves:

- maySatisfy_iff: bisimilar representatives agree on every may-task query;
- mustSatisfy_iff: bisimilar representatives agree on every must-task query;
- bisimulation_preserves_may: every certified equivalence class preserves
  the complete may-future task semantics;
- bisimulation_preserves_must: every certified equivalence class preserves
  the complete must-future task semantics.

## 7. The branching quotient action

For a certified equivalence \(R\), the successor-class set for state \(x\)
and action \(a\) is:

\[
\operatorname{Succ}_R(x,a)=
\left\{
[y]_R\;\middle|\;
\operatorname{admits}(P(x,a))
\land
\Delta(x,a,y)
\right\}.
\]

If evidence does not admit the operation, the set is empty. The quotient
action returns a pair:

\[
\overline{A}_a([x])=
\left(P(x,a),\operatorname{Succ}_R(x,a)\right).
\]

The exact evidence coordinate distinguishes a refusal from an admitted but
unavailable operation, even though both have an empty successor set.

successorClasses_eq proves that bisimilar representatives have exactly the
same successor-class set. quotientAction therefore descends to the
equivalence quotient, with quotientAction_mk giving its representative law.

This is the main branching quotient result: a candidate state compression is
accepted only when it preserves the observable state, the operation evidence,
and the complete set of possible successor classes.

## 8. Cross-repository connection

- **VL-Math:** the existing deterministic partial quotient remains the
  deterministic foundation. This module supplies the relational transition
  counterpart and modal may/must task semantics.
- **In-Formation-Space / PIX-003:** action-conditioned visual sufficiency
  motivates preserving distinctions that emerge only under later actions.
  A nondeterministic visual or interactive Ground can now state both
  achievable and guaranteed future tasks.
- **Structural-Vision:** observation receipts and multi-observer views can
  instantiate the observer and evidence contracts. The bisimulation proof
  remains separate from receipt authenticity.
- **FileVisor:** a journalled operation can have multiple modeled outcomes,
  but this abstract trace does not itself prove that one outcome was durably
  committed. Replay, idempotency, and effect publication remain runtime
  obligations.
- **E-CPU / The Virtual Layer:** the successor relation can model competing
  admitted operational outcomes. Receiver-owned authority and commit remain
  the actual execution boundary.
- **R-CPU / Virtual-Ground-Interpreter:** signal interpretation can supply
  evidence and nondeterministic successor models; this development does not
  establish physical calibration or source authenticity.
- **Navigable-Compute / Algosolve:** search engines may propose quotient
  candidates or transition models. The Setoid and bisimulation certificate
  give an independent mathematical acceptance condition.

## 9. Scope and unresolved mathematics

The present formalization assumes:

- a fixed state carrier, action type, and observer-view type;
- a fixed evidence function and successor relation;
- deterministic permission evidence for each state/action pair;
- nondeterminism represented by a binary relation;
- finite action words, quantified without a fixed maximum length;
- a supplied setoid equivalence and a proof that it is an operational
  bisimulation.

It does not assume finite state spaces or finite branching, and it does not
provide an algorithm for discovering or minimizing an arbitrary bisimulation
quotient.

The next mathematical questions are:

1. Compare may/must task equivalence with operational bisimulation, including
   counterexamples where task equivalence is too weak to guarantee quotient
   congruence.
2. Extend the observer schedule and permission evidence to time-varying
   systems without losing the branching correspondence.
3. Formalize fairness and progress assumptions. A must-property over all
   finite traces is not a liveness guarantee for infinite executions.
4. Add resource and cost observations to branching transitions, preserving
   the distinction between possible, guaranteed, and budget-admissible
   outcomes.
5. Connect a finite verifier for candidate bisimulation certificates to the
   source-pinned Ground and receipt machinery in the runtime repositories.

No theorem in this module identifies metaphysical randomness. It formalizes
branching relative to a declared transition relation. Whether that relation
captures intrinsic physical randomness, missing information, concurrency, or
an incomplete model is a separate evidence and modeling question.
