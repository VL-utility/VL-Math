# Evidence-Preserving Partial Operational Quotients

## Result

This module extends the future-observer kernel from total deterministic transitions to **partial operational transitions whose admission is evidence-valued**.

The formal development is generic in three independent types:

- the source state space;
- the action alphabet;
- the observer's view space.

There is no fixed state count, action count, or observation horizon. The equivalence relation quantifies over every finite action word. It therefore does not depend on a hand-enumerated state fixture.

The implementation is in `VLMath/Core/OperationalQuotient.lean`.

## Why a new quotient is needed

A quotient by present observations can merge two states that look the same now but behave differently after a later operation. The existing `FutureObserver` development repairs this for total deterministic actions by closing the observer family under every finite action continuation.

A second gap appears at an operational boundary. An attempted operation may be:

1. not admitted because its evidence is absent, refuting, or conflicting;
2. admitted by the declared evidence rule but have no successor in the partial transition relation;
3. admitted and produce a successor.

Those are different system outcomes. A Boolean result or a quotient that stores only the resulting state can lose the reason an operation did not proceed. The new trace keeps the full evidence value and the partial-transition outcome.

## Evidence admission

The admission predicate is deliberately explicit:

\[
\operatorname{admits}(e)
\iff
e.supports = \mathrm{true}
\land
e.refutes = \mathrm{false}.
\]

This selects exactly the support-only state of the four-valued evidence algebra.

The evidence payload is retained even when admission fails. Thus neither, refutation-only, and conflict all stop execution, but they remain distinguishable records. This predicate is a formal admission policy, not a source-authentication protocol, cryptographic identity check, or receiver-owned execution capability.

## Operational trace

For a system \(M=(O,P,T)\), with observation \(O\), permission evidence \(P\), and partial transition \(T : X\times A\to\operatorname{Option}(X)\), a finite action word is evaluated as an observation trace.

At each operation:

- non-admitted evidence produces `refused(view, evidence)`;
- admitted evidence and no successor produce `unavailable(view, evidence)`;
- admitted evidence and a successor produce `performed(view, evidence, continuation)`.

The empty word produces `terminal(view)`.

The trace stops at the first refused or unavailable operation. The evidence and current view are part of the trace at every operation boundary. Successful continuation begins at the successor state.

The formal object is not a scheduler policy or a runtime implementation. It is the observable operational semantics that any such implementation can be checked against.

## Future operational equivalence

Two source states are equivalent exactly when every finite action word produces equal traces:

\[
x\sim_M y
\iff
\forall w\in A^*,
\quad
\operatorname{trace}_M(x,w)
=
\operatorname{trace}_M(y,w).
\]

Because traces include the current view, permission evidence, refusal/unavailability distinction, and the successful continuation, this relation preserves all of those distinctions over every finite declared continuation.

The quotient is:

\[
X_M = X / {\sim_M}.
\]

This is the behavior quotient induced by the declared partial operational system and observer. It is not assumed finite or computationally cheap.

## Main descent result

For every declared action \(a\), the quotient action is defined as:

\[
\overline{T}_a([x])
=
\left(
P(x,a),
\begin{cases}
[T(x,a)] & \text{if } P(x,a) \text{ is admitted and } T(x,a) \text{ exists},\\
\varnothing & \text{otherwise}.
\end{cases}
\right)
\]

The first coordinate preserves the exact four-valued permission evidence. The second coordinate is absent when admission fails or when the partial transition has no successor. Because the evidence is retained, those two reasons are not conflated.

The theorem `quotientAction_respects` proves representative independence. Consequently `quotientAction` is a well-defined function on the quotient, and `quotientAction_mk` states that it agrees with the source operation on every representative.

The key lemma `successor_equivalent_of_futureEquivalent` proves that equivalent states cannot disagree about the existence of an admitted successor; when successors exist, those successors are future-equivalent. It is the operational analogue of action compatibility in the total-transition future observer.

## Invariant preservation

An `OperationalInvariant` is a separate contract over source states. It requires every admitted successful transition to preserve the invariant.

The theorem `invariant_preserved_by_run` then proves that any finite action word that completes successfully preserves the invariant from its initial to final state.

This separation is intentional:

- evidence admission does not prove invariant preservation;
- invariant preservation does not authenticate evidence;
- a modeled successor does not prove a host-side effect was committed;
- a quotient does not replace receiver-owned authority or durable recovery.

A runtime adapter must supply the evidence and transition witnesses that connect the abstract contract to its actual execution path.

## Cross-repository placement

The construction is designed to compose with existing work rather than introduce a second runtime:

- **VL-Math / `FutureObserver` and `TimeVaryingFutureObserver`:** the existing total-transition and evolving-observer kernels remain intact. The new module gives a partial, evidence-carrying operational counterpart.
- **In-Formation-Space / PIX-003:** action-conditioned visual sufficiency demonstrated that present-frame equality need not preserve later action outcomes. Here the same principle is lifted from visual states to arbitrary observers and action systems.
- **Structural-Vision:** adapters, Ground identities, receipts, and resource vectors can provide the concrete evidence and observations for an instance of this contract. This module does not replace those source-linked records.
- **FileVisor:** its journal, checkpoints, and idempotent operation ledger provide a durable realizer path. An abstract `performed` trace is not itself proof that FileVisor committed an external effect.
- **E-CPU and The Virtual Layer:** receiver-owned admission, effect ledgers, and execution paths remain the authorities for actual state changes. The formal quotient describes which operational distinctions may be safely abstracted.
- **R-CPU:** signal admission and refusal can supply evidence-valued observations, but the predicate here does not certify calibration or physical-source identity.
- **Navigable-Compute and Algosolve:** candidate discovery and solver routing can propose operations; this quotient provides a semantics-preservation condition for the admitted partial operations.

## Assumptions and exact limits

The current construction assumes:

- deterministic partial transitions: each state/action pair has at most one declared successor;
- a fixed source-state carrier, action type, and observer-view type;
- a fixed observation function and fixed permission evidence function for the system instance;
- finite action words, quantified without a fixed maximum length;
- an explicitly supplied invariant-preservation contract.

It does not yet formalize nondeterministic or probabilistic transitions, time-varying observer families, changing state carriers, authenticated evidence acquisition, costs, concurrency, or receiver-owned effect commit. In particular, it does not claim that every infinite system has a finite quotient or that computing the quotient is tractable.

The deterministic partial result is the required foundation before extending to branching operational semantics. A nondeterministic generalization must state whether equivalence preserves may-behaviour, must-behaviour, or both; simply replacing `Option` with a set would leave that semantic choice unresolved.
