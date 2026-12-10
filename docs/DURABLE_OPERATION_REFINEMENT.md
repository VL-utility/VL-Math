# Durable Operation Refinement and Replay

## Purpose

This module formalizes a receiver-side transaction contract for an operation
whose result is chosen from an allowed result relation.

It connects the nondeterministic operational specification to the durable
receiver patterns already present in FileVisor, The Virtual Layer, and E-CPU.
The formal model is abstract: it does not implement a journal, filesystem,
cryptographic signature, process manager, or host effect. It defines what an
implementation must preserve.

The implementation is in `VLMath/Core/DurableOperationRefinement.lean`.

## 1. One immutable request binding

A `DurableOperationSpec` binds a request to:

- an operation identity;
- a descriptor identifying the semantic operation and its inputs;
- an allowed-result relation;
- a verifier for the intent-persistence receipt;
- a verifier for the receiver's effect receipt;
- a deterministic constructor for the commit receipt.

The request is an immutable parameter of the phase machine. Every phase is
therefore indexed by the same request, operation identity, and descriptor.
There is no transition that substitutes another request after preparation.

The companion `DurableRequest.compatible` relation states the idempotency
rule: two requests with the same operation identity are compatible only when
their descriptors agree. Reusing an identity for a different descriptor is a
conflict, not a retry.

## 2. Durable lifecycle

For a request (r), the phase machine is:

[
	ext{Unprepared}
ightarrow
	ext{IntentPersisted}
ightarrow
	ext{EffectApplied}
ightarrow
	ext{Committed}
ightarrow
	ext{Published}.
]

Each step has a precise witness:

| Phase transition | Required evidence |
| --- | --- |
| Unprepared → IntentPersisted | Verified intent receipt |
| IntentPersisted → EffectApplied | Allowed result and verified receiver effect receipt |
| EffectApplied → Committed | Deterministically constructed commit receipt bound to the exact request, intent, result, and effect receipt |
| Committed → Published | The same result and commit receipt, without changing either |

The `DurableOperationStep` relation contains only these transitions.
`durableOperationStep_rank_increases` proves every legal transition strictly
increases the lifecycle rank. There is no transition from committed or
published back to a prepared/effect-applied stage, and there is no second
effect-application transition from an already effect-applied stage.

The selected result must satisfy the specification's `allowedResult`
relation. It cannot be replaced during commit or publication. The commit
receipt is generated from the original request, the persisted intent receipt,
the selected result, and the verified effect receipt.

## 3. Recovery and publication

`DurableOperationPhase.recover` exposes a recovered operation only from
Committed or Published.

The recovery envelope returns the exact:

- operation identity;
- descriptor;
- selected result;
- effect receipt;
- commit receipt.

The theorems `recover_committed` and
`recover_published_eq_committed` prove that publication does not alter the
committed result or receipt. `publish_published_idempotent` proves that
repeating publication after the Published phase returns the same phase.

An IntentPersisted phase and an EffectApplied-but-uncommitted phase do not
expose a recoverable published result. The latter is a deliberate transaction
boundary: an effect may have occurred, but without a commit receipt the
abstract protocol does not claim the result is durably committed or safe to
replay. The external effect owner must resolve that cut through its own
durable effect ledger or idempotency contract. The theorem does not claim
exactly-once execution of arbitrary physical side effects.

## 4. Relation to nondeterministic operational semantics

The allowed-result relation is intended to be instantiated from the
nondeterministic operational system's admitted successor relation.

For a source state (s), action (a), and possible successor (s'), a
natural instance is:

[
operatorname{Allowed}(s,a,s')
iff
operatorname{Admits}(P(s,a))
land
Delta(s,a,s').
]

The module provides the adapter predicate
`NondeterministicDurableBridge.admittedSuccessorResult` for this case:

\[
\operatorname{Allowed}(s,a,s')
\iff
\operatorname{Admits}(P(s,a))
\land
\Delta(s,a,s').
\]

A receiver may select one such successor as the operation result. The
durable lifecycle then binds that selected result to a receipt. This does not
collapse the specification's other possible successors: the nondeterministic
system still describes the set of allowed outcomes; the durable record
describes one receiver-selected, committed outcome for one operation
identity.

This is the refinement boundary between *what may happen* and *what this
receiver committed*.

## 5. Cross-repository mapping

- **FileVisor:** `OperationLedger` implements prepare, commit, and publish
  for pure operations. Its content-addressed result artifact and journal
  recovery instantiate the result/receipt/replay side of this contract.
- **The Virtual Layer:** its authority path requires intent persistence
  before effect and receipt commitment after effect. Receiver-owned
  admission, effect ledgers, and CAS epochs supply the concrete authority
  that verifies the abstract effect witness.
- **E-CPU:** durable seed-commit journals bind request identity, fingerprint,
  result, and host snapshot in a hash-chained fsynced record. Receiver-only
  recovery tests exercise replay after a committed effect without re-entering
  the replacement backend.
- **VL-Math nondeterministic operational quotient:** supplies the allowed
  successor relation from which the request's allowed-result predicate can
  be instantiated.
- **Structural-Vision and FileVisor observation receipts:** can populate the
  request descriptor and effect/observation evidence. Their source identity
  and evidence scope remain the responsibility of the concrete receipt
  verifier.

The formal specification does not assert that these repositories already
share one wire format or transaction implementation. It provides a common
mathematical contract for an eventual adapter layer.

## 6. Exact scope and remaining obligations

The current model establishes:

1. request identity and descriptor remain fixed throughout one phase machine;
2. an effect witness can be recorded only for an allowed result;
3. the effect witness must satisfy the supplied verifier;
4. a commit receipt is deterministically bound to the request and selected result;
5. publication preserves the result and receipt;
6. recovery exposes the same committed result before or after publication;
7. pre-commit states do not masquerade as committed results;
8. legal lifecycle steps strictly advance phase.

It does not prove the external verifier is authentic, that the intent receipt
was physically fsynced, that the effect happened exactly once, that a journal
resists malicious rollback, or that a published result reached a particular
client. Those are implementation and authority obligations.

For pure computation, a receiver can persist the selected result and then
commit/publish it without repeating an external effect. For physical or
otherwise non-idempotent effects, the effect owner must provide an independent
durable idempotency/receipt protocol. A crash after effect and before commit
cannot be solved by the abstract state machine alone.

The next integration step is to define a concrete typed adapter from the
NondeterministicPartialOperationalSystem successor relation into this request
specification, then compare its receipt contract with FileVisor's result
artifacts and The Virtual Layer's receiver-owned EffectLedger.
