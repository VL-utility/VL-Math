# Cross-repository dynamics: observation, structure, and verified computation

## Purpose

The recent AlgoSolve and FileVisor forks expose two complementary computational dynamics that should inform the Virtual Layer formalisation:

- **FileVisor** controls how external information is admitted, observed, revision-pinned, retained, and resumed.
- **AlgoSolve** transforms and searches mathematical state spaces, using exact algebraic reductions, continuous-time heuristics, invariant observables, and independently checked witnesses.

Structural Vision is the natural typed boundary between these layers. VL-Math should state the preservation, evidence, and verification laws that make their composition meaningful.

This document records existing code and tests separately from proposed formal work. The presence of an adapter or design contract is not evidence that every planned runtime capability is implemented.

## Latest fork developments (December 6, 2026)

The current fork heads add two relevant closed-loop improvements beyond the
initial integration map.

### AlgoSolve: robust calibration and parity-aware routing

Commit [1a37a62](https://github.com/VL-utility/Algosolve/commit/1a37a6263a09504048c8fb41ec3bfcefcb60d038)
adds several safeguards and routing behaviors:

- The routing feature extractor sanitizes non-finite telemetry and clamps
  selected geometric features to bounded ranges.
- The calibrator ignores non-finite elapsed-time samples and non-finite feature
  vectors, preventing invalid observations from poisoning its sufficient
  statistics.
- Calibration can be disabled without mutating the shared default calibrator;
  a regression test asserts that the update count remains unchanged.
- Obstruction telemetry adds a regime-conditioned penalty to the candidate
  routing score. A regression test checks that obstruction-tagged failures
  raise the score and can demote a calibrated but failing candidate.
- \`RadialCascade\` detects an \`XOR_PARITY_SHELL\` pattern in signed 3-variable
  constraints and routes that regime toward the exact GF(2)/CDCL strategy
  before the generic portfolio. A regression fixture checks an UNSAT case
  and verifies the returned solver result independently.
- Native kernels now provide a single-thread timing fallback when OpenMP is
  unavailable.

These changes make calibration safer and routing more structure-sensitive.
They do not turn predicted runtime, success probability, or obstruction
telemetry into proof. The verified solver result remains a separate contract
from the policy that chose which solver to run.

### FileVisor: restart recovery of a committed pure result

Commit [e62996b](https://github.com/VL-utility/FileVisor/commit/e62996b2570bb84d5a0a82db9ac271481d794b47)
strengthens \`tests/test_operations.py\`. The regression scenario now:
- commits a pure operation result;
- captures a journal checkpoint;
- appends an uncommitted tail event;
- closes and resumes the journal from the checkpoint;
- reconstructs the operation ledger from verified history;
- republishes the committed result; and
- reopens the journal and checks that the operation is published.

This is a useful executable test of the R0/R3 interaction: journal recovery
reconstructs the committed result without re-entering the original operation.
It remains scoped to the deterministic pure-operation ledger.

The repositories' current public heads expose these source changes and
regression tests. No passing CI result for either fork is claimed here; the
formal verification in this repository is independently checked through the
VL-Math Lean workflow.

## 1. The concrete composition already present

### FileVisor: qualified observation and continuity

FileVisor's Phase 1–9 foundations include bounded HTTPS range observation, source descriptors, revision pins, and observation receipts. The receipt binds the source and revision identity to an exact byte interval, payload digest, evidence scope, and resource accounting.

Its repository also contains an optional `filevisor.integrations.structural_vision` adapter. `build_bundle` converts one observed window into Structural Vision's canonical `SourceRef`, `RepresentationRef`, `GroundSpec`, `ObserverIntention`, `RealizerSpec`, and `ObservationReceipt`. The generated ground explicitly distinguishes byte identity from interpretation. The adapter self-verifies the resulting receipt.

There are other concrete seams:
- `integrations.ecpu` converts selected windows to evidence-linked candidate views without choosing their semantic interpretation.
- `integrations.duckdb` exposes a read-only range-backed filesystem and records receipts for reads; random-access queries require a strong source revision.
- `integrations.vli` serves admitted model-shard ranges using exact model revisions, source allowlists, strong validators, and bounded byte/request budgets.
- `integrations.vl64` adapts observations into VL-64 capture contracts.

The VLI model-range integration test exercises a first remote read followed by reuse from retained E-CPU/VL-I memory without another upstream request. This is a protocol and cache-reuse result over a deterministic synthetic shard; it is not a claim of full pretrained-model inference.

### FileVisor: durable session slices

The Phase 10 implementation plan is deliberately explicit about what exists:
- **R0 implemented:** append-only, receipt-chained journal, sparse index, verification, checkpoint boundary, and crash-safe prefix resume.
- **R1 first slice implemented:** SHA-256 content-addressed objects, bounded quota, revision-bound observation records, and opt-in retention.
- **R2 first slice implemented:** checkpoint envelope binding snapshot artifact, journal boundary, backend fingerprint, source pins, cursors, and logical time. Restore validates the envelope and requires caller-supplied fresh source pins; it does not deserialize interpreter state or perform network revalidation itself.
- **R3 first pure-operation slice implemented:** prepared / committed / published ledger, idempotent operation identity, result artifact, and replay without re-entering the operation.
- R4–R8 remain construction targets: composed consistent-cut restore, runtime API, crash fault matrix, consumer proof, and multi-host lineage.

The repository explicitly limits the operation ledger to deterministic operations. An append-only journal alone cannot make arbitrary external side effects exactly-once.

### AlgoSolve: dynamical search and exact reduction

The AlgoSolve strategy catalog includes `Perspective9`, a Virtual-Layer continuous-time dynamical SAT solver. Its implementation uses an adaptive Heun integrator over continuous spin-like variables and clause/rigidity state. A SAT candidate is thresholded and checked by the exact CNF model verifier before it is reported as verified. A failed flow reports obstruction/regime telemetry; failure to find a model is not an UNSAT proof.

AlgoSolve also contains exact finite-field Koopman machinery:
- A polynomial action on a finite Boolean state is pulled back to observables by composition.
- `build_koopman_closure` searches for a finite observable basis and records whether its closure is `exact` or truncated by dimension/term limits.
- Exact models expose finite-dimensional transition matrices and readouts, enabling long-horizon prediction and quotient-space navigation.
- `distill_koopman_invariants` computes a backward fixed-point subspace under the action pullbacks and extracts conservation laws.

Only the exact closure status justifies exact finite-dimensional prediction. Truncated modes are useful approximations or partial discoveries, not the same theorem.

AlgoSolve's `MetaLoop` provides another valuable boundary: exact logical reductions and verified equisatisfiable transformations are separated from heuristic hints. Its runtime calibrator adjusts routing using observed runtime, success, regime, and obstruction telemetry. That learned routing policy can choose which method to try; it must never upgrade a heuristic outcome into a proof.

Finally, `algosolve.sv_bridge` provides a C11/OpenMP BF16 linear realizer for Structural Vision. Its output carries a bounded-evidence receipt and is intended to be checked by Structural Vision's independent exact-rational verifier. The accelerator is therefore a candidate realizer, not the authority that certifies its own result.

## 2. The combined system as a chain of typed transformations

```text
remote source
    |
    v
FileVisor: admitted source + bounded range + revision pin + receipt
    |
    v
Structural Vision: source / representation / ground / intention
    |
    v
AlgoSolve: exact reductions + invariant observables + heuristic search
    |
    v
Structural Vision: realizer response + independent verifier + receipt
    |
    v
FileVisor / E-CPU: retained evidence + operation journal + session checkpoint
    |
    v
VL-Math: preservation and replay laws across every boundary
```

This is not a one-way pipeline. The Structural Vision model can request further observations; AlgoSolve can return a concrete obstruction or request another representation; FileVisor can resume only the work whose evidence and execution lineage remain valid.

## 3. Invariants to formalise

### A. Evidence identity and revision continuity

An observation is identified by more than a URL or byte range. Its identity includes:
- source identity;
- source revision identity and validator strength;
- exact logical/physical range;
- content digest;
- evidence scope;
- resource usage.

Reuse is admissible only when source and revision identities still match. A strong revision pin may authorize reuse directly. A weak pin requires explicit permission. An unknown revision must not authorize reuse. This is a validity rule for evidence, not a proof that a remote provider is truthful.

### B. Interpretation is not implied by byte identity

A verified byte window establishes which bytes were observed and which source revision they belonged to. It does not, by itself, establish a semantic interpretation of those bytes. A format lens, parser, model, or learned observer adds a separate interpretation claim with its own version, scope, resource budget, and verification evidence.

### C. Exact dynamical closure versus incomplete discovery

For a discrete transition \(F : X \to X\), the Koopman pullback maps an observable \(g\) to \(g \circ F\). A subspace \(W\) is closed when every \(g \in W\) has its pullback in \(W\). Closure means every future pullback of an observable in \(W\) remains in \(W\), so a finite basis can support exact evolution of those observables.

The distinction between `exact` and truncated AlgoSolve results must survive into the formal certificate. A cap reached during basis discovery cannot be relabelled as exact closure.

### D. Search dynamics versus verified conclusions

Continuous-time and stochastic search can discover candidates, rankings, or obstruction telemetry. Only an independently checked witness (or a proof-bearing refutation) should be accepted as a certified result. A stopped flow, timeout, high residual energy, or learned low success probability is not an impossibility theorem.

### E. Epistemic promotion and provenance

AlgoSolve's open invariant taxonomy has `HYPOTHESIZED`, `PROVISIONAL`, and `CERTIFIED` states with register/refine/merge/split history. VL-Math should make the certification boundary explicit: observations may create or refine a hypothesis, while promotion to certified requires a verifiable mathematical or execution certificate tied to the evidence and implementation version. A telemetry fingerprint alone is not a proof.

### F. Operation replay and effect ownership

The FileVisor operation lifecycle is prepared → committed → published. A committed pure result can be republished without re-execution. Repeating a commit is valid only for the same result identity. Publication before commit is invalid. Exactly-once claims for external effects require cooperation from the system that owns the effect; replay of a local journal cannot establish that contract.

### G. Resource monotonicity and bounded observation

Observation, interpretation, and realization should carry explicit vectors for bytes, requests, memory, computation, and latency. Each stage must consume within its admitted budget. A derived artifact must retain lineage to its input evidence and cannot claim a stronger evidence scope than the input and verification contracts justify.

## 4. Proposed VL-Math progression

1. **Observation continuity calculus.** Formalise revision strength, exact source/revision matching, opt-in weak reuse, refusal of unknown reuse, evidence-scope preservation, and componentwise resource budgets.
2. **Operation lifecycle calculus.** Formalise prepare/commit/publish transitions, idempotent replay of committed pure outputs, rejection of conflicting re-commits, and the explicit separation between pure results and externally owned effects.
3. **Koopman observer calculus.** Define pullback on observables, stable subspaces, invariance under all future iterates, and exact finite-basis readout. Instantiate it on the Boolean moving-frame example to relate future observer completion to a compact invariant feature space.
4. **Epistemic certificate calculus.** Connect taxonomy states to proof-bearing promotion rules: provisional obstruction signatures can guide investigation, but certification requires an independently checkable certificate.
5. **Composition theorem.** Prove that an end-to-end result preserves source lineage, evidence scope, verifier identity, resource bounds, and operation replay semantics across observation, interpretation, realization, and recovery.

The finite lasso verifier already being developed in `FiniteFutureObserver` and `IncrementalFutureVerifier` complements Koopman closure. Lasso certificates provide a finite completeness bound for finite deterministic paired-state systems. Exact Koopman closure can compress the representation of future observables when a small invariant subspace exists. Neither subsumes the other: one is a finite-state periodicity certificate, the other an algebraic invariant-observable representation.

## 5. Formal progress in VL-Math

The initial formal layer is now represented by Lean modules on the
\`feat/invariant-contract-calculus\` branch:

| Cross-repo contract | Lean formalization | Current scope |
|---|---|---|
| Finite future observation | \`FiniteFutureObserver\`, \`IncrementalFutureVerifier\` | Paired lasso bound, incremental first-mismatch scan, and completeness for finite deterministic systems |
| Evidence continuity | \`ObservationContinuity\` | Source/revision pin equality, strong/weak/unknown reuse policy, evidence-scope order, componentwise resource budgets |
| Pure-operation continuity | \`ObservationContinuity\` | Prepared/committed/published state machine, same-result idempotence, conflicting-result rejection |
| Exact observable closure | \`KoopmanObserver\` | Pullback-stable subspaces, all-future closure, finite-dimensional Boolean coordinate feature space, period-two swap recurrence |
| Adaptive routing telemetry | \`AdaptiveRouting\` | Beta-Bernoulli posterior range/monotonicity and monotone obstruction-adjusted routing score |

The formal models deliberately capture mathematical contracts rather than
the full Python/C runtime. In particular, \`AdaptiveRouting\` proves how
valid regime counts affect a rationalized routing score; it does not prove
the accuracy of a Bayesian regression fit or that the chosen strategy is
globally optimal. \`ObservationContinuity\` proves admissibility under
supplied current revision pins; it does not fetch or authenticate external
sources. \`KoopmanObserver\` proves exact closure for the declared map and
feature subspace; it does not certify that a discovered Python basis is
complete unless the basis is accompanied by the corresponding proof.

The next integration layer is a common evidence-bearing result type that
carries source revision, input artifact digest, interpretation/solver
version, verifier identity, resource consumption, and any result certificate
through the FileVisor → Structural Vision → AlgoSolve → FileVisor cycle.
The end-to-end composition theorem remains future work.

## 6. Explicit limits

- A digest gives content integrity, not a digital signature, trusted timestamp, remote-server authenticity, or semantic correctness.
- FileVisor's Phase 10 document is partly implemented and partly a design contract; the R4–R8 work must not be described as complete.
- A checkpoint is not usable evidence unless referenced artifacts are actually retained and revalidated under the restore rules.
- A weak or unknown source revision cannot be treated as strong evidence through a convenient cache hit.
- An exact Koopman closure claim applies only to the declared action, observables, basis, and field. Truncated closure is not equivalent.
- A learned router can improve expected work but cannot establish truth.
- A heuristic search failure cannot certify UNSAT or general unreachability.

## Repository references

- [AlgoSolve architecture](https://github.com/VL-utility/Algosolve/blob/main/docs/ARCHITECTURE.md)
- [AlgoSolve perspectives](https://github.com/VL-utility/Algosolve/blob/main/docs/PERSPECTIVES.md)
- [AlgoSolve Koopman implementation](https://github.com/VL-utility/Algosolve/blob/main/algosolve/koopman.py)
- [AlgoSolve Virtual-Layer CTDS implementation](https://github.com/VL-utility/Algosolve/blob/main/algosolve/perspective9_dynamical_ctds.py)
- [AlgoSolve MetaLoop](https://github.com/VL-utility/Algosolve/blob/main/algosolve/perspective_metaloop.py)
- [AlgoSolve Structural Vision realizer](https://github.com/VL-utility/Algosolve/blob/main/algosolve/sv_bridge.py)
- [FileVisor Structural Vision adapter](https://github.com/VL-utility/FileVisor/blob/main/src/filevisor/integrations/structural_vision.py)
- [FileVisor operation ledger](https://github.com/VL-utility/FileVisor/blob/main/src/filevisor/operations.py)
- [FileVisor recovery implementation plan](https://github.com/VL-utility/FileVisor/blob/main/docs/IMPLEMENTATION_PLAN.md)
- [FileVisor headless runtime and recovery contract](https://github.com/VL-utility/FileVisor/blob/main/docs/HEADLESS_RUNTIME_AND_RECOVERY.md)
- [FileVisor VL-I model-range bridge](https://github.com/VL-utility/FileVisor/blob/main/docs/MODEL_RANGE_BRIDGE.md)
