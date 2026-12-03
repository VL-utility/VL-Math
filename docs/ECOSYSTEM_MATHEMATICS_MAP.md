# VL-Utility mathematical landscape

**Status:** first-pass ecosystem survey for the VL-Math formalization programme, 3 December 2026. This covers all 14 repositories at the repository/README level and examines targeted mathematical documents and source modules across the ecosystem. It is a research map, not a claim that every line in the very large E-CPU or The-Virtual-Layer codebases has been audited.

## 1. The central mathematical spine

The ecosystem repeatedly returns to one architecture:

1. A source Ground has states, admissible actions and transition semantics.
2. Observers expose partial views of those states.
3. Equality of all declared views induces an observational equivalence relation and quotient.
4. A task or policy is representable on that quotient exactly when it is constant/sufficient on its fibres.
5. A source transition descends to the quotient exactly when it preserves the equivalence relation.
6. When current observations are not dynamically sufficient, add future action-observation contexts and take the refined quotient.
7. When views are distributed across local subsystems, sheaf/cohomology expresses whether they can be glued and what obstruction remains.
8. Active observation, finite-state minimization, algebraic closure, and certified source evidence are different mechanisms for discovering, compressing, and validating these mathematical objects.

The key rule is to keep the layers distinct: a theorem about a declared transition is not a proof that a physical or external transition was correctly identified; a finite exact algorithm is not automatically an infinite-state theorem; a digest is not source authentication.

## 2. Repository survey

| Repository | Main mathematical material found | Formalization relevance |
|---|---|---|
| Virtual-Ground-Interpreter | Invariant Space context hierarchy; observational equivalence and signatures; task-sufficient summaries; local factor reconstruction; feasible model sets; minimax active queries; signal-state coordinate transforms over Z/8 | Supplies the broad relational-atlas programme and its scope warnings. Future action contexts are a concrete formalized subclass of its context hierarchy. |
| The-Virtual-Layer | Runtime observer fibre factorization, action sufficiency, source-to-Ground interpretation, typed execution and evidence/refusal pipeline | Connect runtime checks to universal quotient theorems without treating finite runtime tests as universal proofs. |
| Virtual-Layer-Dynamics | Multi-observer recurrence discovery; finite-field polynomial/companion-matrix navigation; rank-gain active inquiry; observer sheaves | Bridge from measured evidence to declared laws; exact sheaf compatibility; distinguish inferred candidate laws from source-bound operators. |
| VL-Math | Representations, observers, indexed products, information quotient, prediction, safe actions, observer refinement/coarsening/lattice, quotient dynamics | Canonical theorem library and Lean proof authority. |
| VL-Buildout (private) | Exact Moore partition refinement; affine observable row-space closure; cochain and sheaf cohomology; dynamic sheaves; rational weighted/Hankel realization; contextual quotients | Supplies efficient finite/symbolic constructions and separate global-compatibility and linear-realization theories. |
| Navigable-Compute | NCR-006 affine future-observable quotient via dual row-space closure; NCR-007 nonlinear polynomial/Koopman lifts; residual and intention-directed proof routes | Algorithmic specializations of future-observer semantics; formalize exact closure certificates and refusal boundaries. |
| E-CPU | Finite transition tables; action-labelled computational Grounds; operational state/time; affine and nonlinear recurrence; authenticated observation and generated processors | Concrete action alphabets and source-bound transition contracts; preserve the gap between host execution and mathematical semantics. |
| VL-64 | Compressive Virtual Grounds; exact affine orbit navigation; finite Moore quotients; nonlinear observable Grounds; machine-observation research | Strong finite-field/algebraic and model-based compression specializations; quantify horizons and validation scope. |
| VL-K | Portable freestanding execution; layered contraction of u32 programs; congruence and 2-adic gain arguments; finite coordinate and weighted Grounds | Candidate for Lean proofs connecting register-level semantics to p-adic contraction and eventual periodic quotient navigation. |
| VL-I | Finite future-observer equivalence for trained numerical transitions; exact state quotients; cost-aware and authenticated observer refinement; rational active inquiry | Evidence-qualified finite-horizon counterpart of the all-future quotient; clarifies source identity and authentication obligations. |
| Structural-Vision | Multimodal source observations, feature/observer refinement, model-state and tensor observation, peer authentication | Integration and evidence layer; its formal modules largely reuse VL-Math/VL-Buildout foundations rather than define a separate core. |
| In-Formation-Space | Stream/processor algebra; associative summaries; exact online-softmax accumulator; virtual-memory layout pullbacks; structural feature experiments | Compositional execution laws and memory-layout mathematics; exactness conditions should be separately formalized. |
| llm.asm-vl | Bare-metal LLM/OS and hosted model execution architecture | Architectural substrate and integration context; the initial pass found fewer standalone mathematical theorems than in the other repositories. |
| VL-F | Empty repository at survey time | No mathematical material to import yet. |

## 3. The strongest cross-repository connections

### A. Future observation, Moore minimization, and affine observability

These are three levels of one construction:

- Abstract level (VL-Math): the greatest action-stable relation contained in the present observer kernel.
- Finite behavioural level (VL-Buildout): Moore partition refinement computes the exact quotient for a declared finite transition system.
- Algebraic level (Navigable-Compute / VL-Buildout): pullback-closed sensor row spaces compute the quotient coordinates for affine systems without enumerating the full state space.
- Abstract affine level (VL-Math, PR #20): the future-observable subspace is defined intrinsically inside the dual vector space; its dual supplies the feature code and induced affine action independently of any chosen row-reduction basis. The Lean development proves leastness of the pullback-closed row space, exact future-kernel characterization, affine intertwining, observer decoding, and finite-dimensionality.

For affine actions T_a(x)=A_a x+b_a and linear sensors H, the observer row space generated by all H A_w is the exact finite-dimensional linear analogue. If a basis matrix B of that space satisfies H=D B and B A_a=M_a B, then z=B x is a sufficient quotient coordinate and evolves by z'=M_a z+B b_a. This is a prime next formal specialization of the abstract theorem.

### B. Deterministic future classes versus weighted/Hankel residual rank

A deterministic Moore quotient counts distinct future output behaviours. A weighted/Hankel realization measures the dimension of a linear span of residual behaviours. These can differ: a system can have q distinct deterministic residual classes while its Hankel rank r is smaller. VL-Buildout's documented strict example and bound r <= q <= |S| are a reminder not to conflate behavioural cardinality with linear feature dimension.

### C. Spatial compatibility and temporal sufficiency

VLD and VL-Buildout sheaf/cohomology code studies whether local observer assignments glue into a global section. VL-Math future closure studies whether the state quotient retains enough distinctions for every future action. These are independent obstructions and should compose in that order: first establish global compatibility (including an H1 obstruction when gluing fails), then form a future-observer quotient on the globally compatible state space.

### D. Active sensing and evidence

VLD TRACE-002, VL-I active inquiry, E-CPU observation formation, and the invariant-space minimax query proposal concern how to acquire new distinctions. VL-Math's observer lattice and future closure concern what the resulting distinctions mean. Source authentication and law admission remain separate: finite observations can challenge a candidate recurrence but do not prove an unobserved external future.

### E. Layered contraction and invariant-space geometry

VL-K's layered contraction is a promising arithmetic bridge. For congruent states x=y mod 2^k, multiplication can add v2(m) bits of agreement and squaring adds at least one because x^2-y^2=(x-y)(x+y), with x+y even for equal-parity residues. Coupled with a finite selector automaton, this gives an explicit eventual-periodicity bound in the projected residue space. This is a distinct constructive theorem family from observer quotients and deserves its own Lean module.

## 4. What has been formalized in the current research branch

The merged future-observer development adds action-labelled completion to the VL-Math representation-family vocabulary. The affine specialization in PR #20 extends this to vector spaces and affine actions. For a family F=(R_i) and declared deterministic action transitions T_a,

    x ~+ y  iff  R_i(T_w x) = R_i(T_w y) for every finite action word w and observer i.

The branch proves the future kernel is the greatest relation contained in the present kernel and preserved by every action. It constructs the induced quotient transition for each action, factors all future observations through the quotient, represents quotient states by their complete action-indexed behaviour trees, and shows that each action acts as a prefix derivative. It also proves the kernel-level closure laws: present-kernel refinement, monotonicity, and idempotence.

This is a mathematical abstraction closely related to established Moore-machine and coalgebraic behavioural equivalence. The affine specialization constructs the least future-observable dual subspace and its basis-independent feature quotient. PR #20 is merged at `2ea2964a`; its pinned Lean 4.36.0 / Mathlib 4.36.0 post-merge build passed. See [Affine future-observer quotients](AFFINE_OBSERVER_QUOTIENT.md).

PR #21 adds `VLMath.Core.AffineObserverCoordinates`: for any supplied finite basis of the future-observable row space, it constructs the coordinate map, the conjugated linear action, the standard-basis transition matrix, the affine bias vector, and exact observer decoders. Its key theorem is the executable matrix law z(T_a x) = M_a z(x) + c_a, and coordinate equality is proved equivalent to all-finite-future observational equivalence. Its full pinned Lean 4.36.0 / Mathlib 4.36.0 build passed before merge as PR #21 at `27be946d`; the construction is documented in [Affine coordinate compiler](AFFINE_COORDINATE_COMPILER.md).
PR #22 adds the finite GF(2) certificate boundary in `VLMath.Core.BinaryAffineCertificate`. Its source-bound Boolean checker validates basis independence, induced pullback matrices, affine offsets, observer decoders, and finite-future generation witnesses; Lean proves checker soundness and completeness for those equations.

The formal result goes beyond local packet checks: a valid packet's basis spans exactly the least future-observable row space, and equality of packet coordinates is equivalent to equality of all finite-future observer outputs. A separate adjoint theorem identifies the dual-row condition with actual source execution along finite action words. Regression fixtures accept a valid identity packet, reject corrupted operators and decoders, and exercise a two-bit shear where a hidden coordinate becomes visible after one action. Full pinned Lean 4.36.0 / Mathlib 4.36.0 CI passed on the merged mainline certificate kernel at `ba60b628`.

**NCR-006 interoperability is now implemented and merged.** [Navigable-Compute PR #1](https://github.com/VL-utility/Navigable-Compute/pull/1), merge commit `ea1e5253`, adds a producer-side proof-carrying export. It preserves NCR-006's canonical high-pivot basis, derives a right-inverse witness from pivot columns, and carries finite action-word/observer XOR witnesses for each basis row. A separate audit replays those witnesses, the right-inverse, induced matrices, affine offsets and observer decoders, in addition to NCR-006's independent low-pivot future-span verification. The canonical wire schema is `vl-math.binary-affine-certificate.v0.1`.

The new NCR-006 workflow checks out current VL-Math `main`, builds the pinned Lean/Mathlib kernel, generates a Lean module from the actual NCR-006 producer output, and compiles that module. The two-bit hidden-coordinate shear passed the end-to-end cross-repository Lean check. A 128-bit source whose exact future quotient has rank three also passes producer-side checks; its wire packet is 10,269 bytes. The pre-merge cross-repository workflow and the full Navigable-Compute conformance matrix passed on the exact PR head; post-merge push workflows are re-running on the merged commit.

The next frontier is to generalize the checked certificate and canonical producer toward the \\(\\mathbb F_p\\) construction in VL-Buildout, and to measure witness growth and verification cost for large future ranks.

## 5. Priority order for the next formal developments

1. Generalize proof-carrying finite-field certificates toward the VL-Buildout F_p construction; measure witness growth, packet size, checker complexity and graceful refusal under declared budgets.
2. Dynamic local-to-globality: formalize two-term cochain complexes and chain maps; prove induced maps on global sections and the H1 obstruction quotient.
3. Finite-horizon convergence: formalize partition refinement, strict refinement bounds, and exact Moore stabilization for finite state carriers.
4. Weighted realization bridge: prove what can and cannot be recovered from Hankel rank compared with deterministic future classes.
5. Layered contraction: formalize congruence gain, selector-state eventual periodicity, and safe jump-ahead bounds for the restricted VL-K instruction family.
6. Active observer acquisition: formalize minimax selection over finite feasible Ground sets and keep probability-based information gain as a separate model-dependent theory.
7. Evidence boundary: formalize certificates tying declared operators to source-pinned observations, while keeping empirical validation, identity, authorization, and semantic correctness as distinct contracts.

## 6. Evidence and limitations

- The repository survey is broad and targeted, not a complete line-by-line audit of every source file.
- The future-observer theorem is conditional on declared deterministic transitions and observer maps. It does not infer an external law.
- Finite Moore minimization and affine row-space closure are effective algorithms only under their declared finite/linear hypotheses.
- A nonlinear Koopman lift is exact only when its chosen feature space is closed under all declared transition pullbacks.
- A cohomological obstruction is meaningful only relative to the declared overlap graph, stalks, and restriction maps.
- Geometric distance, topology, uncertainty, and cross-domain transfer remain separate hypotheses; no single universal metric is assumed.

## 7. Working principle

Formalize the invariant first, build the finite algorithm second, bind it to observed Grounds third, and only then make claims about an external runtime. Every result should carry its exact state space, observer family, action alphabet, horizon, uncertainty semantics, and evidence scope.