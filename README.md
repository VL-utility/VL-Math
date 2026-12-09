# VL-Math

**A Lean-verified research program for mathematical structure, representation, and observation.**

> Aim beyond what is currently expressible. Define it precisely. Test it relentlessly. Prove what survives.

VL-Math is a place to investigate difficult mathematical questions with the ambition to produce genuinely new understanding—and the discipline to make every accepted result inspectable, reproducible, and formally checkable.

The repository is intended to hold the mathematics, the Lean formalization, the executable implementations, and the documentation as one connected body of work. None is an optional companion to the others.

**The ambition is large. The standards are deliberately strict.**

---

## 1. The central ambition

We want to build mathematical machinery for reasoning about structures that may be unbounded or infinite, that may be encountered through partial viewpoints, and that may need to be expressed through more than one representation.

A recurring difficulty in such work is that several distinct things can look like the same failure:

1. **Epistemic failure:** a model or observer makes a prediction, and the prediction is wrong.
2. **Representational failure:** the current coordinates, basis, language, state description, or formalism cannot express the structure being sought.

These are not interchangeable explanations. A better prediction procedure does not necessarily repair an inadequate representation. A richer representation does not, by itself, correct an invalid inference. In a real investigation, both failures may interact; the framework must make that interaction explicit rather than silently collapsing the distinction.

The working ambition of VL-Math is to formalize the relationships between:

- **Structures:** the mathematical objects and relations under investigation.
- **Representations:** the descriptions, coordinates, encodings, bases, or models through which a structure is expressed.
- **Observers:** systems or viewpoints with defined access to, and information about, a structure.
- **Transformations:** mappings between structures, representations, and viewpoints.
- **Invariants:** properties that remain meaningful under specified transformations.
- **Inference:** the rules by which observations and representations support conclusions.

The first task is not to assume that these concepts already have one correct formalization. It is to discover which definitions are useful, which assumptions they require, and which theorems they make possible.

### A guiding question

**What does it take to reason correctly about a mathematical structure when the observer, the representation, or the available coordinates are themselves limited or changeable?**

This question is a research direction, not a theorem or a claim of prior success. The formal development must earn every stronger statement.

---

## 2. Research questions

The following questions define an initial territory. They are open prompts for formal investigation, not promises that a particular answer exists.

### Representation and adequacy

- What makes a representation faithful to the structure it describes?
- How can expressiveness, information loss, recoverability, and representational limits be defined precisely?
- Under what conditions can two representations describe the same underlying structure?
- Which properties are intrinsic, and which depend on a chosen coordinate system or basis?
- When does changing representation preserve information, and when does it discard or introduce distinctions?

### Observers and information

- How should an observer be represented mathematically?
- What can an observer infer from partial, indirect, or restricted access to a structure?
- How can disagreement between observers be separated into differences of access, representation, assumptions, and inference?
- What can be established about an object when no single observer has a complete description of it?

### Infinite and changing spaces

- How can finite descriptions or computational approximations support reasoning about genuinely infinite objects?
- What conditions allow local or partial descriptions to determine global structure?
- How should mappings, limits, refinements, and changes of representation be composed?
- Can a framework state precisely when the current representational vocabulary must be extended?

### Verified discovery

- Can exploratory computation systematically produce useful conjectures and counterexamples?
- Can candidate structures and transformations be translated into definitions whose consequences are machine-checked?
- Can the boundary between a verified theorem and a conjectural or empirical observation remain explicit throughout the research process?

A question belongs here when it can be made mathematically precise, investigated rigorously, and connected to an implementation or formal result.

---

## 3. What counts as progress

Ambition alone is not progress. A result becomes part of the project's established mathematical body only when its status is clear and its supporting artifacts are present.

| Status | Meaning |
| --- | --- |
| **Question** | A precise or partially precise problem worth investigating. |
| **Conjecture** | A claim with stated definitions and assumptions, not yet proved. |
| **Experimental evidence** | Computation, simulation, examples, or numerical results supporting or challenging a claim. |
| **Formalized definition** | A Lean definition with a documented mathematical interpretation. |
| **Verified result** | A theorem whose proof is checked by the pinned Lean toolchain. |
| **Established result in VL-Math** | A verified result with reviewed assumptions, documentation, examples, and reproducible build instructions. |

A computation can reveal a pattern. A counterexample can destroy an overgeneralization. A conjecture can direct the next experiment. None of these is a proof.

Likewise, a theorem in Lean is a theorem relative to its formal statement, imported definitions, and axioms. The project must document those dependencies and ensure that the formal statement captures the intended mathematics.

**We will not describe a result as proved merely because code runs, a numerical experiment succeeds, or an informal argument seems convincing.**

---

## 4. Foundational principles

1. **Definitions before conclusions.** Important terms must have explicit mathematical meanings. Ambiguity is recorded as an open problem, not hidden in implementation details.
2. **Separate object, representation, observer, and inference.** Their relationships must be modeled, not assumed.
3. **Make assumptions visible.** Theorems must expose the hypotheses on which they depend. Classical principles and project-specific assumptions must not be obscured.
4. **Treat representation changes as mathematical operations.** Their domains, codomains, information loss, preservation properties, and compositional behavior must be stated.
5. **Respect infinite mathematics.** Finite computation may illuminate an infinite problem, but it must not be presented as proof of an unrestricted claim.
6. **Use counterexamples as first-class artifacts.** Failed conjectures and boundary cases are valuable results and should remain documented.
7. **Keep discovery distinct from verification.** Exploratory tools may suggest definitions and proofs; the Lean kernel checks the accepted formal proof.
8. **Prefer reusable structure over isolated demonstrations.** Definitions and theorems should compose, generalize where justified, and make dependencies visible.
9. **Make every result reproducible.** Toolchains, dependencies, commands, experiments, and known limitations must be recorded.
10. **Correctness outranks velocity.** A smaller verified result is more valuable than a larger unsupported claim.

---

## 5. Lean is the verification foundation

Lean 4 is the formal proof environment for the mathematical core of VL-Math. Lake manages the project and its dependencies. Mathlib is the preferred source of established mathematical definitions and theorems when it provides an appropriate foundation.

Lean is not being used as decoration, a code-generation target, or a badge. It is where accepted theorem statements and proofs must compile.

### Formalization requirements

- Every foundational definition must have a clear mathematical explanation and, where useful, examples and non-examples.
- Every important theorem must state its assumptions explicitly and have a kernel-checked proof.
- Proofs should be readable, modular, and built from named intermediate results where this improves inspection.
- Existing Mathlib results should be reused when appropriate; duplicating established theory requires a reason.
- Project-specific axioms must never be introduced merely to make a development compile. Any genuinely necessary axiom must be isolated, motivated, documented, and reflected in the status of dependent results.
- The use of classical reasoning must be understood and documented where it materially affects interpretation or computability.
- **sorry**, **admit**, and other unfinished proof placeholders are not acceptable in merged, claimed-complete results.
- **unsafe** code must not be allowed to silently stand in for proof-critical reasoning. Any use must be isolated and justified.
- Key theorems should be audited for their axiom dependencies, for example with Lean's **#print axioms** command where appropriate.

A passing build is necessary, but not sufficient: a formally verified statement can still encode the wrong definition or the wrong mathematical question. Review must examine both the Lean proof and its intended interpretation.

### Reproducible environment

The project must commit and maintain:

- **lean-toolchain**, pinning the exact Lean version;
- **lakefile.lean** or **lakefile.toml**, declaring dependencies;
- **lake-manifest.json**, recording resolved dependency revisions;
- documented build and test commands;
- continuous integration that builds the formal development.

The Lean version and Mathlib revision must be compatible and pinned together. Avoid floating dependencies for proof-critical work. Upgrade deliberately, rebuild, and record any changes to theorem behavior or assumptions.

Once the Lake project configuration is present, the expected baseline commands are:

~~~sh
lake update
lake exe cache get
lake build
~~~

Run the project's test target as well when one is configured:

~~~sh
lake test
~~~

The cache command is useful when Mathlib is a dependency; it retrieves prebuilt artifacts rather than requiring a full local Mathlib compilation. These commands are the intended workflow, not a claim that this currently empty repository already contains a configured Lean package.

---

## 6. Proposed repository architecture

The architecture should evolve in response to mathematical necessity. The initial module boundaries below are a proposed starting point, not a commitment to premature abstractions.

~~~text
VL-Math/
├── README.md
├── CONTRIBUTING.md
├── lean-toolchain
├── lakefile.lean
├── lake-manifest.json
├── VLMath.lean
├── VLMath/
│   ├── Core/
│   │   ├── Structure.lean
│   │   ├── Representation.lean
│   │   ├── RepresentationTransformation.lean
│   │   ├── RepresentationFamily.lean
│   │   ├── RepresentationFamilyDynamics.lean
│   │   ├── RepresentationObserverBridge.lean
│   │   ├── Observer.lean
│   │   ├── Prediction.lean
│   │   ├── Action.lean
│   │   ├── ObserverRefinement.lean
│   │   ├── ObserverProduct.lean
│   │   ├── ObserverAlgebra.lean
│   │   ├── ObserverFamily.lean
│   │   ├── ObserverCoarsening.lean
│   │   └── ObserverQuotient.lean
│   └── Examples/
│       ├── Finite.lean
│       ├── Prediction.lean
│       ├── Action.lean
│       ├── Refinement.lean
│       ├── ObserverProduct.lean
│       ├── ObserverFamily.lean
│       ├── RepresentationFamily.lean
│       ├── ObserverCoarsening.lean
│       └── ObserverQuotient.lean
├── docs/
│   ├── FOUNDATIONS.md
│   ├── PREDICTION.md
│   ├── ACTIONS.md
│   ├── REFINEMENT.md
│   ├── OBSERVER_PRODUCTS.md
│   ├── OBSERVER_ALGEBRA.md
│   ├── OBSERVER_FAMILIES.md
│   ├── REPRESENTATION_FAMILIES.md
│   ├── REPRESENTATION_FAMILY_QUOTIENTS.md
│   ├── REPRESENTATION_OBSERVER_BRIDGE.md
│   ├── REPRESENTATION_FAMILY_DYNAMICS.md
│   ├── OBSERVER_COARSENINGS.md
│   ├── OBSERVER_QUOTIENT.md
│   └── DECISIONS/
│       ├── 0001-carrier-level-core.md
│       ├── 0002-observer-relative-prediction.md
│       ├── 0003-observer-action-sufficiency.md
│       ├── 0004-observer-refinement-monotonicity.md
│       ├── 0005-observer-products.md
│       ├── 0006-observer-algebra-laws.md
│       ├── 0007-indexed-observer-families.md
│       ├── 0009-common-observer-coarsenings.md
│       ├── 0010-observer-poset-quotient.md
│       ├── 0011-observer-lattice-operators.md
│       └── 0012-indexed-representation-families.md
└── .github/
    └── workflows/
        └── lean.yml
~~~

### Intended boundaries

- **Core:** minimal definitions and interfaces on which other developments depend.
- **Foundations:** foundational lemmas, constructions, and carefully stated assumptions.
- **Theory:** substantive mathematical developments and theorem families.
- **Computation:** executable algorithms and exploratory machinery, with correctness properties proved where applicable.
- **Examples:** concrete models, worked constructions, counterexamples, and demonstrations.
- **docs:** explanations that connect formal objects to their mathematical meaning and record the evolution of the research.
- **experiments:** reproducible computational investigations; experimental outputs are not silently promoted to theorems.
- **papers:** longer-form expositions of results once their statements and proofs are mature.

Avoid monolithic files. Keep imports and dependency direction intentional. The foundational core should not depend on exploratory experiments or presentation layers.

---

## 7. Documentation is part of the mathematics

A Lean file alone is not adequate documentation for a significant result. Every substantial module or result should explain:

- **Motivation:** What problem does this construct address?
- **Mathematical meaning:** What does each definition mean outside Lean?
- **Assumptions:** Which conditions are required, and why?
- **Formal statement:** Where is the canonical Lean definition or theorem?
- **Proof strategy:** What is the central idea of the proof?
- **Examples:** What are representative positive cases?
- **Counterexamples and limits:** Where does the statement fail, or what does it not establish?
- **Dependencies:** Which modules, libraries, and axioms does it rely on?
- **Reproduction:** How can a reader build and inspect the result?
- **Open questions:** What remains unknown?

Use a consistent glossary. A term should not quietly change meaning between a research note, a Lean structure, and an implementation.

Important architectural or foundational choices should be recorded as short decision documents in **docs/decisions/**, including the alternatives considered and the reason for the choice.

---

## 8. From question to verified result

The intended research loop is:

1. **Frame the question.** State the problem, its scope, and what would count as an answer.
2. **Define the objects.** Specify the structures, representations, observers, maps, and assumptions involved.
3. **Probe the boundaries.** Construct examples, small models, edge cases, and counterexamples. Use computation to discover where intuition fails.
4. **Formalize the minimum viable theory.** Put the essential definitions and propositions into Lean without encoding unproved conclusions as assumptions.
5. **Develop and verify.** Prove foundational lemmas, compose them into the desired result, and audit the proof dependencies.
6. **Connect theory to implementation.** Where executable code is needed, state its contract and prove relevant correctness properties or clearly mark what remains empirical.
7. **Document and reproduce.** Explain the mathematics, record limitations, and ensure a clean build from the pinned environment.
8. **Challenge the result.** Seek alternative formulations, adversarial examples, hidden assumptions, and stronger or weaker counterclaims.

This loop is iterative. A counterexample may force a new definition; a theorem may expose an unnecessary assumption; an implementation may reveal that a proposed abstraction is not computationally useful. Such revisions are progress when they improve precision.

---

## 9. Definition of done

A substantial contribution is ready to be treated as established only when:

- the mathematical question and intended interpretation are documented;
- definitions and hypotheses are explicit;
- the Lean development compiles under the pinned toolchain;
- no unfinished proof placeholders remain in the claimed result;
- the relevant theorem dependencies and project-specific axioms have been reviewed;
- meaningful examples and boundary cases are present;
- executable behavior is tested, with correctness claims proved where required;
- documentation explains what the result does **and does not** establish;
- another person can reproduce the build and follow the proof.

A result may still be worth publishing as a conjecture, experiment, or open problem before meeting this bar. Its status must simply be labeled honestly.

---

## 10. First milestones

The first milestones should create a trustworthy foundation before expanding the scope.

### M0 — Establish the formal environment

Create the Lean 4/Lake project, select a Lean version compatible with a pinned Mathlib revision, configure reproducible builds, and add continuous integration.

### M1 — Define the conceptual kernel

Investigate minimal, mathematically meaningful definitions for structure, representation, observer, transformation, and invariant. Document alternatives and avoid adding abstractions without a demonstrated need.

### M2 — Formalize the failure distinction

Develop precise examples that distinguish an incorrect inference from an inadequate representation. Identify conditions under which the two interact. Prove only what the definitions support.

### M3 — Establish preservation and reconstruction results

Study when transformations between representations preserve specified properties, when information can be recovered, and how failure of recovery can be characterized.

### M4 — Build a verified example end to end

Choose a nontrivial example that exercises the foundational definitions, includes counterexamples, has a clear executable interpretation, and results in at least one meaningful Lean-verified theorem.

Milestones are evidence gates, not deadlines. The project should move forward when the mathematics is ready, not when a roadmap suggests that it ought to be.

---

## 11. Current status

**Carrier-level representation/observer kernel, task-relative prediction, action sufficiency, observer-refinement monotonicity, binary observer products, observer algebra laws, indexed-family task sufficiency, greatest common coarsenings, and the observer information lattice, including a finite non-distributivity counterexample, are formalized.** The merged indexed representation-family module establishes joint faithfulness iff the dependent product is faithful. The merged kernel/quotient extension defines the exact information-loss setoid, proves the induced quotient code faithful, and establishes the universal factorization property. The merged representation-observer bridge identifies family products with indexed observer products and reuses the observer prediction and safe-action sufficiency theorems. The current research branch extends the family quotient to dynamics: compatible source transitions descend uniquely, and quotient predicates are exactly the kernel-invariant predicates; this extension is pending the pinned Lean build and review.

The repository is pinned to Lean 4.36.0 and Mathlib 4.36.0. GitHub Actions builds the formal library on pushes and pull requests to main.

**Research contribution — future-observer completion (merged PR #19).** The new module `VLMath.Core.FutureObserver` closes a representation family under every finite future action word. It proves the future kernel is the greatest relation contained in the present observer kernel that is preserved by every declared action; each action therefore induces a quotient transition, and every future observation factors through the quotient. The original single-step transition is a special case. A worked counterexample reuses the existing two-bit system: the static observer merges states whose hidden coordinate later becomes visible, while the future quotient correctly separates them and admits the induced transition. This connects generic VL-Math quotient theory to VLD's multi-observer law acquisition, Navigable-Compute NCR-006/007, and VL-Buildout's Moore, affine and weighted-residual constructions. The module, example and docs are merged; the pinned Lean build passed. See [Future-observer dynamics](docs/FUTURE_OBSERVER_DYNAMICS.md). The theorem is conditional on declared transitions and observers; it is not a law-inference result.

**Research contribution — affine future-observer quotient (PR #20).** The new `VLMath.Core.AffineObserver` specializes the action-labelled future quotient to affine actions over a field and linear observers. It constructs the least dual subspace containing the observers and closed under all finite action pullbacks, uses its dual as the observer-native feature code, proves equality of feature codes iff all future observer outputs agree, and constructs the induced affine feature action including the source bias. In finite dimensions, both the row space and its feature code are finite-dimensional. The GF(2) example demonstrates a hidden coordinate becoming visible after an action. See [Affine future-observer quotients](docs/AFFINE_OBSERVER_QUOTIENT.md). The full pinned Lean 4.36.0 / Mathlib 4.36.0 build passed on the complete PR head; the theorem is conditional on declared affine source maps and does not infer external laws.

**Research contribution — affine coordinate compiler (PR #21).** `VLMath.Core.AffineObserverCoordinates` takes a finite basis of the future-observable row space and turns the abstract quotient into a standard coordinate vector, one matrix and bias vector per action, and exact decoders for the original observers. It proves the source law z(T_a x) = M_a z(x) + c_a and that coordinate equality is still exactly all-finite-future equivalence. The compiler is deliberately parameterized by a certified basis; it does not disguise a noncomputable basis choice as an algorithm. [Detailed construction and algorithm contract](docs/AFFINE_COORDINATE_COMPILER.md). The coordinate compiler is merged as PR #21 at `27be946d`; the full pinned Lean 4.36.0 / Mathlib 4.36.0 build passed on its head.

**Research contribution — binary affine certificate checker (PR #22).** `VLMath.Core.BinaryAffineCertificate` introduces a finite GF(2) packet containing basis rows, a right-inverse witness, quotient matrices, affine offsets, observer decoders, and finite-future row witnesses. Its Boolean verifier is proved sound and complete for the packet's finite algebraic equations. Lean also proves that a valid packet spans exactly the future-observable row space, that coordinate equality is exactly all-finite-future observer equivalence, and that dual pullbacks correspond to actual finite-word execution. Regression fixtures accept a valid identity packet, reject corrupted operators and decoders, and demonstrate a two-bit shear where one action reveals a hidden coordinate. The full pinned Lean 4.36.0 / Mathlib 4.36.0 build passed on mainline merge `ba60b628`. [Certificate and coordinate compiler details](docs/AFFINE_COORDINATE_COMPILER.md).

**Cross-repository producer bridge — NCR-006 (merged PR #1).** [Navigable-Compute PR #1](https://github.com/VL-utility/Navigable-Compute/pull/1), merge `ea1e5253`, now exports NCR-006's canonical GF(2) quotient as a source-bound proof-carrying packet. Its high-pivot basis is accompanied by a pivot-derived right inverse and finite action-word/observer generation witnesses. A separate verifier audits the packet, then a hosted workflow builds this Lean kernel, renders the exact NCR-006 output as Lean source, and asks Lean to check the packet and derive exactness theorems. The two-bit hidden-coordinate case passed end-to-end; the producer also checks a 128-bit source with a three-bit quotient (10,269-byte packet). See [the ecosystem mathematics map](docs/ECOSYSTEM_MATHEMATICS_MAP.md).


**Research programme — dynamic local-to-global observation.** VLD and VL-Buildout already contain exact cellular-sheaf/cohomology implementations, while the new future quotient supplies the temporal counterpart. [Dynamic local-to-globality](docs/DYNAMIC_LOCAL_GLOBALITY.md) proposes the chain-map condition under which observer compatibility complexes evolve, their (H^1) obstruction classes acquire dynamics, and the all-future quotient can be formed on the globally consistent state space. This is an agenda, not yet a Lean-verified theorem.

The broader [VL-Utility mathematical landscape](docs/ECOSYSTEM_MATHEMATICS_MAP.md) maps the mathematics and implementations across all 14 repositories, distinguishes abstract theorem targets from finite algorithmic realizations and evidence-bearing runtimes, and records the next formalization priorities.

The core distinguishes source carriers, encodings, observer views, and task semantics. Its theorem families now establish:
- faithfulness exactly characterizes unrestricted predicate expressibility over representation codes;
- equal representation codes induce equal observer views;
- compatible injective code transformations preserve faithfulness;
- an indexed product of partial representations is faithful exactly when the family jointly distinguishes every pair of source objects;
- complementary lossy representations can jointly be faithful even when no individual component is;
- the representation-family product is the indexed observer product over the identity source representation, so both induce exactly the same kernel;
- a family-consistent prediction task is predictable from the joint observer and factors uniquely through the canonical information quotient;
- a safe action policy exists exactly when every family-kernel class has a common valid action;
- a source transition descends to the information quotient exactly when it preserves family indistinguishability;
- source predicates factor through the quotient exactly when they are invariant on family-kernel classes;
- a perfect predictor exists exactly when the task target is constant on observer fibers;
- a globally safe observation-based policy exists exactly when each observed fiber has a common valid action;
- observer refinement preserves prediction and safe-policy existence;
- binary and indexed products provide universal common refinements;
- the quotient by generated observer kernels provides greatest common coarsenings;
- mutual refinement classes form a partial order and, for nonempty representation codes, a Mathlib lattice with products as joins and common coarsenings as meets.
- a three-state M₃ configuration proves the general observer information lattice is not distributive.

The new indexed representation-family result is documented in [REPRESENTATION_FAMILIES.md](docs/REPRESENTATION_FAMILIES.md), with its design recorded in Decision 0012. The follow-on kernel and quotient construction is documented in [REPRESENTATION_FAMILY_QUOTIENTS.md](docs/REPRESENTATION_FAMILY_QUOTIENTS.md). The current observer bridge, including reuse of the indexed observer-family prediction theorem, is documented in [REPRESENTATION_OBSERVER_BRIDGE.md](docs/REPRESENTATION_OBSERVER_BRIDGE.md). The follow-on quotient dynamics and invariant-predicate results are documented in [REPRESENTATION_FAMILY_DYNAMICS.md](docs/REPRESENTATION_FAMILY_DYNAMICS.md). The combination of changing observation frames and all-future closure is documented in [TIME_VARYING_FUTURE_OBSERVER.md](docs/TIME_VARYING_FUTURE_OBSERVER.md), with its design recorded in Decision 0017. It explicitly distinguishes complete index coverage from mathematical faithfulness and treats hash digests as identifiers rather than collision-free encodings. The observer information lattice removes arbitrary differences in view coordinates while preserving the information order. It is not distributive in general, as witnessed by the formalized three-state partition example. Binary meets carry the explicit Nonempty R.Code condition inherited from total refinement maps. The quotient join is constructed from products, and the quotient meet from common coarsenings. See docs/OBSERVER_QUOTIENT.md.

The existence constructions for perfect predictors, policies, and quotient representatives use classical choice; factor maps and their algebraic laws are verified separately. These results do not claim computable learning, cost-optimality, sensor authenticity, or receiver authorization.


**Research contribution — ADE spherical invariant kernel.** The new
`VLMath.Core.SphericalInvariant` development packages the two Klein degrees
into an exact rational Laurent kernel, gives a finite lattice-point
specification for Molien coefficients, and defines exact rational evaluators
for the proposed spin expressions. Exceptional ADE Laurent triples and
selected Poincare-sphere reductions are checked in Lean examples. The
companion Python implementation is dependency-free and is tested against
an independent coefficient specification across 15 ADE degree pairs and
half-integer spins from 0 through 10. The remaining spectral reconstruction
target is documented in [the spherical invariant kernel note]
(docs/SPHERICAL_INVARIANT_KERNEL.md).

## 12. Working standard

We should be willing to investigate ideas that initially seem too large, too strange, or too difficult to fit into existing mathematical language. But no idea receives protection from scrutiny because it is ambitious.

We will make conjectures boldly and label them honestly. We will use computation to explore, not to impersonate proof. We will formalize carefully, document deeply, and preserve the counterexamples that force us to think again.

**The goal is not merely to formalize what is already known. It is to create the conditions under which something genuinely new can be discovered—and then verified.**

---

## References

- [Lean 4 documentation and release notes](https://lean-lang.org/doc/)
- [Lean project setup](https://leanprover-community.github.io/install/project.html)
- [Mathlib 4 — the community mathematics library](https://github.com/leanprover-community/mathlib4)
- [Mathlib dependency and cache guidance](https://leanprover-community.github.io/mathlib_docs/)
