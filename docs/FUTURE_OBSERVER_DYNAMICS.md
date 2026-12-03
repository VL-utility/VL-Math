# Future-observer dynamics and the maximal stable quotient

**Status:** Formalized in `VLMath.Core.FutureObserver`; this is an exact
mathematical construction for a declared deterministic transition or an
action-labelled deterministic transition system, together with an already
declared representation family. The pinned Lean CI build is the verification
gate.

## 1. The gap between a view and a dynamical state

A static observer family can be a useful compression of a source state
without being a valid state space for the source dynamics. If two source
states have the same current observations but their successors become
distinguishable, the source transition does not descend to the current
quotient. The quotient has forgotten information that later becomes
observable.

The existing `RepresentationFamilyDynamics.transition_descends_iff`
formalizes this obstruction exactly. This development adds a canonical
repair: close the observation family under every finite future iterate of
the declared transition.

Let $X$ be a source carrier, let $T : X \\to X$ be a deterministic
transition, and let $F=(R_i)_{i\\in I}$ be a family of representations.
Write $T^0=\\mathrm{id}$ and $T^{n+1}=T^n\\circ T$. Define

\[
x\equiv_{F,T}^{+}y
\quad\Longleftrightarrow\quad
\forall n\in\mathbb N,\;\forall i\in I,\;
R_i(T^n x)=R_i(T^n y).
\]

Equivalently, the new representation family is indexed by
\(\mathbb N\times I\), with component ((n,i)) encoding the (i)-th
original representation after (n) transitions.

## 2. Main theorem: maximal stable subrelation

The key result is
`RepresentationFamily.stable_relation_subrelation_future`.

For **any** binary relation (Q\subseteq X\times X), if

\[
Q(x,y)\implies x\equiv_F y
\]

and

\[
Q(x,y)\implies Q(Tx,Ty),
\]

then

\[
Q(x,y)\implies x\equiv_{F,T}^{+}y.
\]

Thus future indistinguishability is the greatest transition-stable relation
contained in present indistinguishability. The theorem does not assume that
(Q) is an equivalence relation; in particular it applies to any candidate
stable abstraction relation.

Two immediate consequences are also formalized:

- `future_refines_present`: the future kernel never merges states that a
  current observer already separates.
- `future_transitionCompatible`: the future kernel is preserved by (T),
  by construction.

The existing quotient-dynamics theorem can therefore always construct a
unique deterministic transition on the future quotient:

\[
\overline T([x])=[Tx].
\]

The theorem is conditional only on the supplied source transition and
observation family; it does not claim those declarations correctly model an
external machine or environment.

## 3. Action-labelled dynamics

The source dynamics in the wider VL-Utility ecosystem are often action
labelled: an E-CPU instruction, a Virtual Ground operation, a host action, or
a generated processor operator selects one transition from a family. The
module therefore also defines `actionWordIterate` and
`actionFutureFamily`.

Let (A) be an action alphabet and (T_a:X\to X) the deterministic
transition associated with (a\in A). For a finite word
(w=a_1\cdots a_k\in A^*), write (T_w) for its sequential execution.
The action-future kernel is

[
x\equiv^+_{F,A}y
\iff
\forall w\in A^*,\;\forall i\in I,\;
R_i(T_w x)=R_i(T_w y).
]

The same kernel has a useful *behaviour-tree* interpretation. Each
source state denotes the complete future observation profile

```
behaviour(x) : (finite action words) × (observer coordinates) → observed code
```

The Lean definition is `actionBehavior`. Taking action (a) and then
observing the remaining tree is exactly the (a)-prefixed subtree of the
original behaviour:

[
\operatorname{behaviour}(T_a x)(w,i)
=
\operatorname{behaviour}(x)(a::w,i).
]

Theorems `actionBehavior_shift`,
`actionFutureBehavior_mk`, and
`actionFutureQuotientTransition_behavior_shift` formalize this derivative
law. The quotient is faithfully encoded by these complete behaviour trees;
its induced action is tree-derivative (prefix-shift) semantics. This is the
same structural viewpoint used by deterministic Moore machines and
coalgebraic behavioural semantics: states are identified exactly when their
entire future output behaviours agree. The Lean code proves the stated
factorization and shift laws; it does not claim that arbitrary external
machine states have already been admitted as a correct Ground.

The family is indexed by (A^*\times I). The theorem
`action_stable_relation_subrelation_future` proves that it is the greatest
relation contained in the current observer kernel that is preserved by every
declared action. For each (a\in A), the theorem
`actionFuture_transitionCompatible` permits a quotient transition
(overline T_a([x])=[T_a x]), and
`actionFutureQuotientTransition_mk` verifies the commuting law. Future
observations after any finite action word factor through the same quotient.

This is the more direct formal bridge to the total finite labelled transition
systems in VL-Buildout and the multi-operator affine/nonlinear grounds in
Navigable-Compute. The original single-step construction is retained for
systems represented by one deterministic tick.


## 4. Future completion is an information closure

Write (K_F) for the present indistinguishability kernel of a family and
(C_A(K_F)) for the action-future kernel. The information order is oriented
oppositely to relation inclusion: a smaller kernel retains more distinctions
and therefore represents a more informative observer.

The implementation now proves the three closure-operator laws at the
kernel-relation level:

1. **Extensive in information:** (C_A(K_F)\subseteq K_F). The completed
   observer retains every distinction already present.
2. **Monotone:** (K_F\subseteq K_G) implies
   (C_A(K_F)\subseteq C_A(K_G)). The theorem is
   `actionFuture_monotone`.
3. **Idempotent:** (C_A(C_A(K_F))=C_A(K_F)). The theorem is
   `actionFuture_idempotent`; its key lemma is
   `actionWordIterate_append`, which identifies sequential execution of two
   words with execution of their concatenation.

The maximal-stable-subrelation result supplies the fourth operational
characterization: (C_A(K_F)) is the greatest relation contained in (K_F)
that is preserved by every action. Equivalently, it is the **least
information refinement of the present observer that makes every declared
action descend to the quotient**.

This makes dynamically admissible observers the fixed points of a natural
closure operation. The present Lean proofs establish the laws for
indistinguishability relations induced by representation families. Packaging
this operation directly as an endomorphism of the existing quotient
`Observer.Class` lattice is a follow-on integration task; it should preserve
the current requirement that observers are compared over one fixed
representation.

## 5. The quotient remains observationally complete

For every time $n$ and original observer index $i$, the definition
`futureObservation` factors that future observation through the future
quotient. Its representative law is `futureObservation_mk`:

\[
\operatorname{obs}_{n,i}([x])=R_i(T^n x).
\]

The quotient is therefore not merely a stable state abstraction. It is an
exact state space from which the entire declared finite-time observation
trajectory can be recovered.

### Connection to the Invariant Space context atlas

The Virtual-Ground-Interpreter Invariant Space conjecture treats an
observation context as a sensor, query, experiment, transformation, task, or
observer protocol. A family of contexts (C) induces the signature

[
\sigma_C(x)=(o_c(x))_{c\in C},
\qquad
x\sim_C y\iff\sigma_C(x)=\sigma_C(y).
]

Action-future completion is a particularly structured context refinement:
its contexts are pairs ((w,i)), where (w\in A^*) is a finite admissible
action history and (i\in I) selects an original observer. The signature
coordinate is (o_{(w,i)}(x)=R_i(T_wx)). Thus the future kernel is exactly
the contextual-equivalence kernel for the generated family of all future
action-observation contexts.

This supplies a precise bridge from the Invariant Space proposal to an
existing Lean kernel: no universal metric, topology, or intrinsic coordinate
system is assumed. It formalizes one exact slice of the proposed relational
atlas—the contexts generated by declared actions and observers. It does not
establish the deeper cross-domain usefulness/compactness conjecture (IS-6),
nor does it prove that arbitrary contexts admit a finite representation.

## 6. Connections across VL-Utility

This result joins several existing mathematical developments:

1. **Virtual-Layer-Dynamics / TRACE-001 and TRACE-002.** Multi-observer
   recurrence discovery and active rank-gain inquiry acquire candidate
   transition laws from aligned channels. Once a transition is declared,
   this module answers a different question: what is the coarsest state
   abstraction that remains sufficient for every future observation?
   Finite fitted recurrences remain hypotheses unless a declared-operator
   witness or other source-binding evidence is supplied.

2. **VL-Buildout / contextual quotients.** Finite-horizon task quotients
   refine as the horizon grows. The construction here is their
   representation-family analogue over all finite horizons at once. The
   finite-state stabilization bound from the contextual-quotient work is a
   useful next specialization, but is not assumed for arbitrary carriers.

3. **Navigable-Compute / Moore and weighted residuals.** The future kernel
   is the state-level future-observation equivalence underlying a Moore
   quotient. A future weighted/Hankel realization may then compress the
   linear span of future outputs further. Those are distinct compressions:
   deterministic residual classes and linear feature rank are not the same
   object and must not be conflated.

4. **The Virtual Layer, E-CPU, VL-64 and VL-I.** A cache, scheduler,
   processor, model, or hosted page may be represented by a partial family of
   views. The future kernel gives the mathematical condition for treating
   those views as a state abstraction under a declared transition. It is a
   contract to prove against concrete source transitions—not evidence that a
   particular runtime, KV-cache, network path, or model implementation has
   already met it.

## 7. What this result does not claim

- It does not infer $T$ from finitely many observations.
- It does not prove that an observed recurrence is the external system's
  actual transition law.
- It does not provide a finite algorithm for an arbitrary infinite carrier
  or infinite observer family.
- It does not make a quotient resource-optimal.
- It does not establish authenticated observation, synchronization, or
  runtime authorization.

A finite implementation must declare its horizon, feature budget, and
evidence scope. If a required distinction lies beyond that horizon, the
result is a finite-horizon approximation, not this all-future quotient.

## 8. Next formal questions

- Prove finite-horizon quotient refinement and its stabilization bound for
  finite source carriers.
- Compare all-future Moore quotients with exact weighted/Hankel residual
  spaces, including strict rank-versus-class examples.
- Extend the action-labelled result to nondeterministic transitions, where
  successor observations must be handled as sets, relations, or may/must
  semantics.
- Add observer acquisition costs and characterize budgeted approximations
  without weakening the proof status of the all-future construction.
