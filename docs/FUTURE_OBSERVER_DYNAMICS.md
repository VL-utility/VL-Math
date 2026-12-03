# Future-observer dynamics and the maximal stable quotient

**Status:** Formalized in `VLMath.Core.FutureObserver`; this is an exact
mathematical construction for a declared deterministic transition and an
already declared representation family. The pinned Lean CI build is the
verification gate.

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

Let (X) be a source carrier, let (T : X \to X) be a deterministic
transition, and let (F=(R_i)_{i\in I}) be a family of representations.
Write (T^0=\mathrm{id}) and (T^{n+1}=T^n\circ T). Define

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

## 3. The quotient remains observationally complete

For every time (n) and original observer index (i), the definition
`futureObservation` factors that future observation through the future
quotient. Its representative law is `futureObservation_mk`:

\[
\operatorname{obs}_{n,i}([x])=R_i(T^n x).
\]

The quotient is therefore not merely a stable state abstraction. It is an
exact state space from which the entire declared finite-time observation
trajectory can be recovered.

## 4. Connections across VL-Utility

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

## 5. What this result does not claim

- It does not infer (T) from finitely many observations.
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

## 6. Next formal questions

- Prove finite-horizon quotient refinement and its stabilization bound for
  finite source carriers.
- Compare all-future Moore quotients with exact weighted/Hankel residual
  spaces, including strict rank-versus-class examples.
- Add labelled action families and nondeterministic transitions, where
  successor observations must be handled as sets or relations.
- Add observer acquisition costs and characterize budgeted approximations
  without weakening the proof status of the all-future construction.
