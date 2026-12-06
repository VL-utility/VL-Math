# Invariant contracts and preservation calculus

## Purpose

An invariant is not an unqualified statement that something "does not
change." It is a value attached to a domain, together with a declared class
of transformations under which that value is required to remain equal.

The Lean core is in `VLMath/Core/InvariantSpec.lean`. It separates three
questions:

1. **What is being measured?** An `InvariantSpec` assigns a value to every
   source state.
2. **Which transformations must preserve it?** `PreservedBy` and
   `PreservedUnder` make the transformation scope explicit.
3. **Can a representation express it?** `FactorsThrough` is equivalent to
   constancy on the encoder's fibers.

These are independent obligations. A transition may preserve a quantity
that a lossy observer cannot recover; a representation may encode a
quantity that the transition does not preserve.

## Formal kernel

### Value-valued invariant

`InvariantSpec S Value` contains a function:

```lean
value : S.Carrier -> Value
```

Using `Value = Prop` models a state predicate. Other choices model
conserved labels, algebraic quantities, finite observer codes, and similar
data. The specification itself makes no preservation claim.

### Preservation scope

For a single state transformation `step`, `I.PreservedBy step` means:

```
I.value (step source) = I.value source
```

for every source state.

For a declared family of transformations
`apply : Transform -> Carrier -> Carrier`,
`I.PreservedUnder Transform apply` means the equality holds for every
transformation in that family. No group or monoid laws are assumed by this
generic layer. Applications that need closure, inverses, composition, or an
action law must state those separately.

A one-step proof yields preservation under every finite iterate. This is
proved without assuming the carrier is finite. It does not automatically
extend to infinite limits, discontinuous maps, or topological closures.

### Representation adequacy

For an encoder `R.encode`, the invariant descends to the image of the
representation exactly when:

```
R.encode x = R.encode y -> I.value x = I.value y
```

The theorem `factorsThrough_iff_constantOnFibers` proves both directions.
The factor is defined only on `Set.range R.encode`, so it does not require
an arbitrary default value for codes that no source state can produce.

This is the value-valued generalization of the existing predicate
representability and quotient-factorization ideas. It provides a direct
criterion for whether an observer/representation has erased information
needed by a particular invariant.

### Transport across representations

`preservedBy_of_surjective_intertwining` transfers exact preservation
between source and target dynamics when:

- the representation map is surjective;
- corresponding states have equal invariant values; and
- the map intertwines the two transitions.

The surjectivity hypothesis is deliberate. Without it, the conclusion is
only justified on the image of the representation map. This prevents a
local commuting diagram from being silently promoted into a global target
claim.

## Order and metric contracts

Two companion modules extend exact equality without overloading its meaning.

### Ordered preservation

`VLMath/Core/InvariantOrder.lean` defines:

- `NonIncreasingBy`: the invariant value after a step is less than or
  equal to its previous value;
- `NonDecreasingBy`: the invariant value after a step is greater than or
  equal to its previous value.

Both require only a `Preorder`. Their iteration theorems show that a
one-step order law composes over every finite trajectory. The non-increasing
orientation fits rank descent and consumed-resource accounting; the
non-decreasing orientation fits accumulated counters and progress measures.

The same module defines `ParetoNonIncreasingBy` for a vector-valued
invariant. It requires every declared coordinate to be non-increasing, and
its finite-iterate theorem preserves that relation coordinate by coordinate.
This is the correct starting point for latency/energy/bytes or
verification/recovery budgets: it does not hide trade-offs inside an
arbitrary weighted sum. A three-coordinate natural-valued example exercises
the rule.

These theorems give bounds relative to the same trajectory's initial state.
They do not by themselves establish a global resource budget or prove that
a decreasing rank eventually reaches a goal. Termination additionally needs
a well-founded relation, a suitable codomain, and a strict-decrease law.

### Metric deviation and coordinate transport

`VLMath/Core/InvariantMetric.lean` defines `DeviationAtMost` using a
`PseudoMetricSpace`. A one-step deviation of at most epsilon accumulates
to at most n times epsilon after n steps, by the triangle inequality.

This is a worst-case additive bound. It assumes neither independence nor a
probability distribution, and it does not claim sublinear accumulation.
Exact preservation is recovered as the zero-error special case.

The companion `NonExpansiveMap` contract states that a coordinate map
cannot enlarge distances. Consequently, it transports an existing error
radius without shrinking the stated uncertainty. The module also formalizes general Lipschitz maps with factor K: a
nonnegative K transports an input radius epsilon to K times epsilon. This
makes uncertainty amplification explicit rather than incorrectly assuming
every coordinate conversion is non-expansive. The examples prove that
doubling a real coordinate is 2-Lipschitz and therefore doubles a certified
error radius.

A worked example measures a natural-number position in the real metric:
each successor step adds at most one unit of deviation, and the n-step
bound is n.

## Time-varying observer quotient transport

`VLMath/Core/InvariantEvolution.lean` connects the value-valued invariant
contract to the existing non-autonomous representation-family dynamics.

A time-indexed invariant descends at time t exactly when its value is
constant on the family-indistinguishability classes at t. If the source
transition transports the current invariant value to the next invariant
value, and those values are representable by their respective observer
families, the induced quotient transition preserves the corresponding
quotient invariants. This works even when the current and next quotient
carriers differ and the invariant itself changes with time.

The positive example reuses the alternating moving-frame system from
`RepresentationFamilyEvolution`. Its nonconstant invariant reads whichever
coordinate the current observer exposes. The source swaps coordinates while
the observer phase alternates, so the observed invariant remains equal
across the quotient transition. A negative control proves that a hidden
coordinate cannot descend through a fixed observer that has erased it.



## Closed-trap obstruction certificates

`VLMath/Core/InvariantTrap.lean` formalizes a goal-reachability refusal
certificate independently of any one selected processor. It contains an
admissible initial state, a trap containing that state, a goal-exclusion
proof, and closure under every edge allowed by the declared transition
relation.

The central theorem proves that every trajectory starting at that state and
following only allowed edges stays in the trap and therefore never reaches a
goal. This is stronger than showing that one particular processor fails: it
rules out every processor whose transitions remain within the declared
allowed-edge relation.

A companion `SymmetryClosedTrapCertificate` carries the additional proof
that the trap is a union of complete orbits of a declared monoid action.
The theorem kernel does not generate the trap or its orbit decomposition;
it verifies and consumes the supplied certificate.

The core also connects trap closure directly to well-founded navigation:
if a processor is required to strictly descend until disabled, disabled
states are goals, and every enabled processor transition is one of the
allowed edges, a closed trap yields a contradiction. This makes the trap a
refusal certificate for the whole class of progress-guaranteeing processors,
not only a statement about arbitrary paths.

The two-state example has initial state 1, goal 0, and only the edges
1→2 and 2→2. Its trap is {1,2}, so no legal path reaches the goal. This
captures the logical shape of NCI-001's closed-trap refusal; the finite
geometry constructor and independent orbit-level checker remain outside
this Lean module.

## Symmetry-equivariant locality and conservation

`VLMath/Core/InvariantGeometry.lean` refines goal-reaching navigation
with an explicit monoid action on the source carrier. A
`NavigationGeometryContract` requires:

- symmetry transformations preserve enabled states, goals, safety, and the
  declared progress rank;
- each symmetry acts isometrically in the declared pseudo-metric;
- enabled source transitions commute with the symmetry action;
- a separate observable is conserved by enabled transitions and invariant
  under the symmetry family;
- goal states are fixed points; and
- every enabled transition stays within a declared displacement radius.

The module proves that an equivariant transition still strictly decreases
the symmetry-invariant rank after any declared symmetry transformation. It
also derives that transformed enabled states remain enabled, and that
equivariance plus isometry transports the same locality radius to every
symmetry-transformed representative. Direct lemmas expose conservation,
goal absorption, and one-step locality.

This is closer to the structural requirements of NCI-001: orbit-level
processor construction can be based on an actual action and an isometric
metric, while rank descent remains compatible with every transformed
representative. The current structure formalizes the obligations and their
immediate consequences; it does not construct the symmetry action, derive
the orbit graph, or prove the finite candidate enumeration theorem.

## Goal-reaching navigation, safety, and Pareto bounds

`VLMath/Core/InvariantNavigation.lean` adds a navigation contract over a
supplied deterministic transition rule. It requires a natural-valued rank
that strictly decreases while enabled, an explicit goal condition for every
disabled state, a safety predicate preserved along enabled transitions, and
componentwise non-increase of a declared cost vector.

The main theorem proves that any execution trace following this contract
reaches a state that is simultaneously:

- a goal;
- safe, provided its initial state was safe; and
- bounded in every declared resource coordinate by its initial cost vector.

This combines termination, safety preservation, and Pareto accounting in one
trajectory theorem. It also exposes the *first* disabled index and proves
that every earlier state was enabled, so the proof obligations apply only to
the actual execution prefix.

The construction is a formal contract layer for
[NCI-001 — From required invariants to a transformation space](https://github.com/VL-utility/Navigable-Compute/blob/main/docs/NCI-001.md).
NCI-001 derives shortest goal-distance ranks on a finite symmetry-orbit
quotient, and then chooses transitions that reduce rank by exactly one while
respecting conservation, forbidden-state safety, locality, and equivariance.
The Lean navigation theorem starts after a transition/rank pair has been
supplied; it proves goal reachability and safety but does not yet formalize
NCI-001's orbit compiler, candidate-set enumeration, Bellman-rank audit, or
closed-trap obstruction generator.

The predecessor example supplies a simple exact instance: the natural number
is the goal-distance rank, zero is the goal, the initial interval is the
safety region, and the resource vector is Pareto non-increasing. It proves
that the trace reaches zero while remaining safe and respecting all resource
bounds.

## Well-founded termination and explicit obstructions

### Termination from strict rank descent

`VLMath/Core/InvariantTermination.lean` defines a transition that strictly
decreases an invariant whenever its enabled predicate holds. If the rank's
strict order is well-founded, every trace that follows the transition while
enabled must eventually reach a disabled state.

The theorem does not assume that the source-state carrier is finite, and it
does not require a numeric countdown bound. The rank may live in any type
with a well-founded strict relation. It is important that the enabled
predicate is explicit: a halted processor need not supply a meaningful
outgoing transition.

The companion theorem `exists_first_disabled_with_paretoBound` combines
termination with resource discipline. It finds the first disabled state and
proves that every coordinate of a declared Pareto cost invariant is no
greater there than at the initial state. The monotonicity obligation is only
required while the processor is enabled; behavior after halt is irrelevant.
A predecessor-on-natural-numbers example checks both termination and the
componentwise cost bound.

### Obstruction certificates

`VLMath/Core/InvariantObstruction.lean` introduces two concrete forms of
failure witness.

First, if an invariant cannot factor through a representation, the theorem
constructs a pair of source states that the encoder identifies but whose
invariant values differ. This makes representational failure inspectable.

Second, for a linear compatibility equation
`coboundary x = offset`, a dual obstruction is a linear functional that
annihilates the image of the coboundary map but is nonzero on the proposed
offset. Such a functional proves that no global section exists:

$
y \circ \delta^0 = 0,
\qquad y(c) \ne 0
\quad\Longrightarrow\quad
\nexists x,\ \delta^0 x = c.
$

This is the abstract form of the VLD sheaf solver's dual-cocycle witness.
The core also defines a `DualObstructionCertificate` record carrying the
functional, the proof that it annihilates the coboundary, and the proof that
it detects the offset. The record can be passed directly to the
no-global-section theorem; it is not merely a Boolean or existence flag.
The soundness theorem is valid for modules over a declared semiring and does
not assume finite dimension. For modules over a division ring, the quotient
by the coboundary image is projective, so the converse is also formalized:
an offset lies outside the coboundary image exactly when a dual obstruction
exists. No finite-dimensional assumption is required. A more general
ring-module converse is stated under explicit projectivity of the quotient.
The remaining gap is constructive extraction of a canonical or
minimal-support witness, and its localization to specific sheaf edges; the
existence theorem itself does not supply that algorithm.

The example uses two opposing edge restrictions. A valid global potential
forces their offsets to sum to zero; the proposed offsets `(1, 0)` have
nonzero cycle holonomy, witnessed by the cycle-sum functional. This is a
small exact model of a local-compatibility obstruction.

## Orbit descent and stabilizer compatibility

`VLMath/Core/InvariantOrbit.lean` formalizes the local algebraic condition
under which a choice on one source symmetry orbit extends consistently to a
target orbit.

Fix actions of one monoid on a source carrier and a target carrier, together
with points $s$ and $t$. Two acting elements are equivalent at the source
when they produce the same source point:

$$
g \sim_s h \quad\Longleftrightarrow\quad g\cdot s=h\cdot s.
$$

The proposed orbit assignment sends the source representative $g\cdot s$
to $g\cdot t$. It is well-defined precisely when every source coincidence
is also a target coincidence:

$$
g\cdot s=h\cdot s
\quad\Longrightarrow\quad
g\cdot t=h\cdot t.
$$

The theorem `exists_orbitFactor_iff_kernelCompatible` proves both directions:
a factor map from source-orbit classes into the target orbit exists exactly
when this kernel-compatibility condition holds. The map is defined only into
the target orbit, so it does not invent values outside the reachable orbit.

The theorem `orbitFactor_unique` completes the quotient universal property:
there is at most one factor map whose values on represented group elements
agree with the target-orbit assignment. Thus compatible orbit assignments
descend uniquely, rather than merely admitting some extension.

When the acting monoid is a group, the theorem
`kernelCompatible_iff_stabilizerIncluded` identifies this condition with
stabilizer inclusion:

$$
\operatorname{Stab}(s)\subseteq\operatorname{Stab}(t).
$$

The theorem `targetOrbit_ncard_dvd_sourceOrbit_ncard` then derives the
corresponding orbit-cardinality divisibility from stabilizer inclusion. For
finite cyclic actions, this is the familiar period rule: the target orbit
size divides the source orbit size. This formalizes the algebraic constraint
used by NCI-001 before any finite geometry is considered.

The present module does **not** enumerate finite geometric target candidates,
build the quotient graph, compute shortest-goal ranks, or generate the full
shortest-progress transition family. Those remain separate algorithmic
extensions.

The abstraction deliberately accepts arbitrary actions and does not assume
finiteness, faithfulness, or transitivity. It isolates the exact consistency
condition before finite geometric, metric, conservation, or goal-rank
constraints are layered on top.

## Finite-horizon composition across changing observers

`VLMath/Core/InvariantEvolution.lean` now composes observer-quotient
transitions over an arbitrary finite horizon.

The time index is iterated by the evolution's own `next` map. At each
step the source quotient is built from the current representation family,
while the target quotient is built from the next family. The quotient
carriers therefore need not remain the same type or preserve the same
partition.

The construction `quotientIterate` composes these dependent quotient
transitions. The theorem `quotientIterate_preservesInvariant` proves that
a time-indexed value invariant retains its value from the initial quotient
state through every finite number of steps, provided:

1. the source transition is kernel-compatible at every phase, so each
   quotient transition is well-defined;
2. the invariant is constant on every observer kernel at every phase, so it
   descends to each quotient; and
3. the source transition transports the current invariant value exactly to
   the next phase's invariant value.

The theorem allows both the observer partition and the invariant itself to
change over time. It is a finite composition result; it makes no claim about
an infinite-time limit or a convergent observer sequence.

The moving-frame example exercises this result. One phase exposes the first
Boolean coordinate and the next exposes the second, while the source swaps
the coordinates in lockstep. The new theorem
`movingFrame_quotientIterate_preservesInvariant` proves exact invariant
preservation for every finite horizon, not only for a single transition.
The fixed-frame negative control remains: if the observer does not move
with the source, the transition does not descend.

## Future completion and delayed observability

`VLMath/Core/TimeVaryingFutureObserver.lean` constructs a future-completed
representation family. Its component at horizon n applies the observer
scheduled n transitions ahead to the source state reached after those n
transitions. Both the source dynamics and the observation frame may change.

The future-indistinguishability kernel is contained in the present
indistinguishability kernel: states that agree at every future horizon
necessarily agree now. Consequently, any invariant that already descends
through the present observer also descends through the future-completed
observer. `InvariantEvolution` now packages that implication as
`futureInvariantCompatible_of_presentCompatible` and constructs the
corresponding future-quotient invariant.

The converse need not hold. Future observations can reveal distinctions
that the present observer has erased. The fixed-frame Boolean example makes
this exact: the present observer reads only the first coordinate, while the
source swaps its coordinates at each step. Horizon zero observes the first
coordinate; horizon one exposes the original second coordinate through the
same fixed frame. The theorem
`fixedFrame_futureFamily_jointlyFaithful` proves that agreement across the
future family forces equality of both source coordinates. The derived
`fixedFrame_futureProduct_faithful` proves that its joint product
representation is faithful.

This yields a sharp contrast: the hidden second-coordinate invariant cannot
descend through the present-only quotient, but
`fixedFrame_hiddenCoordinate_descends_through_future` proves that it does
descend through the future-completed quotient. This is not prediction or
guessing: it is an exact representation result, conditional on the declared
source transition and the supplied future observation schedule. It does not
claim that arbitrary hidden state becomes observable, nor that a finite
implementation can inspect an infinite horizon at once.

The new theorem `futureProduct_factorsThrough_iff_compatible` connects the
future-family product code directly to generic representation adequacy. If
an invariant still fails to descend even through the complete future family,
`exists_futureFiberObstruction_of_not_compatible` returns a concrete pair:
the states have identical codes across the entire future product but
different invariant values. This reuses the repository's existing
proof-carrying fiber-obstruction type rather than introducing a second
incompatible witness format.

## Finite-state future-observer lasso certificates

`VLMath/Core/FiniteFutureObserver.lean` adds a finite-state reduction for
future-completed observers.

For two source trajectories, the augmented state records three things at
each horizon: the current observer phase, the left source state, and the
right source state. The theorem `exists_futurePair_lasso` proves that when
the observer-phase type and source carrier are finite, two distinct future
horizons have the same augmented state. Since the paired transition is
deterministic, that equality propagates to every equal offset after the
repeated state.

The resulting certificate is a finite prefix and a later return index. Their
positive difference is a cycle length, so the infinite paired future is
described by a finite prefix followed by a repeating cycle. Crucially, the
certificate tracks both source trajectories in the same augmented state;
it therefore preserves the comparison needed for observer
indistinguishability, not merely the periodicity of each source trajectory in
isolation.

The fixed-frame Boolean swap example has an exact two-step return from
horizon zero. Its observer phase toggles, both source coordinates swap, and
the augmented state returns to its initial value. The example theorem
`fixedFrame_futurePair_periodic_two` propagates that return to all later
offsets, while `fixedFrame_futurePair_has_finite_lasso` also exercises the
generic finite-state result.

The bound is now quantitative. The theorem
`futurePairStateSpace_card` computes the augmented state-space size as

`Nat.card Time * Nat.card Source ^ 2`.

`exists_futurePair_repetition_bounded` applies finite pigeonhole to the
first one-more-than-cardinality horizons, and
`exists_futurePair_lasso_bounded` derives a return index no greater than
the augmented state count. The theorem
`futureIndistinguishable_iff_cardBoundedPrefix` removes the existential
lasso witness from the verification interface: it proves that checking
component observations only for horizons strictly below that state count is
necessary and sufficient for agreement at every future horizon.

To preserve type correctness when observer code types vary with phase,
`phaseObservationCode` and `futureObservationCode` package each code type
with its value in a dependent pair. The finite-prefix proof transports these
packages using the phase and source-state equalities, while retaining the
original component-code equality as the public criterion.

The verifier is now packaged as a finite profile. The type
`FutureVerifierIndex` is the product of the bounded horizon range and the
observer index set. `futureObservationProfile` maps each source state to its
type-carrying observation at every verifier index, and
`futureIndistinguishable_iff_profile_eq` proves that two states are
future-indistinguishable exactly when these finite profiles are equal.
`futureVerifierIndex_card` gives the exact number of profile entries:
`Nat.card (Time × (Source × Source)) * Nat.card Index`. Thus the verification
workload is the augmented paired-state count multiplied by the number of
observer components, when the index set is finite.

The Boolean fixture uses a single observer component, so its profile has
exactly 32 entries. `fixedFrame_futureProfile_eq_iff` exercises the profile
equivalence, and `fixedFrame_futureVerifierIndex_card` proves the exact
32-entry count. The finite profile is a concrete object that can be compared
or serialized by an independent verifier; each entry retains its own code
type as well as its encoded value.

The lasso now yields a finite verification criterion, not only a
periodicity statement. `futurePairStateAt_representative_below` proves that
every horizon has an equivalent representative strictly before the lasso's
return index. `futureIndistinguishable_iff_finitePrefix` then proves that
agreement at every future horizon is equivalent to agreement throughout
that finite prefix. The combined theorem
`futureIndistinguishable_iff_lasso_and_finitePrefix` packages both parts:
a paired lasso witness plus the finite-prefix observer equalities are
necessary and sufficient for future indistinguishability. With a finite
observer index type, the prefix criterion is a finite set of component-code
equalities suitable for an independent verifier.

The Boolean fixture makes the numerical bound concrete. It has two
observer phases and two independent source states, each in
`Bool × Bool`, so its augmented state space has exactly
`2 × 4 × 4 = 32` elements. The example theorems
`fixedFrame_futurePair_has_lasso_bound_32` and
`fixedFrame_futureIndistinguishable_iff_first_32` prove that a finite
prefix of 32 observations is sufficient and necessary for this system.

This result is limited to deterministic systems with finite phase and source
carriers. For infinite state spaces, no finite lasso is claimed. It does not
imply a short discovery cost or that arbitrary infinite-time observations
can be computed in constant time; it provides a finite certificate when the
declared state space is finite.

## Cross-repository evidence and operation continuity

The new FileVisor and AlgoSolve forks expose contracts that are now being
formalized in \`VLMath/Core/ObservationContinuity.lean\` and
\`VLMath/Core/KoopmanObserver.lean\`.

### Revision-bound observation

\`RevisionPin\` records source identity, revision identity, and validator
strength. \`RevisionPin.reusableUnder\` permits reuse only for a matching
source and revision with matching strength: a strong pin is directly
reusable, a weak pin requires explicit opt-in, and an unknown pin never
authorizes reuse. These are reuse-admissibility rules; they do not authenticate
a remote server or prove that the source itself is truthful.

\`ObservationReceipt\` binds the pin to an exact range, payload digest,
evidence scope, and resource vector. \`EvidenceScope.covers\` makes the
scope-order explicit: a complete-object receipt can support a verified-range
claim, but a verified range alone cannot support a complete-object claim.
This prevents a downstream interpretation from silently strengthening
the scope of its input evidence.

\`ResourceVector.le\` and \`ResourceVector.within\` express componentwise
budgets. \`ResourceVector.within_of_le\` proves that reducing consumption in
each resource coordinate preserves budget compliance.

### Pure operation replay

\`PureOperationState\` models the prepared, committed, and published phases
of FileVisor's deterministic operation ledger. The transition functions
\`commitPureOperation\` and \`publishPureOperation\` support:
- commit from prepared;
- idempotent recommit of the same result digest;
- rejection of a conflicting result digest;
- publication only after commit; and
- idempotent republishing of an already published result.

The model is deliberately about pure result artifacts. It does not claim
exactly-once behavior for arbitrary external side effects; that requires
cooperation from the system that owns each effect.

### Koopman-stable observer features

\`VLMath/Core/KoopmanObserver.lean\` defines the Koopman pullback
\(U_F(g)=g\\circ F\) on Boolean-valued observables over \`ZMod 2\`.
\`KoopmanPullbackStable\` states that a feature subspace is preserved by
one-step pullback, and \`koopmanStable_iterates\` proves that every finite
future pullback remains in the same subspace.

The Boolean coordinate-swap fixture proves that the first-coordinate
observable pulls back to the second coordinate and vice versa. The span of
those two observables is stable, so the infinite sequence of future readings
is represented inside one finite-dimensional invariant feature space.
The theorem `booleanSwap_koopmanIterate_periodic_two` further proves that
every observable's future pullback repeats after two steps under the swap;
`booleanFirst_futurePullbacks_periodic_two` specializes this recurrence to
the first-coordinate sensor.

This is the exact algebraic compression condition relevant to AlgoSolve's
finite-field Koopman models. It is distinct from an attempted closure that
was truncated by a search or term limit: only an actually proved stable
subspace justifies exact future-observable compression.

### Adaptive routing evidence

\`VLMath/Core/AdaptiveRouting.lean\` formalizes the regime-level part of
AlgoSolve's learned routing score. \`RegimeRoutingCounts\` records trials,
successful outcomes, and obstruction-tagged failures, with bounds ensuring
that each count is consistent with the sample total.

\`betaPosteriorSuccess\` states the Beta-Bernoulli posterior mean used to
estimate the probability that a perspective succeeds in a structural regime.
The theorems \`betaPosteriorSuccess_pos\`,
\`betaPosteriorSuccess_lt_one\`, and
\`betaPosteriorSuccess_mono_successes\` prove that proper positive priors
yield a valid nontrivial estimate and that, at fixed trial count, additional
successes cannot lower it.

\`routingObstructionRate\` and \`routingObstructionPenalty\` encode the
smoothed, regime-conditioned obstruction factor. The theorem
\`routingObstructionPenalty_mono\` proves that additional obstruction evidence
cannot lower the penalty when the trial count is fixed.
\`obstructionAdjustedRoutingScore_mono\` lifts that result to a nonnegative
base score.

This is a formal contract for how telemetry changes a routing preference.
It does not prove that a chosen perspective is correct, optimal, satisfiable,
or complete. Exact solver witnesses still need their independent verifier;
a heuristic search failure remains a non-proof.

### Incremental finite verifier

\`VLMath/Core/IncrementalFutureVerifier.lean\` adds a cursor that advances
the observer phase and both candidate source states under the declared
evolution. Its scan reports the first horizon with a nonempty component
mismatch set. A paired lasso certificate bounds the required scan to the
finite prefix before the repeated paired state. The theorem
\`verifyFutureWithLassoCertificate_none_iff\` connects this finite scan to
infinite-future indistinguishability.

The finite lasso and Koopman closure serve complementary roles. A lasso
provides finite completeness for a finite deterministic paired-state
system; an exact Koopman invariant subspace may provide a smaller algebraic
representation for future observables. Neither theorem implies the other.

## Invariants descending through orbit representations

`VLMath/Core/InvariantOrbitRepresentation.lean` connects the group-action
quotient to the value-valued invariant and representation-adequacy layers.

The orbit representation assigns each source state its complete group orbit
as a quotient code. The theorem
`constantOnOrbitFibers_iff_preservedUnderAction` proves that an invariant
is constant on these representation fibers exactly when it is unchanged by
every acting group element:

$
I(g\cdot x)=I(x) \quad \text{for all } g,x.
$

Composing this result with
`InvariantSpec.factorsThrough_iff_constantOnFibers` yields
`factorsThrough_orbitRepresentation_iff_preservedUnderAction`: an
invariant descends to a well-defined value on the orbit quotient if and only
if the group action preserves it.

This is a useful separation of obligations. Orbit equivalence determines
which states the observer identifies; action preservation determines
whether a particular observable survives that identification. The result
does not assert that every source property is orbit-invariant, nor does it
choose a preferred representative of an orbit.

## Non-claims and next extensions

The current layer now covers exact preservation, order monotonicity,
componentwise Pareto descent, bounded metric deviation, Lipschitz error
transport, time-varying observer-quotient descent and finite-horizon composition, well-founded termination,
and soundness plus division-ring completeness of linear dual obstruction witnesses.

It does **not** yet formalize:

- the concrete cyclic-generator representation used by NCI-001, symmetry-orbit
  candidate enumeration, and a constructive equivariant shortest-progress
  processor generator;
- an independent Lean implementation of the finite geometry trap-search and
  minimal closed-orbit-trap extraction algorithms;
- invariant-subspace and spectral invariants, or infinite-dimensional
  closure/density claims;
- a constructive Lean algorithm that extracts a canonical or minimal-support
  dual witness and localizes it to conflicting sheaf edges;
- provenance, authority, epochs, or evidence-status metadata.

Those should be separate contracts built on demonstrated needs. In particular,
an evidence label such as *Lean-verified*, *finite checker*, *experiment*,
or *conjecture* describes the status of an artifact, not a mathematical
property of the invariant itself. The repository's review and build process
must continue to establish that status.

## Repository connections

This module is intended to compose with, not replace:

- `InvariantOrder`: monotone ranks and order-valued progress measures;
- `InvariantMetric`: bounded deviations and non-expansive / Lipschitz coordinate maps;
- `InvariantEvolution`: invariant descent and finite-horizon preservation through time-varying observer quotients;
- `InvariantTermination`: finite execution from well-founded strict rank descent;
- `InvariantNavigation`: safe goal reachability with Pareto resource bounds;
- `InvariantGeometry`: monoid-action equivariance, isometry, locality, and conservation contracts;
- `InvariantOrbit`: orbit-factor existence and the exact stabilizer-inclusion criterion;
- `InvariantTrap`: closed-trap certificates that rule out every legal goal-reaching path;
- `InvariantObstruction`: explicit representation-fiber witnesses and dual linear obstruction alternatives;
- `Representation`: faithfulness and predicate representability;
- `RepresentationFamily`: joint indistinguishability and quotient factorization;
- `RepresentationFamilyEvolution`: time-varying kernel compatibility and quotient transitions;
- `TimeVaryingFutureObserver`: future completion, delayed observability, and maximal stable subrelations;
- `FiniteAffineCertificate`: exact finite-dimensional observable-space certificates;
- `Navigable-Compute/NCI-001`: symmetry-equivariant shortest-progress transition synthesis and closed-trap refusal.

The external Anthropic and OpenAI research collections remain comparative
inputs. Their infinite-dimensional invariant-subspace results and
transformation-relative geometric quantities should be translated into VL
contracts only after their domains, maps, and assumptions are stated
independently.
