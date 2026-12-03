# Structural Continuity of Evolving Representation Families

## Purpose

The time-varying dynamics module proves when a source transition induces a
well-defined map between successive information quotients. This extension
characterizes when that map preserves the complete quotient structure.

The formal development is in
**VLMath/Core/RepresentationFamilyContinuity.lean**, with a moving-frame
example in **VLMath/Examples/RepresentationFamilyContinuity.lean**.

## Exact kernel transport

Let \(F_t\) be the current representation family, \(T_t\) the source
transition, and \(\tau(t)\) the next time. Write \(\sim_t\) for the
indistinguishability relation induced by \(F_t\).

The transition is structurally continuous at the quotient level when

\[
x \sim_t y
\quad\Longleftrightarrow\quad
T_t(x)\sim_{\tau(t)}T_t(y).
\]

This is **exact kernel transport**. It has two independent halves:

- **Preservation:** \(x\sim_t y \Rightarrow T_t(x)\sim_{\tau(t)}T_t(y)\).
  This is the existing condition for a well-defined quotient transition.
- **Reflection:** \(T_t(x)\sim_{\tau(t)}T_t(y) \Rightarrow x\sim_t y\).
  This prevents distinct current quotient states from collapsing into one
  next-time quotient state.

The theorem **kernelEquivalentAlongStep_iff** identifies exact kernel
transport with the conjunction of these two conditions.

## Quotient consequences

The theorem **quotientStep_injective_iff_kernelReflecting** proves an exact
criterion: once the quotient transition is well-defined, it is injective if
and only if the source transition reflects the next-time kernel.

If the source transition is surjective, then its quotient transition is
surjective. Thus exact kernel transport together with source surjectivity
makes the quotient transition bijective.

The construction **quotientEquivOfKernelEquivalentAlongStep** packages this
as an equivalence between the current and next information quotients. This
equivalence is a statement about retained distinctions, not about equality
of the raw representation-code types.

Source surjectivity is a convenient sufficient condition for quotient
surjectivity; it is not claimed to be necessary. The exact injectivity
criterion is separate from this sufficient surjectivity condition.

## Worked example: a co-evolving coordinate frame

The source state is \((a,b)\in\mathrm{Bool}\times\mathrm{Bool}\), and the
source transition swaps the coordinates:

\[
T(a,b)=(b,a).
\]

At phase 0, the observer reads the first coordinate; at phase 1, it reads
the second. The frame alternates with the source transition. Therefore the
visible coordinate before the step is exactly the visible coordinate after
the step.

The example proves exact kernel transport, proves source surjectivity, and
constructs an equivalence between the successive quotient types. This
strengthens the earlier result, which established only that the quotient
transition was well-defined.

The stationary-frame control keeps observing the first coordinate. It fails
preservation: states that agree on the first coordinate may disagree on the
first coordinate after swapping. Consequently no quotient transition exists
for that source step under the stationary frame.

## Relationship to FutureObserver

**FutureObserver** constructs the greatest transition-stable subrelation of a
present observation kernel by adding every finite future observation. It
solves the problem of finding a safe quotient when the present observer alone
is not transition-compatible.

This module asks a complementary question. Given a time-indexed family that
already descends, does the transition preserve its quotient distinctions
exactly? Future closure guarantees a well-defined transition; it does not in
general guarantee that the quotient transition is injective or bijective.

The two constructions therefore expose different operations:

- future completion removes distinctions that cannot be maintained under
  future evolution;
- exact kernel transport certifies that an already selected evolving
  representation changes without quotient-level collapse.

## Relevance to substrate changes

A proposed migration from one computational representation to another can
be modeled with:

- a source-state transition describing the migration;
- a current representation family;
- a next representation family;
- an exact kernel-transport proof.

Such a proof says that two source states are indistinguishable before the
migration exactly when their migrated states are indistinguishable afterward.
It is a precise quotient-level continuity contract that can be specialized
to cache layouts, observer coordinates, interpreter state, or an E-CPU
representation.

The present Lean development does not yet prove that any concrete VGI,
E-CPU, or physical substrate migration satisfies this contract. A concrete
adapter must supply its source carrier, representations, transition, and
proof obligations.

## Scope

- Source and target representations share a source carrier.
- Transitions are deterministic and total.
- Exact kernel transport is quotient-level, not raw code equality.
- Quotient bijectivity additionally uses source-transition surjectivity.
- No metric, topology, probability, or physical continuity is assumed.

Quantitative stability, partial transitions, nondeterminism, and changing
source carriers remain separate research questions.
