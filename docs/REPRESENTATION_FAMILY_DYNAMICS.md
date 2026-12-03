# Representation-Family Quotient Dynamics

## Purpose

The quotient of a representation family is a canonical information state
space. A runtime or dynamical system can execute on that quotient only when
its transitions preserve the distinctions the family retains.

This module formalizes the exact criterion and the induced transition:

\`VLMath/Core/RepresentationFamilyDynamics.lean\`.

## Transition compatibility

For a deterministic source transition \(T : S \to S\), define

\[
x \sim_F y \implies T(x) \sim_F T(y),
\]

where \(\sim_F\) is the joint indistinguishability relation of the
representation family.

The theorem \`transition_descends_iff\` proves equivalence between:

1. the existence of a transition on the quotient that commutes with the
   canonical quotient constructor; and
2. preservation of the family kernel by the source transition.

When this condition holds, \`quotientTransition\` constructs the induced
quotient transition. The theorem \`quotientTransition_unique\` proves it is
the only transition satisfying the commuting condition.

This gives a useful obstruction as well as a construction: a source
transition that makes previously indistinguishable states distinguishable
cannot be implemented on the quotient without adding information.

## Invariant predicates

A source predicate \(P\) is compatible with the family exactly when

\[
x \sim_F y \implies (P(x) \leftrightarrow P(y)).
\]

The theorem \`predicate_factors_iff_compatible\` proves that these are exactly
the predicates that factor through the quotient. Such predicates are
well-defined properties of quotient states; predicates that vary inside a
family-kernel class are not observable from the family.

If a compatible source transition preserves a compatible predicate, then
the induced quotient transition preserves the quotient predicate. This is
proved by \`quotientPredicate_invariant_under_transition\`.

## Worked example

The example source is \(\mathrm{Bool}\times\mathrm{Bool}\), with a family
that observes only the first coordinate.

- Toggling the second coordinate is compatible with the family kernel and
  therefore descends to the quotient.
- Copying the second coordinate into the first is not compatible. States
  \((false,false)\) and \((false,true)\) are initially indistinguishable,
  but become distinguishable after this transition. No quotient transition
  can represent it.
- The predicate “the first coordinate is true” factors through the quotient
  and remains invariant under the hidden-coordinate toggle.

The example is intentionally small: it isolates the exact information-flow
condition without conflating it with machine implementation details.

## Relevance to runtime and model state

The theorem supplies a general contract for state abstraction:

- choose the information retained by the representation family;
- prove a source transition is congruent with the induced kernel;
- only then execute the induced transition on the quotient;
- require runtime-observable predicates to be kernel-invariant.

For an LLM runtime, a candidate family might expose only selected cache,
scheduler, generation, or model-state coordinates. A state transition can be
abstracted only if it preserves the equivalence induced by those observations.
For example, dropping a hidden state coordinate is safe only when no future
observable transition can make that coordinate relevant.

The Lean results do not yet prove any concrete E-CPU KV-cache, DeltaNet,
scheduler, or device-state abstraction correct. Those systems must supply
their own concrete state carrier, observation family, and transition
compatibility proof.

## Verified status

The quotient construction and representation-observer bridge are already
merged. The dynamics extension is on the current research branch and awaits
the pinned Lean 4.36.0 / Mathlib 4.36.0 build and review.
