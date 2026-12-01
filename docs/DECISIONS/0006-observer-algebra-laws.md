# Decision 0006: Observer refinement forms an information preorder with algebraic products

- **Status:** Accepted for deterministic observers over one fixed representation
- **Date:** 2026-12-01
- **Scope:** Refinement composition, observer equivalence, and product laws

## Context

Binary observer products provide a universal way to combine partial
viewpoints. To use this construction compositionally, refinement must behave
predictably under identity, composition, reordering, regrouping, and repeated
observation.

## Decision

Treat a refinement arrow as an information-order map from a finer observer
to a coarser observer. Define:
- identity and transitive composition of factor maps;
- observer equivalence as refinement in both directions;
- product monotonicity under refinement of either component;
- commutativity, associativity, and idempotence of products up to observer
  equivalence.

## Rationale

- It makes sensor composition algebraic rather than case-specific.
- Observer equivalence captures different coordinate representations of the
  same distinctions without requiring definitional type equality.
- Product laws can be stated with explicit factor maps, keeping assumptions
  inspectable.
- Monotonicity supports incremental refinement of multi-sensor systems.
- The construction remains independent of task semantics and costs.

## Consequences

- The current order is a preorder; antisymmetry is available only after
  quotienting by observer equivalence.
- Binary products act as joins in the information ordering where finer means
  more informative; the opposite loss ordering reverses this interpretation.
- Common coarsenings and full lattice structure are not yet formalized.
- All maps remain relative to a fixed source representation.

## Revisit when

Heterogeneous Grounds, stochastic observations, synchronized sensor streams,
or costed refinement morphisms require additional compatibility and
resource semantics.
