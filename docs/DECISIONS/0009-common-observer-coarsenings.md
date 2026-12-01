# Decision 0009: Common coarsening is the quotient by the generated union of observer kernels

- **Status:** Accepted for deterministic observers over one fixed representation with nonempty code
- **Date:** 2026-12-01
- **Scope:** Greatest common coarsening and quotient factorization

## Context

Binary products provide the finest common refinement of two observers. The
dual operation should provide their greatest common coarsening.

The coarsening must identify codes connected by either observer's
indistinguishability relation. Since the union of two equivalence relations
need not itself be transitive, simply taking their union or intersection is
incorrect.

## Decision

Generate an equivalence relation on representation codes from:
- equality under the first observer;
- equality under the second observer;

then close under reflexivity, symmetry, and transitivity. Define the common
coarsening as the quotient of representation codes by this generated
relation.

Both input observers refine the quotient observer. Any other common
coarsening is constant on each generated class, so its observation map
factors uniquely through the quotient.

## Rationale

- The construction is the order-theoretic dual of the observer product.
- It captures transitive chains of identifications across both kernels.
- The quotient universal property proves maximality, not merely compatibility.
- A nonempty representation-code type is needed to totalize refinement maps
  over unobserved values in the declared observer view types.

## Consequences

- Binary observer products and common coarsenings provide join and meet
  operations in the refinement information order over one fixed
  representation, subject to the nonempty-code hypothesis for the meet.
- The quotient representative maps use classical choice.
- The theorem says nothing about sensor trust, cost, or execution authority.
- Heterogeneous Grounds and noisy channels remain outside this construction.

## Revisit when

Empty code types, partial observers, heterogeneous representations,
probabilistic views, or indexed coarsenings require richer semantics.
