# Decision 0007: Generalize observer products to indexed families

- **Status:** Accepted for deterministic observer families over one fixed representation
- **Date:** 2026-12-01
- **Scope:** Dependent-function products, projections, and universal factorization

## Context

Binary products capture the joint observation of two partial viewpoints.
Sensor configurations and multi-model observers naturally form larger
families. A binary-only interface would force arbitrary grouping and
reassociation at every use site.

## Decision

For an arbitrary index type I and observer family O : I → Observer R,
define the joint observer with view type `(i : I) → (O i).View`.

The indexed product provides:
- one projection refinement for each family member;
- a combined refinement from any observer that refines every member;
- uniqueness of the combined factor map once its component projections
  are fixed.

## Rationale

- It generalizes finite products without hard-coding a particular family size.
- It handles finite sensor arrays, role-indexed views, and mathematical
  observer families through one definition.
- The universal property preserves the same information-order semantics as
  the binary product.
- The dependent function type records the component view type associated
  with each index.

## Consequences

- Every family member must observe the same source representation.
- Infinite products are total mathematical objects; their construction does
  not imply that infinitely many sensors can be physically acquired.
- Runtime systems still use finite, costed and authenticated sensor catalogues.
- Heterogeneous Grounds and asynchronous observation require separate
  compatibility and synchronization contracts.

## Revisit when

Partial sensors, heterogeneous source Grounds, asynchronous acquisition, or
finite-budget index selection require a richer indexed observer interface.
