# Decision 0010: Quotient observers by mutual refinement to obtain a partial order

- **Status:** Accepted for observers over one fixed representation
- **Date:** 2026-12-01
- **Scope:** Observer equivalence classes and binary information order

## Context

Refinement of concrete observers is reflexive and transitive, but not
antisymmetric as equality of Lean structures. Different view-coordinate
types can carry exactly the same distinctions.

A lattice or poset of information should not distinguish such coordinate
choices.

## Decision

Define observer equivalence as mutual refinement and form the setoid quotient
Observer.Class R. Order classes by information inclusion:

    [O₁] ≤ [O₂] iff O₂ refines O₁.

The quotient order is a partial order. The binary product class is the join,
and the greatest common-coarsening class is the meet (under the existing
nonempty representation-code hypothesis).

## Rationale

- The quotient identifies observers with equivalent information but
  different view-coordinate encodings.
- The quotient order is antisymmetric by construction.
- Product and common-coarsening universal properties descend to classes.
- The class order is independent of a task; task sufficiency can then be
  studied as a property over the information poset.

## Consequences

- The order is over observers of one fixed representation.
- Binary joins and meets exist for every pair when the representation code
  type is nonempty.
- Resource costs, implementation complexity, authentication, and
  heterogeneous representations are not encoded in this poset.
- The current module proves the universal properties but does not yet
  install a Lattice instance with quotient-level sup and inf operations.

## Revisit when

Indexed meets, empty representation-code types, heterogeneous observer
families, or resource-labelled information orders are formalized.
