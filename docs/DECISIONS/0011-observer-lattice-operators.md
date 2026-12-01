# Decision 0011: Install quotient-level lattice operations on observer information classes

- **Status:** Accepted for observers over one fixed representation with nonempty code
- **Date:** 2026-12-01
- **Scope:** Join/meet operators and Mathlib lattice interfaces

## Context

The observer quotient is a partial order, and the product and common-coarsening
classes satisfy the binary join and meet universal properties. Requiring
downstream proofs to restate those properties weakens composability.

## Decision

Define the quotient supremum by taking the class of the product observer.
Define the quotient infimum by taking the class of the greatest common
coarsening.

Prove both constructions are independent of representatives:
- product monotonicity gives equivalence of products when corresponding
  components are equivalent;
- the common-coarsening universal property gives equivalence of quotient
  constructions when their inputs are equivalently replaced.

Install a Mathlib `SemilatticeSup` instance without extra assumptions, a
`SemilatticeInf` instance under `Nonempty R.Code`, and a `Lattice`
instance under the same nonempty-code assumption.

## Rationale

- Quotient-level operations make the universal properties available through
  standard order notation and lemmas.
- The operations reuse the already-established product and quotient
  constructions; they add no new semantic assumptions.
- The meet retains the nonempty-code boundary required by the current total
  refinement interface.

## Consequences

- For inhabited representation codes, observer information classes form a
  Mathlib lattice.
- `a ⊔ b` is constructed by lifting the product observer to the quotient.
- `a ⊓ b` is constructed by lifting the greatest common-coarsening observer to the quotient.
- The join remains available when the representation code type is empty.
- This lattice is not yet claimed distributive or complete.

## Revisit when

Indexed meets, heterogeneous representations, or resource-labelled
refinement arrows are formalized.
