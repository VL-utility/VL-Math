# The observer information lattice

**Status:** Formalized in Lean; the pinned Lean CI build is the verification gate.

## 1. From a preorder to a partial order

For a fixed representation, observers form a refinement preorder:
- reflexivity comes from the identity view map;
- transitivity comes from composing factor maps.

Different observer structures may encode exactly the same information.
One observer may use a Boolean view while another uses a different
coordinate representation. Equality of Lean structures is too strong to
express that sameness.

Define observer equivalence by mutual refinement. The quotient
Observer.Class R identifies all observers that can factor through each
other, regardless of their view-coordinate types.

## 2. The information order

The class order is oriented so that more informative observers are larger:

    [O₁] ≤ [O₂]  iff  O₂ refines O₁.

This relation is well-defined under replacement by equivalent
representatives. The quotient is a partial order:

- reflexivity follows from identity refinements;
- transitivity follows from refinement composition;
- antisymmetry follows because comparisons in both directions are exactly
  observer equivalence, which is the quotient relation.

The Lean module VLMath.Core.ObserverQuotient defines the setoid, quotient,
class order, and PartialOrder instance.

## 3. Products are joins

Observer.Class.product_is_join proves that the product class is the least
upper bound of its two input classes.

It is an upper bound because the product projects to either input. It is the
least upper bound because any common refinement has a unique paired factor
map into the product.

This lifts the observer product universal property from concrete observer
structures to coordinate-independent information classes.

## 4. Common coarsenings are meets

Under the existing Nonempty R.Code hypothesis,
Observer.Class.commonCoarsening_is_meet proves that the common-coarsening
class is the greatest lower bound.

The quotient by the generated union of observer kernels is below both input
classes. Any other common coarsening factors through it, so it is the
greatest lower bound in the information order.

Together, binary products and common coarsenings give binary joins and meets
on observer-equivalence classes for every fixed representation with
nonempty code type.

The module installs Mathlib `SemilatticeSup`, `SemilatticeInf`, and
`Lattice` instances on `Observer.Class R` when `R.Code` is nonempty.
The quotient-level supremum is constructed by lifting the product observer
to equivalence classes; the infimum similarly lifts the common-coarsening
observer. Ordinary `⊔` and `⊓` notation exposes these operations, while
the Boolean examples exercise the standard `sup_le` and `le_inf` laws.

## 5. What is and is not claimed

- The quotient removes dependence on arbitrary view-coordinate encodings.
- The order compares information content, not implementation cost.
- The meet construction still requires a nonempty code type because the
  current refinement arrow is total over declared, including unreachable,
  observer views.
- This does not yet define a complete lattice for arbitrary infinite
  families, a topology on observer classes, or resource-constrained
  refinement costs.
- The equivalence and order are relative to one fixed representation.
  Heterogeneous representations require explicit cross-representation maps.

## 6. Next frontier

1. Extend the meet construction to indexed observer families.
2. Determine whether the information lattice is distributive and characterize
   the observer conditions under which distributivity holds.
3. Add resource/cost labels to refinement arrows and study Pareto frontiers
   in the information lattice.
