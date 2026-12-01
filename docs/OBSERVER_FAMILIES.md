# Indexed observer families

**Status:** Formalized in Lean; the pinned Lean CI build is the verification gate.

## 1. From binary products to families

A binary observer product combines two partial views. The same idea extends
to a family indexed by an arbitrary type (I):

```text
x -> (observeᵢ(x))ᵢ∈I
```

The indexed product's view is the dependent function that assigns to each
index the corresponding observer view. This handles:
- finite sensor arrays (for example, (I = Fin(n)));
- role-indexed sensor sets;
- model-indexed observation families;
- infinite mathematical families where the dependent function type is useful.

Every observer in the family must still act on the same source representation.

## 2. Formal construction

`Observer.indexedProduct family` has view type
`(index : Index) → (family index).View`.

The projection refinement
`Observer.IndexedProduct.projection family index` maps a joint view to
its selected component.

The combination operation
`Observer.IndexedProduct.combineRefinements factors` accepts one
refinement map per component and pairs them into a map to the indexed
product.

## 3. Universal property

The module proves:

- `Observer.IndexedProduct.exists_factorization`: any observer refining
  every family member factors into the indexed product;
- `Observer.IndexedProduct.factorization_unique`: the factor map is unique
  when all component projections are fixed;
- `Observer.IndexedProduct.joint_indistinguishable_implies_each`: equal
  joint views imply equal views under every component observer.

This is the indexed form of the binary product's universal common-refinement
property.

## 4. Boolean-pair example

The example indexes two observers by `Bool`: `false` selects the first
coordinate observer and `true` selects the second. The indexed product
contains both observations as a function on the Boolean index.

The indexed predictor reads each coordinate from its corresponding index
and reconstructs the complete pair. This preserves the earlier synergy
result while testing the general family construction.

## 5. Task sufficiency across a family

The indexed product has an exact fiber characterization:

```text
joint_view(x) = joint_view(y)
iff
every family member has equal views of x and y.
```

The module formalizes this as
`Observer.IndexedProduct.view_eq_iff_component_views_eq`.

For prediction, define family fiber consistency as equality of the task target
whenever all component views agree. The theorem
`Observer.IndexedProduct.predicts_iff_fiber_consistent` proves that this is
necessary and sufficient for a perfect predictor over the indexed product.

For action tasks, every joint fiber must have one action valid at all its
members. The theorem
`Observer.IndexedProduct.hasSafePolicy_iff_fiber_action_sufficient` proves
that this family-wide common-action condition is necessary and sufficient
for a globally safe policy.

Both criteria are task-relative. The full source state need not be
reconstructed: the family only needs to preserve task-relevant distinctions
or admit a common valid action over each joint fiber.

Finally, `predicts_of_component` and `hasSafePolicy_of_component` make
monotonicity explicit: adequacy of any one family member is inherited by the
whole product through its projection refinement.

## 6. What remains open

- Products across heterogeneous source representations or Grounds.
- Asynchronous or time-stamped observer families and synchronization laws.
- Partial families, unavailable sensors, and typed refusal semantics.
- Costed selection of an index subset under a resource budget.
- Infinite family construction in computational settings where a total
  dependent function may not be operationally available.

The Lean construction is mathematical and total. Runtime acquisition remains
subject to the finite, costed, authenticated measurement contracts.
