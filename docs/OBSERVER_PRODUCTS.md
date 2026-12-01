# Joint observer products

**Status:** Formalized in Lean; the pinned Lean CI build is the verification gate.

## 1. Why combine observers?

A source may be accessible through several partial viewpoints. One observer
may retain one coordinate and erase another; a second observer may retain a
different coordinate. Neither view alone need be sufficient for a task, even
when their combination is.

The product observer records both views:

```text
x -> (observe₁(x), observe₂(x))
```

The product is not a new source representation. It is a common refinement of
two observers over the same representation.

## 2. Formal construction

`Observer.product O₁ O₂` has view type `O₁.View × O₂.View` and observes a
representation code by applying both observation maps.

The two projection maps establish:

- `Observer.productRefinesFirst O₁ O₂`;
- `Observer.productRefinesSecond O₁ O₂`.

Thus every distinction retained by either component is retained by the
product.

## 3. Universal property

The central construction is
`Observer.Product.combineRefinements`. Given an observer `Fine` that
refines both `O₁` and `O₂`, the combined map pairs its two factor maps:

```text
fineView -> (mapTo₁(fineView), mapTo₂(fineView))
```

Two theorems characterize the universal property:

- `Observer.Product.exists_factorization`: a common refinement of both
  components induces a refinement to their product.
- `Observer.Product.factorization_unique`: the factor map is unique once
  its first and second projections are fixed.

This is the categorical shape of a product in the preorder/category of
observers over a fixed representation, with the arrows oriented from finer
viewpoints to coarser ones.

## 4. Joint information and task sufficiency

`Observer.Product.joint_indistinguishable_implies_both` proves that equal
joint views imply equal views for each component. Consequently, the product
cannot merge states that either component had already separated.

The finite Boolean-pair example goes further. One observer sees only the
first coordinate; another sees only the second. Each individual observer is
unable to predict the complete pair, as shown by a two-state fiber conflict.
The product observer sees both coordinates and predicts the pair exactly.

This is genuine observer synergy: two individually insufficient viewpoints
become jointly sufficient.

## 5. What the construction does not claim

- The product only combines views over the same source representation.
- It does not prove that the component observations are authentic or
  temporally synchronized.
- It does not imply that the product is cheaper or operationally safer.
- It does not establish that an arbitrary family of observers can be
  combined without compatibility constraints.
- It does not model noisy, probabilistic, or partial sensor failures.

For runtime systems, finite observer-refinement certificates can provide
replayable evidence that a captured joint signature projects to each retained
component signature. The mathematical construction itself remains universal
for the declared maps.

## 6. Next questions

1. Extend binary products to finite families and indexed observer products.
2. Characterize when a product observer is minimal among common refinements.
3. Introduce observer coproducts or common coarsenings and study the resulting
   lattice/order structure.
4. Connect product-view sufficiency to costed sensor selection and
   source-authenticated synchronization.
