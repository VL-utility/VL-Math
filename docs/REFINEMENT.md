# Observer refinement and monotonicity

**Status:** Formalized in Lean; the pinned Lean CI build is the verification gate.

## 1. What counts as a refinement?

Fix one source representation. Let qFine and qCoarse be the maps from
source objects to the views produced by two observers.

The fine observer refines the coarse observer when there is a map r from
fine views to coarse views such that:

```text
qCoarse(x) = r(qFine(x)) for every source object x.
```

This is a factorization condition. The coarse view can be reconstructed from
the fine view, so the fine observer cannot have forgotten a distinction that
the coarse observer could see. The map r need not be injective: the fine
observer may carry strictly more information.

The Lean structure is `Observer.Refinement Fine Coarse`, with a view map and
a commuting law on representation codes.

## 2. Kernel inclusion

`Observer.Refinement.coarse_indistinguishable_of_fine` proves:

```text
If two source objects have equal fine views,
then they also have equal coarse views.
```

Equivalently, the fine observer's indistinguishability relation is contained
in the coarse observer's relation. Refinement splits or preserves old fibers;
it never merges two coarse-distinguishable objects.

The induced map on `ObservedView` is constructed by transporting the
source witness carried by the subtype. This step is constructive and uses
no choice principle.

## 3. Monotonicity for prediction and action

The map on observed views lifts an existing coarse predictor to the fine
observer by composition. It likewise lifts a coarse safe policy without
changing the chosen action.

Two theorems follow:

- `Observer.Refinement.predicts_preserved`: if a task is predictable under
  the coarse observer, it remains predictable under the refinement.
- `Observer.Refinement.safePolicy_preserved`: if a safe action policy
  exists under the coarse observer, one exists under the refinement.

These results formalize an important property of active observation:
**additional information cannot destroy an existing solution when the
policy class is unrestricted and the original action semantics stay fixed.**

A finer observer can nevertheless solve tasks the coarser observer cannot.
The Boolean examples establish strict improvement: the identity observer
can predict the hidden Boolean value, while the unit observer cannot.

## 4. Relationship to finite sensor refinement

The Virtual Layer's exact action-observer refinement searches over a finite
catalogue of additional sensors. Each selected sensor contributes another
coordinate to the joint observation signature. Adding coordinates refines
the partition of source states.

The Lean theorem gives the abstract safety guarantee for this operation:
if the new joint observation factors to the old one, any previously safe
policy can be lifted. The runtime then searches for the least-cost refinement
that also removes the remaining conflict fibers.

The theorem does not prove that a chosen sensor is authentic, affordable, or
authorized to read an external source. Those obligations remain in the
source-evidence, resource, and receiver-authority contracts.

## 5. What the theorem does not claim

- A refinement need not be cheaper, faster, or easier to compute.
- The lifting theorem assumes policies may inspect the full refined view;
  architectural restrictions on policy classes can break monotonicity.
- The result does not guarantee that every action-conflict can be resolved
  by the available sensor catalogue.
- Approximate, noisy, probabilistic, or changing observations need richer
  refinement relations.
- This is a theorem about mathematical observation maps, not a claim that
  acquiring more real-world data is always beneficial or safe.

## 6. Next frontier

1. Restrict policies by executable language and resource budget, then
   characterize when refinement still preserves policy implementability.
2. Define observer costs and prove Pareto properties for cost-aware
   refinements.
3. Formalize sensor composition and the lattice/order structure of observer
   partitions over a fixed source Ground.
4. Connect finite conflict-core receipts to independently replayable
   refinement certificates.
