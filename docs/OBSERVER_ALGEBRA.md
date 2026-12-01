# The algebra of observers

**Status:** Formalized in Lean; the pinned Lean CI build is the verification gate.

## 1. Refinement is an information preorder

A refinement arrow `Fine → Coarse` is a map from fine views to coarse
views that reconstructs the coarse observation. It means the fine observer
retains every distinction visible to the coarse observer.

The module `VLMath.Core.ObserverAlgebra` makes this relation explicit:

- `Observer.Refinement.identity` proves reflexivity.
- `Observer.Refinement.compose` composes factor maps.
- `Observer.Refinement.refines` packages existence of a factor map.
- `Observer.refines_refl` and `Observer.refines_trans` establish a
  preorder over observers of a fixed representation.
- `Observer.equivalent` identifies observers that refine each other.

Observer equivalence is intentionally weaker than equality of Lean structures:
two observers can use different view types or coordinates while carrying the
same distinctions.

## 2. Products are monotone

The product of two observers combines their views. If each component is
refined, then the product of the refined observers refines the product of the
coarse observers.

`Observer.Product.monotone` pairs the two component factor maps. This gives
a compositional law for multi-sensor and multi-model viewpoints.

## 3. Product laws

The product construction satisfies three familiar algebraic laws up to
observer equivalence:

- **Commutativity:** swapping the two view coordinates loses no information.
- **Associativity:** grouping three observers in either order preserves the
  same joint distinctions.
- **Idempotence:** observing the same view twice adds no new distinctions.

These laws are not claims that the product view types are definitionally
equal. They are factor-map equivalences, which is the appropriate notion of
sameness for observers with different coordinate types.

The existing product universal property supplies the complementary result:
the product is the finest common refinement of its two components.

## 4. Why this matters

The observer configurations over one source representation now have a
preorder structure, with binary products acting as joins in the information
ordering (equivalently, meets if the order is written as information loss).

This gives a principled basis for:
- composing partial observers;
- comparing alternative sensor configurations;
- factoring an existing joint observer into component views;
- proving that adding information to a component preserves the joint
  refinement;
- reducing duplicate or reordered sensors without changing task-relevant
  information.

The finite runtime certificates remain the evidence layer for concrete
sensor signatures. These Lean laws concern the declared observation maps,
not sensor authenticity, synchronization, or cost.

## 5. Boundaries

The algebra is currently over observers of one fixed representation. It does
not yet define common coarsenings, heterogeneous representations, stochastic
channels, asynchronous sensor composition, or restricted observer languages.

## 6. Next questions

1. Formalize common coarsenings and determine when observer configurations
   form a lattice rather than only a preorder with binary products.
2. Extend products to finite and indexed observer families.
3. Add costs to refinement arrows and study Pareto-minimal representatives
   of an observer-equivalence class.
4. Connect structural observer products to source-authenticated runtime
   certificates and synchronized multi-model observations.
