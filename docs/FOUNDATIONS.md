# Formal foundations

**Status:** Carrier-level representation/observer results and the first task-relative prediction theorem family are formalized. CI remains the verification gate for each revision.

This note explains the mathematical interpretation of the Lean kernel. The present development separates source structure, representation, observation, and task-relative prediction. It remains a foundation rather than a complete theory of inference or adaptive observers.

## 1. The carrier-level starting point

~~~lean
structure Structure where
  Carrier : Type u
~~~

`VLMath.Structure` is currently a carrier-level domain: a type of objects. It does not yet encode operations, relations, a signature, topology, metric, or any other internal mathematical structure.

This minimal choice gives us a neutral domain on which to study encodings and predicates. It is not intended to replace richer mathematical structures. As the theory develops, structures with operations and relations can be added through explicit signatures or specialized constructions rather than silently assumed here.

## 2. Representation

For a domain `S`, a representation consists of a code type and an encoding function:

~~~lean
structure Representation (S : Structure.{u}) where
  Code : Type v
  encode : S.Carrier → Code
~~~

The encoding is not required to be injective. This is essential: a lossy encoding is not malformed by definition; it is a mathematical object whose limits can be studied.

### Faithfulness

A representation is faithful exactly when its encoding is injective:

~~~lean
def faithful : Prop :=
  Function.Injective R.encode
~~~

Thus, two source objects have the same code only when they are equal.

### Expressibility of a property

A source property is a predicate `P : S.Carrier → Prop`. It is represented when there is a predicate on codes that agrees with it on every encoded object:

~~~lean
def represents (property : S.Carrier → Prop) : Prop :=
  ∃ codeProperty : R.Code → Prop,
    ∀ x, property x ↔ codeProperty (R.encode x)
~~~

### First theorem: faithfulness and unrestricted property expressibility

`faithful_iff_every_property_is_representable` proves:

~~~text
R.encode is injective
    ↔
every predicate on the source carrier
can be represented by a predicate on codes
~~~

The forward direction constructs a code predicate by asking whether a code is the encoding of some source object satisfying the property. Injectivity ensures that a code cannot ambiguously refer to source objects on which the property differs.

For the reverse direction, assume every source predicate is representable. Apply that assumption to the singleton predicate identifying one chosen object. If two objects have the same code, the represented singleton predicate forces them to be equal.

The companion theorem `nonfaithful_iff_not_every_property_is_representable` states that a non-faithful encoding cannot make all source properties representable. It is kept in negated-universal form so this core result does not introduce classical choice merely to extract an existential witness.

**Scope limitation:** predicates here range over all Lean propositions. This is an extensional, set-level expressibility result. It does not establish that a representing predicate is decidable, computable, efficiently evaluable, definable in a restricted language, or constructible from finite data. Those are separate notions of effective expressibility and remain open for later formalization.

## 3. Observer

An observer is defined relative to a representation. It maps codes to values in an observer-specific view type:

~~~lean
structure Observer (R : Representation S) where
  View : Type w
  observe : R.Code → View
~~~

The view of an underlying object is the composition of encoding and observation:

~~~text
S.Carrier --encode--> R.Code --observe--> O.View
~~~

Two source objects are indistinguishable to an observer when their views are equal.

### Second theorem: information cannot reappear after a collapse

`indistinguishable_of_equal_codes` proves that equal representation codes necessarily yield equal observer views. This follows by congruence of equality under the observer map.

The observer cannot reconstruct a distinction that the representation has already erased.

The theorem `same_view_iff_same_code` sharpens this statement: when the observer map is injective, equality of views is equivalent to equality of codes. If the observer map is not injective, the observer may collapse additional distinctions.

This yields two separate information-loss boundaries:

1. the encoding from source objects to representation codes;
2. the observation from codes to observer views.

They must not be conflated.

## 4. Transformations between representations

A `RepresentationTransformation` is a code map between two representations of the same source domain, together with a commuting condition stating that the map respects the source encodings.

The theorem `target_faithful_of_injective_map` establishes a sufficient preservation result: if the source representation is faithful and the code transformation is injective, then the target representation is faithful.

This is intentionally stated as a sufficient condition, not an equivalence. We should not claim necessity without a counterexample analysis and a separate theorem.

## 5. Executable finite examples

`VLMath.Examples.Finite` gives the concepts a concrete model over `Bool`:

- the identity representation is faithful;
- a constant representation maps both Boolean values to the same `Unit` code and is not faithful;
- the predicate “is true” cannot be represented by that constant code;
- an observer can collapse two distinct codes even when the underlying representation is faithful.

These are Lean theorems, not numerical experiments. The module is included by the library root so that the ordinary project build checks the examples alongside the definitions.

## 6. Observer-relative prediction

A prediction task assigns a correct answer to each source object:

~~~lean
structure PredictionTask (S : Structure.{u}) where
  Answer : Type z
  target : S.Carrier → Answer
~~~

For an observer `O`, `ObservedView O` is the subtype of view values actually produced by source objects. This keeps unreachable elements of the observer codomain outside the predictor's input domain.

A predictor maps an observed view to an answer. The predicate `correctAt` states that a particular predictor agrees with the task target at a source object; `epistemicErrorAt` states that its answer differs from the target.

### Third theorem: exact task-relative prediction criterion

`Observer.predicts_iff_fiber_consistent` proves:

~~~text
A perfect predictor exists on observed views
    ↔
the task target is constant on every observer fiber
~~~

Equivalently, for the composite source-to-view map q and task target f:

```text
A predictor g exists with g(q(x)) = f(x) for every x
iff
q(x) = q(y) implies f(x) = f(y) for every x and y.
```

This is weaker than requiring the entire representation to be injective. An observer may discard distinctions that are irrelevant to a particular task and still be perfectly adequate for that task.

The companion theorem `Observer.not_predicts_of_fiber_conflict` turns a collision into an impossibility witness: equal observer views paired with unequal target answers rule out every perfect predictor using that observer.

### Epistemic error versus representational insufficiency

These are now different formal objects:

- **Epistemic error:** a specified predictor returns an answer different from the task target at a source object.
- **Observer-relative insufficiency:** no predictor over the current observed views can solve the task everywhere. By the theorem, this is equivalent to a target conflict inside at least one observer fiber.

The finite Boolean examples establish three boundaries:
1. The identity observer admits a correct predictor, while an intentionally bad predictor still errs at `true`.
2. The existing unit observer collapses two codes even though the underlying identity representation is faithful.
3. The constant representation erases the Boolean distinction before observation, so no downstream predictor can recover it.

The existence proof uses classical choice to select a representative source object from each observed fiber. This proves extensional existence; it does not construct a computable or learnable predictor. Further details are in [docs/PREDICTION.md](PREDICTION.md).

## 7. Observer-relative action sufficiency

An action task assigns a validity relation between source states and actions:

~~~lean
structure ActionTask (S : Structure.{u}) where
  Action : Type z
  valid : S.Carrier → Action → Prop
~~~

A deterministic policy chooses an action from an actually observed view. It is
safe when its selected action is valid at every source state.

### Fourth theorem: safe policies and fiber intersections

`Observer.hasSafePolicy_iff_fiber_action_sufficient` proves:

~~~text
A safe observation-based policy exists
    ↔
every realized observer fiber has a common valid action
~~~

The theorem is the action-valued counterpart of the prediction factorization
criterion. A prediction task has one target answer per source state; an
action task has a set of valid actions. The right condition is therefore
intersection non-emptiness, not equality of target values.

The policy domain is `ObservedView O`, so no default action is required for
unreachable observer values. The existence construction uses classical
choice and does not provide an executable action optimizer.

The companion theorem
`Observer.not_hasSafePolicy_of_no_common_action` packages a two-state
obstruction: equal observer views and disjoint valid-action sets rule out
every globally safe policy.

See [docs/ACTIONS.md](ACTIONS.md) for the mathematical interpretation,
Boolean examples, runtime correspondence, and open questions.

## 8. Observer refinement and monotonicity

An observer `Fine` refines `Coarse` when there is a total map from fine
views to coarse views that reconstructs every coarse observation:

~~~text
Coarse.view(x) = mapView(Fine.view(x))
~~~

This factorization means the fine view retains every distinction available
to the coarse view. The fine observer may carry more information; the map
from fine to coarse need not be injective.

### Fifth theorem: refinement preserves task sufficiency

`Observer.Refinement.coarse_indistinguishable_of_fine` proves that equal
fine views imply equal coarse views. Thus the fine observer's equivalence
classes are contained in the coarse observer's classes.

The induced map over `ObservedView` transports the source witness already
carried by each subtype. This construction is explicit and uses no choice.

Two lifting theorems then follow by composition:

- `Observer.Refinement.predicts_preserved`: every perfect coarse-observer
  predictor lifts to the refined observer.
- `Observer.Refinement.safePolicy_preserved`: every coarse-observer safe
  policy lifts to the refined observer.

These are monotonicity results for unrestricted deterministic predictors and
policies. Additional observations cannot remove an existing mathematical
solution when the task semantics remain fixed. A finer observer may also
be strictly more capable, as the Boolean identity-versus-unit example shows.

See [docs/REFINEMENT.md](REFINEMENT.md) for the factorization condition,
proof sketch, runtime relationship, and limitations.

## 9. Joint observer products

For two observers over the same representation, the product observer has
view type (O_1.View \times O_2.View) and observes a code by applying both
component observation maps.

`Observer.productRefinesFirst` and `Observer.productRefinesSecond` show
that the joint observer refines each component by projection.

### Sixth theorem: the universal property of observer products

Given any observer `Fine` refining both components, pair the two refinement
maps to obtain a map into the product. The Lean development proves:

- `Observer.Product.exists_factorization`: a common refinement factors
  through the product;
- `Observer.Product.factorization_unique`: this factor map is unique once
  both component projections are fixed.

The theorem
`Observer.Product.joint_indistinguishable_implies_both` additionally shows
that equal joint views imply equal views under both component observers.
The product therefore cannot erase a distinction already visible to either
component.

The Boolean-pair example demonstrates joint sufficiency: one observer sees
only the first coordinate, another sees only the second. Neither predicts
the full pair, but their product predicts it exactly. This is observer
synergy, not a change to the underlying source representation.

See [docs/OBSERVER_PRODUCTS.md](OBSERVER_PRODUCTS.md) for the universal
property, examples, assumptions, and open questions.

## 10. The algebra of observers

Refinement arrows compose and have identities. The relation
`Observer.Refinement.refines` is therefore a preorder on observers of one
fixed representation. Observers that refine each other are equivalent up to
a lossless change of view coordinates.

The product construction is monotone: refining either component refines the
joint product. It is also:
- commutative up to observer equivalence;
- associative up to observer equivalence;
- idempotent up to observer equivalence.

The laws use explicit factor maps, not definitional equality of view types.
This is the correct notion of algebraic equivalence for observers with
different coordinate types.

In the information ordering where finer observers carry more distinctions,
the binary product is a join. If the ordering is instead written in terms of
information loss, the interpretation reverses.

See [docs/OBSERVER_ALGEBRA.md](OBSERVER_ALGEBRA.md) for the proof inventory,
interpretation, and remaining lattice questions.

## 11. Indexed observer families

The binary product extends to an arbitrary observer family indexed by a type
I. Its joint view is the dependent function `(i : I) → (O i).View`.

The module `VLMath.Core.ObserverFamily` defines:
- `Observer.indexedProduct`: joint observation of every family member;
- `Observer.IndexedProduct.projection`: projection to one selected member;
- `Observer.IndexedProduct.combineRefinements`: combine one factor map per
  family member into a joint factor map;
- `Observer.IndexedProduct.exists_factorization`: the universal common
  refinement property;
- `Observer.IndexedProduct.factorization_unique`: uniqueness when all
  component projections are fixed;
- `Observer.IndexedProduct.joint_indistinguishable_implies_each`: equality
  of joint views entails equality in every component view.

The construction handles finite sensor families such as `Fin n`, arbitrary
role-indexed families, and infinite mathematical families. Its operational
meaning remains subject to finite acquisition and resource constraints.

### Seventh theorem: family-level task sufficiency

The family product also admits direct task-relative criteria:

- `Observer.IndexedProduct.view_eq_iff_component_views_eq`: two source
  objects have the same joint view exactly when every component view agrees;
- `Observer.IndexedProduct.predicts_iff_fiber_consistent`: a perfect
  family-product predictor exists exactly when the task target agrees on
  every pair of states that all component observers identify;
- `Observer.IndexedProduct.hasSafePolicy_iff_fiber_action_sufficient`: a
  safe policy exists exactly when every joint family fiber has a common
  action valid at all its source states.

A policy or predictor already adequate under one family member can be lifted
to the product by the projection refinements. Conversely, the family-level
criteria identify when the *combination* supplies enough information even
though no individual observer does.

The Boolean-pair example formalizes both sides: component-wise equality
forces equality of the complete pair, and the indexed product supports both
exact prediction and an exact safe action policy. See
[docs/OBSERVER_FAMILIES.md](OBSERVER_FAMILIES.md).

## 12. Greatest common coarsenings

The dual to an observer product is a common coarsening. For two observers
O₁ and O₂ over the same representation, start with the union of their
indistinguishability relations on representation codes and close it under
reflexivity, symmetry, and transitivity.

`Observer.commonCoarsening O₁ O₂` is the quotient observer over this
generated equivalence relation. This is necessary because the union of two
equivalence relations need not itself be transitive.

The development proves:
- `Observer.CommonCoarsening.firstRefines` and `secondRefines`: both
  inputs factor through the quotient;
- `Observer.CommonCoarsening.factorThrough`: any other observer coarser
  than both inputs receives a factor map from the quotient;
- `factorThrough_unique`: the factor map is unique;
- `greatest_common_coarsening`: the complete universal property.

Because `Observer.Refinement` maps total declared view types, including
unreachable values, the representative map uses a default code when an
input view is never observed. The construction therefore carries the
explicit hypothesis `Nonempty R.Code`. The commuting law is exact on all
source-generated observations.

Together with binary products, common coarsenings provide binary meet and
join operations in the observer information order on a fixed representation.
See [docs/OBSERVER_COARSENINGS.md](OBSERVER_COARSENINGS.md).

## 13. The observer information poset

Observer refinement is a preorder on concrete observer structures. Mutual
refinement identifies observers whose view-coordinate types may differ but
whose information content is equivalent.

Observer.Class R is the quotient by this equivalence relation. Its order
is oriented by information:

    [O₁] ≤ [O₂]  iff  O₂ refines O₁

The quotient order is a partial order:
- reflexivity is induced by identity refinement;
- transitivity is induced by composition;
- antisymmetry holds because comparisons in both directions are exactly
  observer equivalence, the quotient relation.

The product universal property descends to observer classes:
Observer.Class.product_is_join proves the product class is the least
upper bound of the component classes.

The common-coarsening property also descends:
Observer.Class.commonCoarsening_is_meet proves the quotient class is
the greatest lower bound, under the existing nonempty-code assumption.

The quotient module installs Mathlib `SemilatticeSup`, `SemilatticeInf`,
and `Lattice` instances for nonempty representation-code types. The operations are exposed through ordinary `⊔` and `⊓` notation:
- the join is constructed by lifting the product observer to the quotient;
- the meet is constructed by lifting the greatest common coarsening to the quotient.

The join is available even when the code type is empty. The meet and full
lattice instance retain the explicit nonempty-code assumption. The lattice
is not yet claimed to be distributive or complete. See
[docs/OBSERVER_QUOTIENT.md](OBSERVER_QUOTIENT.md).

## 14. What this foundation does not yet model

The current core does **not** yet define:

- restricted predictor/policy languages, resource-bounded computation, or
  learnability from finite samples;
- probabilistic prediction, uncertainty, calibration, stochastic validity,
  or partial/ambiguous targets;
- common coarsenings and a complete lattice of observer configurations;
- products across heterogeneous representations or asynchronous observers;
- topological, metric, geometric, probabilistic, or categorical structure;
- a universal reconstruction or adaptive observer-refinement procedure
  for noisy, changing, or resource-constrained observers.

The deterministic task-relative results are foundations, not a complete
account of intelligence, inference, or safety.
## 15. Verification and audit

The project pins Lean 4.36.0 and Mathlib 4.36.0. The dependency manifest records exact revisions. CI runs the Lean project build on pushes and pull requests to `main`.

After a local build, inspect theorem dependencies with commands such as:

~~~lean
#print axioms VLMath.Representation.faithful_iff_every_property_is_representable
#print axioms VLMath.Representation.nonfaithful_iff_not_every_property_is_representable
#print axioms VLMath.Observer.same_view_iff_same_code
#print axioms VLMath.RepresentationTransformation.target_faithful_of_injective_map
~~~

Any later use of project-specific axioms must be isolated, justified, and documented. A theorem's Lean proof and its mathematical interpretation must both be reviewed.

## 16. Next formal questions

1. Introduce a distinction between unrestricted predicates and predicates expressible in a specified language or computable by a specified evaluator.
2. Define observation equivalence and information ordering between observers in a way that composes cleanly.
3. Extend refinement monotonicity to restricted and stochastic policy classes, including resource budgets.
4. Extend meets to indexed observer families and determine when the observer lattice is distributive or complete.
