# Observer-relative prediction

**Status:** Formalized in Lean; the repository CI build is the verification gate.

## 1. The question

Let a source domain be represented and observed through the composite map

```text
X --encode--> Code --observe--> View
```

A task assigns a correct answer to each source object. The observer sees only
the resulting view. When is it possible for a predictor that receives no
additional source information to answer the task perfectly?

The answer is not that the entire representation must be injective. It is
enough—and necessary—that the *particular target of the task* does not
distinguish objects that the observer cannot distinguish.

## 2. Formal objects

The Lean module `VLMath.Core.Prediction` defines:

- `PredictionTask S`: an answer type and a target function from source objects
  to correct answers.
- `ObservedView O`: the subtype of views actually produced by source objects.
  Predictors are not required to define meaningful answers for impossible or
  never-observed view values.
- `Predictor O task`: a function from an observed view to a task answer.
- `correctAt`: the predictor agrees with the target at a source object.
- `epistemicErrorAt`: this particular predictor returns a different answer.
- `predicts O task`: some predictor is correct at every source object.
- `fiberConsistent O task`: the target is constant on every fiber of the
  observer's source-to-view map.

The source object, the target task, the observer view, and the predictor are
separate parameters. No inference rule is built into the representation.

## 3. Main theorem

```lean
Observer.predicts_iff_fiber_consistent
```

Mathematically, for source objects x and y, observer map q, and task
target f:

```text
A predictor g exists with g(q(x)) = f(x) for every x
iff
q(x) = q(y) implies f(x) = f(y) for every x and y.
```

This is a task-relative sufficiency result. The observer need not distinguish
every pair of source objects. It must distinguish only pairs whose target
answers differ.

### Proof idea

If a perfect predictor exists, equal views are passed to the same predictor
input, so their answers—and therefore their target values—must agree.

Conversely, if the target is constant on every observer fiber, choose one
source representative for each actually observed view and predict that
representative's target. Fiber consistency proves that the choice of
representative cannot change the answer. The Lean existence proof uses
`Classical.choice`; it establishes extensional existence, not an efficient
or computable learning algorithm.

The companion theorem
`Observer.not_predicts_of_fiber_conflict` packages the obstruction: one
pair of equal-view objects with unequal targets proves that no perfect
predictor exists for the current observer and task.

## 4. The failure distinction

The finite Boolean examples in `VLMath.Examples.Prediction` isolate three
different cases.

### A predictor can be wrong when the observer is adequate

The identity representation and identity observer expose the Boolean value.
A correct predictor exists. The deliberately bad predictor that always
returns `false` is nevertheless wrong at `true`.

That is epistemic failure: the available view is sufficient, but this
particular inference rule fails.

### An observer can erase information after a faithful representation

The existing `unitObserver` receives the two distinct Boolean codes but maps
both to one view. No predictor over that view can answer the identity task
perfectly.

That is observer-level representational insufficiency: the representation
retains the distinction, but the observer does not.

### A representation can erase information before observation

The constant Boolean representation maps both source values to the same
`Unit` code. No downstream observer can recover the distinction, and no
predictor can solve the identity task.

That is representation-level insufficiency. A later observer cannot recover
information that the encoding has already discarded.

## 5. What the theorem does not claim

The theorem is exact for the declared deterministic target and equality-based
observer view. It does not establish:

- that the predictor is computable, continuous, measurable, efficient, or
  learnable from finite samples;
- that an observed view is trustworthy or source-authentic;
- that the target itself is correct or complete;
- that the current observer is optimal for every possible task;
- that finite experimental agreement proves an infinite or unbounded claim;
- that stochastic prediction, uncertainty, or calibration have already been
  formalized.

These are distinct research questions. In particular, the existence proof
uses classical representative choice and must not be presented as a runnable
predictor implementation.

## 6. Connection to the runtime research

The updated `VL-utility/The-Virtual-Layer` source contains an executable
`vl.perception.check_fiber_factorization` routine. It checks finite supplied
states and returns either a factored map or a concrete collision witness.
VL-Buildout and Structural Vision also contain Lean developments of
fiber-factorization and action-sufficiency results.

VL-Math now provides the general proof-level criterion in its own canonical
representation/observer vocabulary. The runtime check remains a finite,
data-dependent procedure; it is not substituted for the universal Lean
theorem. The two artifacts cover complementary layers of the same contract.

## 7. Relationship to action sufficiency

Prediction is target-valued; action selection is validity-valued. The
companion theorem in [docs/ACTIONS.md](ACTIONS.md) replaces equality of target
answers with nonempty intersections of valid-action sets on observer fibers.
An observer can fail to predict a hidden state while still selecting a shared
safe action for every state in that fiber.

## 8. Relationship to observer refinement

A finer observer retains every old distinction when the coarse view factors
through the fine view. The Lean results in [docs/REFINEMENT.md](REFINEMENT.md)
show that any existing perfect predictor lifts to the finer observer. This
separates a safe information increase from the separate questions of sensor
cost, authenticity, and policy implementability.

## 9. Next questions

1. Replace unrestricted predictors with explicitly restricted languages or
   evaluators and characterize effective factorization.
2. Generalize equality of views to observer-specific equivalence relations and
   prove composition laws for observer refinement.
3. Explore restricted predictor classes and effective factorization.
4. Study multiple partial observers jointly, including when their combined
   views recover task-relevant distinctions absent from each observer alone.
5. Connect counterexample-guided observer refinement to constructive basis
   expansion, while keeping proof witnesses separate from learned heuristics.
