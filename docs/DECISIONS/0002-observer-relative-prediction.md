# Decision 0002: Prediction adequacy is task-relative to observer fibers

- **Status:** Accepted for the first prediction-theory layer
- **Date:** 2026-12-01
- **Scope:** Prediction tasks, predictors, and observer-relative adequacy

## Context

The initial kernel distinguishes a source carrier, an encoding, and an
observer map. A prediction task adds a target function on source objects.
We need a precise criterion that separates a bad predictor from a view that
does not contain enough information to support any perfect predictor.

A tempting but unnecessarily strong requirement would be to demand that the
entire source-to-view map be injective. Many tasks do not need every source
distinction: two objects may be observationally indistinguishable yet still
have the same correct task answer.

## Decision

Define adequacy relative to a task. A predictor reads only an
`ObservedView`, the subtype of views actually produced by source objects.
The observer is adequate for a task exactly when at least one predictor
factors the task target through this observed-view map.

The criterion is:

```text
A perfect predictor exists
iff
the task target is constant on every observer fiber.
```

A single pair of source objects with equal views and different target answers
is a sufficient obstruction witness.

## Rationale

- It is weaker than global injectivity and therefore task-sensitive.
- It composes the existing representation and observer maps without
  collapsing their separate information-loss boundaries.
- Restricting predictors to actually observed views avoids requiring a
  default answer for unreachable elements of the observer codomain.
- It separates a particular predictor's epistemic error from the impossibility
  of solving a task with the current observer.
- It aligns with the fiber-factorization theorem family already developed in
  VL-Buildout and the executable finite check in The Virtual Layer.

## Consequences

- The first existence theorem uses classical choice to select one source
  representative per observed view. It is an extensional existence result,
  not a computability or learning theorem.
- The theorem depends on the declared equality notion for observer views and
  task answers.
- A task can be predictable under a lossy observer if the target is constant
  on its fibers.
- A single target conflict within a fiber proves that no perfect predictor
  exists under the current observer/task pair.

## Rejected alternatives

### Require a faithful representation for every task

This is stronger than necessary. It would reject observers that discard
irrelevant distinctions even when every requested answer remains determined.

### Define predictors on every element of the view codomain

This introduces an irrelevant totality problem for views that the source can
never produce. The observed-view subtype gives the predictor exactly the
domain relevant to the task.

### Merge prediction into the observer

This would conflate information acquisition with inference and would make it
harder to identify which component caused a failure.

## Revisit when

Restricted predictor languages, stochastic tasks, partial targets, or
action-valued tasks require a richer adequacy relation. Preserve the current
task-relative fiber theorem as the deterministic equality-based foundation.
