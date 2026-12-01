# Decision 0003: Action sufficiency is the intersection of valid actions on observer fibers

- **Status:** Accepted for the deterministic action-policy foundation
- **Date:** 2026-12-01
- **Scope:** Observation-based deterministic policies and source-state action validity

## Context

Observer-relative prediction is target-valued: every source state has one
specified answer. Execution and control problems are different. Multiple
actions may be valid in a state, and an observer may be unable to distinguish
states that require different actions.

A policy that reads only the observation can be safe everywhere only if
every set of states collapsed into one observation admits a shared action.

## Decision

Define an `ActionTask` with a source-state/action validity relation. Define
a policy only over actually realized observer views. The observer is
action-sufficient exactly when each realized view fiber has at least one
action valid in every state in that fiber.

The criterion is:

```text
A safe observation-based policy exists
iff
every observer fiber has a nonempty intersection of valid actions.
```

A pair of indistinguishable states with no common valid action is an
impossibility witness.

## Rationale

- It generalizes task-relative prediction from a single correct answer to a
  set-valued admissibility relation.
- It avoids requiring full state reconstruction when a shared safe action
  exists.
- Restricting policies to realized observations avoids an irrelevant default
  action for unreachable view values.
- The obstruction is explicit and can drive measurement refinement.
- It matches the finite action-sufficiency checker in The Virtual Layer and
  the established theorem in VL-Buildout/Structural Vision.

## Consequences

- The existence construction uses classical choice. It is not yet a
  computable or cost-optimal policy synthesis algorithm.
- Safety is relative to the declared validity relation. It does not prove
  external physical safety, authenticity of observations, or authorization
  to perform an action.
- An observer may be globally lossy yet sufficient for a task with a common
  safe fallback action.
- Empty action intersections can guide observer refinement, but choosing the
  best additional measurement remains open.

## Revisit when

Stochastic validity, partial policies, authority-aware action semantics, or
resource-constrained synthesis require richer definitions. Preserve the
current deterministic fiber criterion as the basic theorem.
