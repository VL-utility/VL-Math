# Decision 0008: Task sufficiency is characterized component-wise for indexed observer families

- **Status:** Accepted for deterministic indexed families over a fixed representation
- **Date:** 2026-12-01
- **Scope:** Family-fiber prediction and common-action sufficiency

## Context

The indexed observer product has a universal common-refinement property, but
the relationship between its joint fibers and the family of component
observations should be explicit. Prediction and safe action selection need
not reconstruct the source object; they need only satisfy their respective
task conditions on the joint fibers.

## Decision

Define two source objects as family-equivalent when every observer in the
family assigns them equal views.

For a prediction task, require the target to be constant on every such
family-equivalence class.

For an action task, require each class to admit at least one action valid at
every source object in the class.

The indexed product is exactly adequate for prediction and safe action
selection under these respective conditions.

## Rationale

- It connects the product's dependent-function equality directly to task
  sufficiency.
- It avoids incorrectly requiring one component to be sufficient by itself.
- It preserves task relativity: only target distinctions or action validity
  matter.
- The action condition is global over each family fiber, not merely pairwise
  intersection of action sets; pairwise intersections are insufficient for
  arbitrary families of sets.
- Existing component predictors and safe policies lift through projections.

## Consequences

- The criteria apply to finite and infinite mathematical index types.
- Operational acquisition remains finite and resource-constrained.
- The existence direction for perfect prediction and policy retains the
  underlying classical-choice assumptions of the core theorems.
- This result does not guarantee sensor authenticity, synchronization, or
  computability of a selected predictor/policy.

## Revisit when

Noisy, partial, stochastic, cost-restricted, or asynchronously updated
observer families require stronger semantics than deterministic total views.
