# Decision 0004: Observer refinement is a factor map and preserves task sufficiency

- **Status:** Accepted for deterministic observer maps over a fixed representation
- **Date:** 2026-12-01
- **Scope:** Refinement, observation-kernel inclusion, prediction lifting, and safe-policy lifting

## Context

The mathematical kernel now characterizes task-relative prediction and safe
action selection. The runtime also has active sensor refinement. A common
contract is needed to state what it means for one observer to carry at least
the information of another, and what properties must survive that change.

## Decision

An observer Fine refines Coarse when a total map from Fine.View to Coarse.View
makes the coarse observation factor through the fine observation.

The relation implies:
- equality of fine views entails equality of coarse views;
- every coarse predictor lifts to a fine predictor;
- every coarse safe policy lifts to a fine safe policy.

The lift is by composition with the induced map over actually observed views.
No source object is leaked into the lifted predictor or policy.

## Rationale

- The definition is independent of a particular task.
- It captures the information order between observers as inclusion of their
  indistinguishability relations.
- It proves monotonicity for both prediction and action sufficiency.
- It provides a formal contract for adding sensors without claiming that
  the new observer is cheaper or more trustworthy.
- The induced map over observed-view subtypes is constructive and needs no
  representative choice.

## Consequences

- Refinement is monotone for unrestricted deterministic predictor and
  policy classes.
- More informative observation may strictly improve task sufficiency.
- Restricted languages, execution budgets, noisy channels, authenticity,
  and receiver authorization are not covered by this theorem.
- Active sensor selection remains a separate finite optimization problem.

## Revisit when

Observer partitions, statistical channels, costed sensor actions, or
resource-restricted policy languages require a richer refinement structure.
