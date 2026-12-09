# Observer-Sufficient Scheduling

## The existing theorem

VL-Math already contains an exact criterion for safe action selection using
partial observation:

\[
\text{hasSafePolicy}(O,T)
\iff
\text{fiberActionSufficient}(O,T)
\]

A policy chooses an action using only an observed view. The theorem says that
such a policy can be safe in every underlying state exactly when every
observer fiber has at least one action that is valid in all states in that
fiber.

For an operating system, an observer fiber is the set of machine states that
look identical to the scheduler under its current observation. A candidate
action might be running a process, granting a resource, moving a page, or
issuing a device operation.

## Lean example

The example in
VLMath/Examples/OperationalScheduling.lean defines two possible machine
states and two possible actions. Each state admits only its matching action.

- A coarse observer maps both states to the same view. The valid-action sets
  have no common member, so no policy based on that observer can be safe.
- A refined observer exposes the state distinction. Each observed fiber then
  has a common safe action, and a safe policy exists.

This is a small abstract witness, not a scheduler implementation. It shows
that safety can require better observation before action selection.

## Architectural consequence

A planner must not choose an action merely because it is valid in one
plausible hidden state. The action must be valid throughout the set of states
still compatible with the available observations.

When no common safe action exists, the system has three legitimate options:

1. Obtain another observation or certificate.
2. Refine or change the observer so the states are distinguishable.
3. Defer the operation.

This is where the existing repositories fit together:

- Structural Vision and R-CPU can produce additional observations.
- VGI / VLD maintain signal-valued state and explicit uncertainty.
- VL-Buildout can explore observer refinements and solution spaces.
- Navigable-Compute can propose candidate actions and independently check
  certificates.
- The-Virtual-Layer authority and receiver-owned commit path decide whether an
  admitted action may actually change state.
- VL-K remains a compatibility boundary for ordinary host commands and its
  portable execution model.

A useful scheduler objective is therefore not merely maximizing throughput.
It is to improve the observer enough to expose safe actions, while respecting
the cost of observation and the resource budget of the system. The action
sufficiency theorem supplies the hard safety condition; optimization happens
only among actions that satisfy it.

## Next formal step

Replace the two-state toy world with a resource-aware process state containing
at least ready/running/blocked status, memory demand, resource capacity,
deadline class, and capability constraints. Define the scheduler's observer
as a projection of that state. Then prove:

- chosen actions are valid for every state in the observed fiber;
- resource and process invariants survive each transition;
- compatibility projections preserve the legacy scheduler's observable
  behavior on the classical subspace.
