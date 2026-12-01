# Observer-relative action sufficiency

**Status:** Formalized in Lean; the repository CI build is the verification gate.

## 1. From prediction to action

Prediction asks whether the observer can determine a task's correct answer.
Action selection is more general: several actions may be acceptable, and the
right requirement is that the selected action remain valid for every hidden
state compatible with the current observation.

Let q map source states to observed views, and let Valid(x, a) mean that
action a is admissible in source state x. A deterministic policy sees only
q(x). It is safe when:

```text
Valid(x, policy(q(x))) holds for every source state x.
```

## 2. Formal objects

The Lean module `VLMath.Core.Action` defines:

- `ActionTask S`: an action type and a validity relation between source
  objects and actions.
- `Observer.Policy O task`: an action selector over `ObservedView O`.
- `Policy.safeAt`: the selected action is valid at one source object.
- `Observer.hasSafePolicy`: some policy is safe at every source object.
- `Observer.fiberActionSufficient`: every realized observer fiber admits
  at least one action valid for every source object in that fiber.

Policies take the subtype of actually observed views. Unlike a policy on the
entire observer codomain, they require no arbitrary default action for
unreachable observations.

## 3. Main theorem

```lean
Observer.hasSafePolicy_iff_fiber_action_sufficient
```

A globally safe observation-based policy exists if and only if every
non-empty observer fiber has a common valid action:

```text
There exists a policy that is safe in every source state
iff
for every observed view, some action is valid in every source state
producing that view.
```

This is the action-valued counterpart of
`Observer.predicts_iff_fiber_consistent`. Prediction requires one answer to
agree with all hidden states in a fiber. Action selection requires one
admissible action to lie in the intersection of all their valid-action sets.

The constructive shape of the theorem is important:
- A safe policy immediately supplies a common action for each fiber.
- If each fiber has a common action, choose one such action for each realized
  view to construct a policy.

The existence proof uses `Classical.choice`. It establishes an extensional
policy, not a computable arbitration, optimization, or execution algorithm.

## 4. Obstruction witnesses

`Observer.not_hasSafePolicy_of_no_common_action` proves that two
indistinguishable source states are enough to refute a global safe policy
when their valid-action sets have empty intersection.

This is a compact, replayable obstruction: the pair of states, their equal
observations, and the absence of a shared valid action.

## 5. Boolean boundary examples

The examples in `VLMath.Examples.Action` cover three cases.

### Fully distinguishing observer

When the action must equal the hidden Boolean state, the identity observer
can select the matching action and is safe everywhere.

### Indistinguishable states with incompatible actions

The unit observer maps both Boolean states to one view. If the only valid
action in each state is that state itself, no single action is valid in both.
The theorem provides the impossibility result.

### Lossy observer with a shared safe fallback

Not every information loss makes action selection impossible. In a second
task, `false` is a safe fallback in either Boolean state, while the matching
state action is also allowed. The unit observer can choose that shared
fallback without reconstructing the source state.

This illustrates why observer adequacy is task-relative: full state recovery
is stronger than is needed for a particular safe policy.

## 6. Connection to the runtime

The updated The Virtual Layer contains the finite executable check
`vl.perception.check_action_sufficiency`. It groups supplied states by
observation, intersects their valid-action sets, and returns either a
finite policy or a conflicting observation with its states.

The Lean theorem is the universal mathematical contract; the runtime
routine is a finite data-dependent checker. A runtime result is exact for
the supplied finite state list and action sets, not automatically for an
unrepresented or unbounded source space.

The companion factor-map theorem in [docs/REFINEMENT.md](REFINEMENT.md)
proves that a policy safe under an existing observer can be lifted to any
refinement that retains its old observations. The exact runtime search then
looks for a low-cost refinement that resolves the remaining conflicting fibers.

The Virtual Layer's receiver-owned hypervisor and effect ledger remain
separate execution-authority mechanisms. A mathematically safe policy does
not by itself grant permission to perform an external effect.

## 7. What remains open

1. Restricted or computationally bounded policies and constructive action
   synthesis.
2. Cost-sensitive selection among several common actions.
3. Partial, stochastic, or probabilistic validity relations.
4. Multi-observer and changing-observer policies.
5. Refinement loops that use an empty fiber intersection to choose the next
   measurement or basis expansion.
