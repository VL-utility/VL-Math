# Decision 0005: Joint viewpoints compose by observer products

- **Status:** Accepted for deterministic observers over a fixed representation
- **Date:** 2026-12-01
- **Scope:** Binary products, common refinements, and task-relevant observer synergy

## Context

A single observer may be insufficient for a task even when multiple partial
observers together retain every required distinction. We need a construction
that combines their views without confusing the product with a richer source
representation.

## Decision

For observers O₁ and O₂ over the same representation, define their product
observer with view O₁.View × O₂.View and observation map
code ↦ (O₁.observe(code), O₂.observe(code)).

The product refines both components by projection. It also has the universal
property that every observer refining both components factors uniquely into
the product through its two component maps.

## Rationale

- The construction preserves each component's distinctions.
- It is independent of a particular prediction or action task.
- It gives a canonical joint-view object for multi-sensor and multi-model
  observation.
- The universal property separates the product construction from arbitrary
  concatenation of unrelated data.
- A finite example exhibits genuine synergy: each coordinate observer fails
  to predict the pair, while their product succeeds.

## Consequences

- Both observers must be defined over the same source representation.
- The product view is strictly at least as informative as each component.
- The construction does not address acquisition cost, authenticity,
  synchronization, or noisy observation semantics.
- Binary products are the foundation for finite and indexed observer
  families.

## Revisit when

Multiple representations, heterogeneous source Grounds, asynchronous
observations, or probabilistic channels require product constructions with
explicit compatibility and synchronization evidence.
