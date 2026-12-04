# 0016: Nested affine observer row spaces refine feature codes

## Decision

Model an affine observer representation using a chosen pullback-stable
subspace (W\) of source covectors, with feature code (\operatorname{Hom}(W,K)\).
For an inclusion (W_1\leq W_2), define the canonical restriction map on
feature codes by the dual of the subspace inclusion.

## Invariants

For every source state (x), restriction commutes with source projection:

[
\rho_{2\to1}(P_{W_2}(x))=P_{W_1}(x).
]

Therefore equality in the larger feature code implies equality in the
smaller code. The larger retained row space is at least as discriminating.

When both row spaces are stable under source covector pullbacks, restriction
also commutes with the induced linear action and with the complete affine
transition, including its bias term.

## Rationale

Coordinate transport in the preceding decision handles two bases of one
fixed row space. This decision handles inclusion between genuinely different
row spaces. Together they distinguish two cases:

1. **Chart migration:** an invertible equivalence between bases of the same
   observer space.
2. **Information refinement/coarsening:** a generally non-invertible
   restriction between nested observer spaces.

A restriction must not be described as an isomorphism unless a separate
theorem establishes that no information was lost.

## Consequences

Runtime or compiler migrations that change the retained observer space have
an explicit direction and a testable commuting law. Incomparable spaces
remain outside this result and require a common refinement or another
equivalence construction.
