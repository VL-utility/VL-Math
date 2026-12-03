# 0014 — Exact kernel transport as quotient-level structural continuity

## Decision

Define structural continuity of a time-varying representation family relative
to a source transition by exact transport of the induced indistinguishability
kernel:

\[
x\sim_t y
\quad\Longleftrightarrow\quad
T_t(x)\sim_{\mathrm{next}(t)}T_t(y).
\]

The condition is the conjunction of kernel preservation (required for
well-defined quotient execution) and kernel reflection (required for
injectivity of the induced quotient transition).

## Motivation

The preceding time-varying dynamics result guarantees a quotient map, but a
map may collapse distinct information classes. The project also has
FutureObserver, which finds the greatest transition-stable subrelation of a
present kernel by incorporating all future observations. A complementary
question is whether a chosen moving representation preserves exactly its
distinctions from one time to the next.

This distinction matters when changing observer coordinates or migrating
between runtime representations: a migration can be well-defined but lossy.

## Consequences

- Exact kernel transport is necessary and sufficient for the quotient map to
  be well-defined and injective.
- If the source transition is surjective, the quotient map is bijective and
  defines an equivalence between the two information quotients.
- The moving-frame Boolean-pair example satisfies exact kernel transport.
- The stationary-frame example fails preservation and therefore cannot
  induce a quotient transition for the coordinate swap.
- Future completion and exact kernel transport remain distinct operations.

## Alternatives considered

1. Call any quotient-compatible transition structurally continuous. Rejected:
   this hides the distinction between a valid but lossy map and an
   information-preserving quotient equivalence.
2. Require equality of representation code types or raw encodings. Rejected:
   this is stronger than needed and depends on arbitrary code choices.
3. Compare the induced kernels along the source transition. Chosen:
   it is invariant under re-encoding and exactly captures quotient
   distinctions.

## Verification status

The Lean statements and worked examples are proof attempts until the pinned
Lean 4.36.0 / Mathlib 4.36.0 CI build passes. Do not treat them as verified
before that check.
