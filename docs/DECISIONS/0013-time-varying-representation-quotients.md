# 0013 — Time-varying representation-family quotients

## Decision

Represent a changing observation boundary as a time-indexed family of
representations over a fixed source carrier. Model each source transition as
a map between the quotient induced at the current time and the quotient
induced at the next time.

The descent condition is

\[
x \sim_t y \;\Longrightarrow\;
T_t(x) \sim_{\mathrm{next}(t)} T_t(y).
\]

It is both necessary and sufficient for a quotient transition commuting with
the source quotient constructors. The induced transition is unique.

## Motivation

The existing fixed-family dynamics contract is exact for a stationary
information boundary. Virtual Layer systems also change observation frames
and representational coordinates while their underlying state evolves.
Reusing one fixed quotient would conflate source dynamics with a stationary
observer and could incorrectly reject a coordinated observer-frame change.

## Alternatives considered

1. Keep a single family for all time. This is simpler, but cannot express a
   changing information partition.
2. Treat frame changes as ordinary source transitions. This hides the
   distinction between changing the represented state and changing how it is
   observed.
3. Time-index the family and derive a quotient map at each step. Chosen:
   it preserves the distinction and gives an exact, local descent criterion.

## Consequences

- A transition may change the quotient type from \(S/{\sim_t}\) to
  \(S/{\sim_{\mathrm{next}(t)}}\).
- Each step must preserve indistinguishability across the corresponding
  pair of times.
- A moving-frame example and a stationary-frame counterexample make the
  criterion concrete.
- The current construction fixes the source carrier and uses deterministic,
  total transitions. More general state types and dynamics remain open.

## Verification status

The Lean statements are committed as formal definitions and proof attempts.
They must not be called kernel-verified until the pinned Lean 4.36.0 and
Mathlib 4.36.0 build passes in CI and the resulting changes are reviewed.
