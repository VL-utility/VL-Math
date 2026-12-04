# 0015 — Basis-independent affine quotient coordinates

## Decision

Treat every finite basis of a fixed future-observable row space as a
coordinate chart on the same observer-native quotient. Define transport
between two charts by composing the source chart's inverse with the target
chart:

\[
\Phi_{B\to C}=E_C\circ E_B^{-1}.
\]

## Motivation

The affine observer compiler currently proves correctness for any supplied
basis, but coordinate migration between separately compiled systems should
be stated explicitly. Requiring raw coordinate equality would make semantics
depend on an arbitrary basis choice. The common feature code provides the
basis-independent semantic bridge.

## Formal consequences

- Source coordinates transform exactly: \(\Phi_{B\to C}(z_B(x))=z_C(x)\).
- The source-pair equality relation is independent of basis.
- Linear action maps are conjugate under coordinate transport.
- Affine offsets transform under the same map.
- The complete affine transition commutes with migration on all coordinate
  vectors.
- Transports compose, have identity maps, and reverse by inversion.

## Alternatives considered

1. Require identical bases or identical coordinate values. Rejected:
   coordinate values are basis-dependent.
2. Compare only original observer outputs. Rejected as too weak for the
   all-finite-future quotient and induced transition.
3. Transport through the common observer-native feature code. Chosen:
   it is canonical relative to the two supplied basis charts and establishes
   exact quotient preservation.

## Verification status

The Lean definitions and theorem proofs are submitted for the pinned
Lean 4.36.0 / Mathlib 4.36.0 build. They are not verified until that build
passes.
