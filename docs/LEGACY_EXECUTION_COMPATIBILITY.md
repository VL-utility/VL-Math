# Legacy Execution Compatibility

## Purpose

The evidence algebra already embeds classical Boolean operations. This module
takes the next step: it evaluates a finite instruction language in both
semantics and proves that the richer execution preserves the classical result.

## Expression semantics

The shared syntax contains Boolean literals, negation, conjunction, and
disjunction. The two evaluators differ only in their value domain:

- evalBool evaluates to an ordinary Bool.
- evalEvidence evaluates to a pair of independent support/refutation bits.

Lean proves:

\[
\operatorname{evalEvidence}(e)
=\iota(\operatorname{evalBool}(e))
\]

for every expression e.

## State and program semantics

A Boolean store maps natural-number addresses to Boolean values. An evidence
store maps the same addresses to richer evidence values. liftStore embeds
every classical memory cell using the proven Boolean embedding.

A program is a finite list of (address, expression) writes. Its execution is
the sequential application of those writes.

The key theorem is:

\[
\operatorname{runEvidence}(P,\operatorname{liftStore}(s))
=
\operatorname{liftStore}(\operatorname{runBool}(P,s))
\]

Thus every memory cell after execution has exactly the same classical
projection as the original Boolean machine. The proof is by induction over
the instruction list, using the expression and single-write preservation
lemmas.

## Scope

This proves compatibility for a deliberately small classical instruction
fragment. It is not yet a proof about arbitrary CPU instructions, POSIX system
calls, all of VLD signal opcodes, a Linux guest, or a production kernel.

It does establish the reusable proof pattern:

1. Define one shared instruction syntax.
2. Give the legacy machine and enriched machine separate evaluators.
3. Prove expression-level preservation.
4. Prove each state update commutes with the embedding.
5. Lift the result to finite program execution by induction.

The next formal extension should introduce typed read/write footprints,
branch guards, resource transitions, and explicit external effects. For an
effectful operation, state equivalence alone is not enough: the proof must
also preserve operation authority, state revision, resource constraints,
and the receiver-owned commit contract.

The observer-safe scheduling example supplies the complementary rule for
choosing operations under partial observation. A candidate action is safe
only when it is valid throughout the entire observation fiber.
