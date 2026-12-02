# Decision 0012: Indexed Families of Partial Representations

**Status:** Accepted for the current formal core  
**Date:** 2026-12-02

## Context

The repository already formalizes binary and indexed products of observers.
The VL-utility model-set work introduces a related but distinct problem:
source information may be divided across independently indexed files, with
each file carrying only a partial representation of the same underlying
model.

It would be tempting to describe the aggregate as “faithful because all
shards are present.” That statement is too strong without a precise account
of what each component encodes and whether the combined codes distinguish
the source objects.

## Decision

Introduce \`RepresentationFamily\`, an indexed family of representations of
one source structure, and define its product as a dependent function of all
component codes.

The central invariant is joint faithfulness:

\[
\forall x,y,\quad
\left(\forall i,\;F_i(x)=F_i(y)\right)\Rightarrow x=y.
\]

Equivalently, every distinct source pair is distinguished by at least one
component.

## Alternatives considered

### Require every component to be faithful

Rejected. It excludes valid decompositions in which each component discards
different information. The Boolean-pair example demonstrates two individually
lossy projections whose product is faithful.

### Assume complete index coverage implies faithfulness

Rejected. Index coverage proves that all declared coordinates are present,
not that their encodings distinguish the underlying source. Coverage and
faithfulness are separate obligations.

### Model the family as an unindexed list

Deferred. A dependent function indexed by an explicit type gives stable
component identity and avoids making input order part of the mathematical
meaning. Finite shard sets can use \`Fin n\` as the index type.

## Consequences

The formal module proves the exact product/faithfulness equivalence, a
pair-separation characterization, product-code coordinate equality, and a
sufficient theorem for any single faithful component. It also records the
nonempty-index condition needed to derive product faithfulness from
faithfulness of every component.

The E-CPU GGR-001/Q3SG-001 implementations remain separate operational
evidence. Their digests, parser checks, and metadata are not automatically
identified with mathematically injective encodings. In particular, SHA-256
equality must not be treated as an unconditional proof of source-byte
equality.

## Verification gate

The module must build under the pinned Lean 4.36.0 / Mathlib 4.36.0
environment. No project-specific axiom or unfinished proof placeholder is
introduced. CI and kernel-checked compilation are required before this
decision is treated as a verified result.
