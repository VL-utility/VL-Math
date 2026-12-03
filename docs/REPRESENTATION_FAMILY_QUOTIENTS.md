# Representation-Family Kernels and Quotients

## Purpose

An indexed representation family identifies two source objects whenever
every component assigns them the same code. This relation is the exact
information-loss kernel of the joint representation.

The implementation extends
\`VLMath/Core/RepresentationFamily.lean\`; the Boolean-pair example is in
\`VLMath/Examples/RepresentationFamily.lean\`.

## Kernel setoid

For a family \(F : I \to \mathrm{Representation}(S)\), define

\[
x \sim_F y
\quad\Longleftrightarrow\quad
\forall i \in I,\;F_i(x)=F_i(y).
\]

The Lean definition \`F.setoid\` packages this relation as a setoid by proving
reflexivity, symmetry, and transitivity componentwise.

The quotient \(S/{\sim_F}\) identifies exactly those source objects that the
family cannot distinguish. No coarser or finer equivalence is silently
substituted.

## Canonical faithful quotient code

Each component agrees on \(\sim_F\)-equivalent source objects, so the product
encoding descends to a well-defined map

\[
\widehat{E}_F : S/{\sim_F} \to \prod_{i\in I} C_i.
\]

The theorem \`quotientEncode_injective\` proves that this induced map is
injective. The corresponding \`quotientRepresentation\` is therefore a
faithful VLMath representation of the quotient carrier, even when the
original family is not jointly faithful on the unreduced source.

This is the canonical information quotient: the family product loses no
additional distinctions after quotienting by its own kernel.

## Universal factorization

If a map \(g : S \to T\) respects the family kernel,

\[
x \sim_F y \implies g(x)=g(y),
\]

then \`F.factorThrough g\` constructs a map from \(S/{\sim_F}\) to \(T\)
whose composition with the quotient constructor is \(g\).

The theorem \`factorThrough_unique\` establishes uniqueness. Thus every
kernel-respecting observation or computation factors through the quotient,
and all such downstream behavior can be studied on the information actually
retained by the representation family.

## Relationship to shard composition

For a model source \(M\), component \(i\) can encode the model information
assigned to shard \(i\). The family quotient captures precisely which model
distinctions are visible in the aggregate shard representation.

This theorem does not prove that a real shard set is complete. GGUF parser
correctness, manifest-bound source identity, explicit shard-index coverage,
tensor payload inclusion, and architecture constraints remain operational
premises to be established separately (for example by E-CPU GGR-001 and
Q3SG-001).

It also does not turn hashes into injective encodings. A cryptographic digest
is a practical identifier whose collision resistance is an assumption; a
formal model whose source carrier is exact byte strings must not silently
replace those strings with digests and claim unconditional equality.

## Verification status

The quotient definitions and proofs are part of the current Lean research
branch. They are not considered kernel-verified until the pinned Lean 4.36.0 /
Mathlib 4.36.0 build and review succeed.
