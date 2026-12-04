# Affine Observer Coordinate Transport

## Purpose

The affine observer compiler can realize one future-observation quotient in
any chosen finite basis of its future-observable row space. This module
formalizes the migration between two such coordinate realizations.

The implementation is in **VLMath/Core/AffineCoordinateTransport.lean**.

## Coordinate transport

Let \(W^+\) be the common future-observable row space and let \(B,C\) be two
finite bases of \(W^+\). The existing compiler constructs linear equivalences

\[
E_B : \mathrm{FeatureCode}\simeq K^\iota,
\qquad
E_C : \mathrm{FeatureCode}\simeq K^\iota.
\]

The change-of-coordinates isomorphism is

\[
\Phi_{B\to C}=E_C\circ E_B^{-1}.
\]

It is invertible by construction. Its central correctness property is

\[
\Phi_{B\to C}(z_B(x))=z_C(x)
\]

for every source state \(x\). Hence

\[
z_B(x)=z_B(y)
\quad\Longleftrightarrow\quad
z_C(x)=z_C(y).
\]

This states that the two coordinate systems represent the same quotient:
the future-observation distinctions are basis-independent.

## Dynamics commute with migration

For every source action \(a\), the compiler supplies a matrix \(M_a^B\) and
bias vector \(c_a^B\) in basis \(B\), and corresponding \(M_a^C,c_a^C\) in
basis \(C\). The Lean development proves

\[
\Phi_{B\to C}(M_a^B z+c_a^B)
 =
M_a^C\Phi_{B\to C}(z)+c_a^C.
\]

The linear portion is a conjugacy:

\[
\Phi_{B\to C}\circ L_a^B
 =
L_a^C\circ\Phi_{B\to C}.
\]

The bias transforms under the same map. Therefore migration does not require
a special-case update rule for affine offsets.

Original observer decoders are invariant as well:

\\[
D_i^C(\\Phi_{B\\to C}(z))=D_i^B(z).
\\]

This holds for every coordinate vector, not just source-reachable vectors.
It ensures that external observer outputs remain stable across a basis
migration, alongside the internal action law.

The result is stated for all coordinate vectors, not only vectors currently
reachable as encodings of source states. This gives the transport law a
stronger algebraic contract than source-state commutation alone.

## Coherence

The transports compose exactly:

\[
\Phi_{C\to D}\circ\Phi_{B\to C}=\Phi_{B\to D},
\qquad
\Phi_{B\to B}=\mathrm{id},
\qquad
\Phi_{C\to B}=\Phi_{B\to C}^{-1}.
\]

Thus choices of bases form a coherent family of coordinate charts over one
observer-native quotient. A sequence of migrations is independent of
intermediate basis choices.

## Worked finite-system connection

The example uses the two-bit hidden-coordinate-copy affine system already
present in **VLMath/Examples/AffineObserver.lean**. Its present observer reads
only the first source coordinate, while the declared action makes the hidden
second coordinate observable in the future.

The basis-change theorem does not assume a particular canonical basis.
For any two bases of the resulting finite future-row space, it proves that
source pairs remain equal in coordinates exactly when they are future
indistinguishable. It also proves that the induced action matrices commute
with the same transport.

## Significance for runtime migration

A runtime can choose a basis for computational reasons: sparse matrices,
memory alignment, hardware register layout, cache locality, or adapter
compatibility. The formal contract says what a safe basis migration must do:

1. retain the same future-observable row space;
2. use the induced invertible coordinate transport;
3. transform every action matrix and affine offset coherently;
4. preserve the observer decoders through the common feature code.

The current result handles basis changes inside one fixed future-observable
row space. It does not prove an arbitrary change of source substrate, a new
source model, or a lossy truncation preserves semantics. A change in the
underlying row space requires a separate quotient-equivalence or refinement
proof.

## Scope

- The source affine system and future-observable row space are fixed.
- Both coordinate bases have the same finite index type.
- Coordinates are exact over the declared field.
- No numerical approximation or conditioning bound is modeled.
- No concrete hardware migration is claimed.

These results provide the exact algebraic transport layer on which a
quantitative or hardware-specific migration contract can be built.
