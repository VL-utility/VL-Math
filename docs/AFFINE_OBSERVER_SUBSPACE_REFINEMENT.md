# Affine Observer Subspace Refinement

## Purpose

Basis changes keep a future-observable row space fixed. A more structural
migration changes the retained row space itself. This module formalizes the
case where two retained covector spaces are nested and stable under the
source dynamics.

The implementation is in **VLMath/Core/AffineObserverSubspace.lean**.

## Nested observer spaces

Let (V) be the source state space over (K), and let

[
W_1 \leq W_2 \leq V^*
]

be linear subspaces of source covectors. Their feature-code spaces are

[
C(W)=\operatorname{Hom}_K(W,K).
]

The source-state projection evaluates each retained row:

[
P_W(x)(r)=r(x).
]

The inclusion (W_1\hookrightarrow W_2) induces the dual restriction map

[
\rho_{2\to1}:C(W_2)\to C(W_1),
\qquad
\rho_{2\to1}(f)=f|_{W_1}.
]

The central projection law is

[
\rho_{2\to1}(P_{W_2}(x))=P_{W_1}(x).
]

Consequently,

[
P_{W_2}(x)=P_{W_2}(y)
\;\Longrightarrow\;
P_{W_1}(x)=P_{W_1}(y).
]

Equivalently, the indistinguishability kernel of the richer row space is
contained in the kernel of the smaller one. Adding retained covectors can
refine state distinctions; restricting a row space can only coarsen them.

## Order reversal at the state-equivalence level

For a row space W, the projection kernel consists of state differences
annihilated by every retained covector:

[
\ker(P_W)=\{v\in V\mid \forall r\in W,\ r(v)=0\}.
]

Thus the assignment from row spaces to state-indistinguishability kernels is
order-reversing. If W₁ is contained in W₂, then the annihilator of W₂ is
contained in the annihilator of W₁. In practical terms, retaining more rows
cannot merge a pair of states that the smaller row space already separated;
it may split equivalence classes, but cannot combine them.

The Lean theorem rowCodeProjection_eq_iff states the pointwise form of this
kernel characterization, and rowCodeProjection_eq_of_larger_eq proves the
monotonicity implication.

## Extension versus restriction

The restriction map is not merely defined: it is surjective. Every linear
functional on the smaller row space extends to a linear functional on the
larger row space. This is the algebraic dual-extension property for vector
spaces over a field, obtained by extending a basis of the subspace.

The extension need not be unique. Thus a coarse code always has at least one
richer representative, but the richer representation can contain additional
degrees of freedom invisible after restriction. Those degrees of freedom
are precisely why coarsening can discard information even though every
coarse code is liftable.

The Lean theorem rowCodeRestriction_surjective proves surjectivity, and
exists_rowCode_extension packages it as an explicit existence result. The
proof establishes existence only; it does not choose a canonical extension
algorithm for runtime migration.

## Exact criterion for losslessness

The restriction map is injective if and only if the two row spaces are equal.
Combined with surjectivity, this gives a complete dichotomy:

- If (W_1=W_2), restriction is a linear equivalence: no feature-code
  information is lost.
- If (W_1subsetneq W_2), restriction is surjective but not injective:
  distinct richer codes necessarily collapse to the same coarse code.

This is an exact algebraic criterion, not a dimension heuristic. The theorem
rowCodeRestriction_injective_iff_eq proves it directly from the dual-map
criterion that the dual of a linear map is injective exactly when the
underlying map is surjective.

## Dynamics are compatible with restriction

A row space (W) is **RowPullbackStable** when pulling any retained covector
back through any declared source action leaves it inside (W). For such a
space, the pullback restricts to a linear map

[
A_W^\#:W\to W.
]

Its dual induces the linear transition on feature codes,

[
\widehat A_W=(A_W^\#)^*.
]

The affine offset is evaluation of retained rows at the source bias:

[
c_W(r)=r(b).
]

The induced affine action is

[
\widehat F_W(z)=\widehat A_W(z)+c_W.
]

For nested stable row spaces, Lean proves the complete commutation law

[
\rho_{2\to1}(\widehat F_{W_2}(z))
=
\widehat F_{W_1}(\rho_{2\to1}(z)).
]

This is stronger than a source-state-only result: the law holds for every
feature code in the larger space, including codes not known to be reachable
from a source state. The source projection also intertwines with the induced
affine action for every stable row space.

## Why pullback stability is required

A retained feature code is dynamically closed only when the pullback of each
retained row can still be represented inside the same row space. Without this
closure, applying a source action asks the quotient to evaluate a covector
that is not one of its coordinates. There are then two honest choices:
enlarge the retained row space to its pullback closure, or explicitly model
the missing output as an external observation. The theorem does not silently
project an out-of-space row back into the current code.

## Connection to the least future-observable space

**AffineObserverSystem.futureRowSpace** is already proved to be the least
subspace containing the original observer rows and closed under every
declared action pullback.

Therefore, any larger pullback-stable row space that contains the original
observers contains the canonical future-observable row space. Such a larger
space may retain additional covectors, producing a strictly finer code. The
restriction map projects those codes back to the canonical future-observer
code without changing the outputs represented by the retained rows.

## What this does and does not establish

- It formalizes nested, pullback-stable row spaces and their induced affine
  feature dynamics.
- It proves projection compatibility, kernel monotonicity, and exact
  restriction/dynamics commutation.
- It does not claim that restriction is invertible or information-lossless.
- It does not establish equivalence for incomparable row spaces; those need a
  common refinement or a separate equivalence proof.
- It does not model approximate rows, numerical conditioning, or a concrete
  runtime/hardware migration.

This supplies the formal layer between basis-independent coordinate transport
and genuinely different observer representations.
