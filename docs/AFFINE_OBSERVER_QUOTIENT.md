# Affine future-observer quotients

**Status:** Formalized in \`VLMath.Core.AffineObserver\`; the pinned Lean 4.36.0 / Mathlib 4.36.0 build passed for the complete PR head. The worked GF(2) example is in \`VLMath.Examples.AffineObserver\`.

## 1. Affine source contract

Let \(K\) be a field and \(V\) a \(K\)-vector space. An action alphabet \(A\) indexes declared affine transitions

\[
T_a(x)=L_a(x)+b_a,
\qquad
L_a:V\to_K V\text{ linear},
\quad b_a\in V.
\]

Let \(I\) index linear observers

\[
H_i:V\to_K K.
\]

The action-word convention is left-to-right execution: for \(w=a::u\), the source first applies \(T_a\), then executes \(u\). The construction is conditional on this complete, declared action family. It does not infer any \(L_a\) or \(b_a\) from finite traces.

## 2. The bias-cancellation theorem

For any affine map \(T_a(x)=L_a(x)+b_a\),

\[
T_a(x)-T_a(y)=L_a(x-y).
\]

Translations therefore have no effect on the distinguishing power of a linear observer when two trajectories are compared. By induction over finite action words,

\[
H_i(T_w(x))-H_i(T_w(y))
=
(H_i\circ L_w)(x-y),
\]

where \(L_w\) is the linear part of the corresponding composed affine action.

This is the essential reduction: the *equivalence relation* is determined by the linear pullbacks, even though the quotient *transition* remains affine.

## 3. The future-observable dual subspace

Define the finite-future pullback family

\[
\mathcal R^+
=
\{H_i\circ L_w\mid w\in A^*,\ i\in I\}
\subseteq V^*,
\]

and its linear span

\[
W^+
=
\operatorname{span}_K(\mathcal R^+)
\subseteq V^*.
\]

The module defines \`wordPullback\`, \`futureRowSet\`, and \`futureRowSpace\` with exactly these meanings. It proves:

- Every future-pulled-back observer belongs to \(W^+\).
- \(W^+\) is preserved by the dual pullback of every declared action.
- **Leastness:** every subspace of \(V^*\) that contains the original observers and is closed under every action pullback contains \(W^+\).

This is the basis-independent mathematical specification of the dual Krylov / observable row-space closure used by Navigable-Compute NCR-006 and VL-Buildout's affine observer implementation.

## 4. The observer-native feature code

Rather than choosing a matrix basis immediately, define the feature code intrinsically as the dual space

\[
Q=(W^+)^*=\operatorname{Hom}_K(W^+,K).
\]

The projection is evaluation:

\[
q:V\to Q,
\qquad
q(x)(f)=f(x).
\]

The Lean development defines \`FeatureCode\` and \`project\` this way. It proves

\[
\boxed{
q(x)=q(y)
\iff
\forall w\in A^*,\ \forall i\in I,\ H_i(T_w(x))=H_i(T_w(y)).
}
\]

Consequently, the feature code is exactly the future-observation quotient for the declared affine source and linear observers, not merely a sufficient over-approximation.

For every original observer there is a linear decoder \(d_i:Q\to K\) with

\[
d_i(q(x))=H_i(x).
\]

The module's \`observerDecoder\` and \`observerDecoder_project\` establish this factorization.

## 5. The induced affine action

Let \(P_a:W^+\to W^+\) be the restricted pullback map \(f\mapsto f\circ L_a\). It is well-defined because \(W^+\) is pullback-closed.

Its dual gives the linear part on \(Q=(W^+)^*\):

\[
M_a=P_a^*:Q\to Q.
\]

The bias induces a feature-code translation \(c_a\in Q\):

\[
c_a(f)=f(b_a).
\]

The quotient action is

\[
\overline T_a(z)=M_a(z)+c_a.
\]

The central intertwining theorem is

\[
\boxed{q(T_a(x))=\overline T_a(q(x)).}
\]

This is proved as an equality of linear functionals in the dual feature space. It is not assumed as a supplied matrix identity.

## 6. Finite-dimensional consequence and matrix realization

When \(V\) is finite-dimensional, its dual is finite-dimensional; therefore \(W^+\), as a subspace of \(V^*\), is finite-dimensional, and so is \(Q=(W^+)^*\). The Lean module includes these finite-dimensionality results.

Choose a basis of \(W^+\) and its dual basis for \(Q\). In those coordinates, the intrinsic construction becomes the familiar matrix form. If the chosen row-basis matrix is \(B\), then

\[
z=Bx,
\qquad
BA_a=M_aB,
\qquad
c_a=Bb_a,
\qquad
H=DB.
\]

Here \(M_a\) is the coordinate matrix of the restricted dual pullback, \(c_a\) is the coordinate vector of the bias functional, and \(D\) is the observer decoder. The abstract PR proves the basis-independent theorem first; choosing canonical pivots and emitting packed matrices belongs in a later constructive compiler layer.

## 7. Worked two-bit counterexample

The example uses \(V=\mathbb F_2^2\). The present observer reads only the first coordinate, and the declared linear action copies the hidden second coordinate into the first coordinate (and into the resulting two-coordinate state).

The states \((0,0)\) and \((0,1)\) have the same present observation. After one action their first coordinates differ. The example proves that the present observer merges the pair, while the future-observer feature code separates them. It also checks the induced quotient action and the original observer decoder.

This is a compact witness for why a present-time row space is generally insufficient.

## 8. Connection to the other repositories

- **Navigable-Compute NCR-006:** this formalizes the abstract row-space closure and future-kernel equivalence beneath the binary-affine implementation. NCR-006 adds bitset echelon algorithms, a deterministic basis, induced bit-matrix operators, independent verification, budgets and far-coordinate navigation.
- **VL-Buildout:** \`affine_observable_quotient\` implements the same closure over \(\mathbb F_p\) and constructs explicit basis matrices, quotient actions, bias vectors and observer decoders.
- **VL-Math FutureObserver:** the affine development specializes the general action-labelled future quotient to a vector-space carrier with affine actions and linear observers.
- **VL-I / E-CPU / VLD:** these provide evidence acquisition, admitted source Ground and runtime contracts. None of those evidence layers is implied by the abstract algebraic theorem.

## 9. Scope and next steps

The result is exact for a declared field, vector space, total action family of affine maps and family of linear observers. It does not infer an unknown transition, validate an empirical Ground, establish runtime authorization, or cover nonlinear or nondeterministic source dynamics.

The finite-basis coordinate realization is now formalized in `VLMath.Core.AffineObserverCoordinates`; see [the affine coordinate compiler](AFFINE_COORDINATE_COMPILER.md). It proves the source matrix law, exact observer decoders, and preservation of the full future-equivalence relation for any supplied finite basis.

The remaining constructive steps are:

1. Formalize a finite-field certificate format carrying canonical basis rows, action matrices, offsets, and observer decoders.
2. Add a Lean-side verifier for the same finite equations checked by the independent NCR-006 verifier.
3. Differentially test producer/checker agreement across `\\mathbb F_2` and the VL-Buildout `\\mathbb F_p` implementation.
4. Keep source evidence, authorization, and physical runtime qualification separate from algebraic certificate correctness.
