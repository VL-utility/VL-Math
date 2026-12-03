# Representation Families as Observer Families

## Purpose

A representation family and an indexed observer family are two views of the
same construction. A representation component maps source objects into a code
space. An observer maps codes of a common representation into a view space.
By choosing the identity representation on the source, each representation
component becomes an observer without changing its information content.

The formal bridge is implemented in
`VLMath/Core/RepresentationObserverBridge.lean`.

## Construction

For a source structure \(S\), define the identity representation

\[
\operatorname{Id}_S : S \to S,\qquad x\mapsto x.
\]

Given a representation family \(F : I \to \operatorname{Representation}(S)\),
each component induces an observer over \(\operatorname{Id}_S\) whose view
type is that component's code type and whose observation map is exactly the
component encoder.

The existing `Observer.indexedProduct` then forms the joint observer. Its
view is the dependent product

\[
\prod_{i\in I} C_i,
\]

and its observation of \(x\) is exactly the representation-family product
encoding \(F.product.encode(x)\).

This correspondence is proved by
`observerProduct_view_eq_product_encode`.

## Kernel equivalence

The bridge proves

\[
\operatorname{Observer.indistinguishable}(F.observerProduct,x,y)
\iff F.indistinguishable(x,y).
\]

Thus both abstractions induce the same equivalence classes on the source.
The representation-family kernel setoid and the observer-family joint-view
kernel are not merely analogous; they are definitionally aligned through the
identity representation and indexed observer product.

## Reusing task semantics

The observer algebra already characterizes prediction exactly: an observer
can predict a task perfectly if and only if the target is constant on the
observer's fibers.

The bridge reuses that theorem to obtain:

\[
\operatorname{Observer.predicts}(F.observerProduct,T)
\iff
\forall x,y,\;
F.indistinguishable(x,y)\Rightarrow T(x)=T(y).
\]

No parallel predictor construction is needed.

The same reuse applies to action tasks. The joint observer admits a globally
safe policy exactly when every family-kernel class has at least one action
valid for every source state in that class. This distinguishes prediction
(the answer must be constant on a fiber) from action sufficiency (the fiber
must have a nonempty intersection of valid actions).

## The quotient as a sufficient state space

The representation-family quotient identifies precisely those source states
that no family component can distinguish. If a prediction target is constant
on those classes, the existing universal factorization theorem gives a
unique function from the quotient to the answer space.

The bridge exposes this function as `quotientPredictor`, with a correctness
theorem on every representative and a uniqueness theorem. Consequently, the
quotient is a canonical sufficient state space for exactly those prediction
tasks the family can solve.

This is not a claim that every task is predictable. A task that varies inside
one family-kernel class is impossible for any predictor that sees only the
joint family view.

## Example

The Boolean-pair example uses two projections:

- one observer sees only the first coordinate;
- the other sees only the second coordinate.

Neither component alone can recover the full source. Their indexed product
recovers the pair, and the family kernel is exactly ordinary equality. The
first-coordinate prediction task therefore descends uniquely to the
quotient. A corresponding action task, whose valid action is the first
coordinate, has a globally safe policy through the same joint observer.

## Non-claims

The bridge is an abstract theorem about encoders and observer views. It does
not establish that a real collection of GGUF files is complete, that hashes
are collision-free, that tokenizer payloads agree, or that a neural runtime
executes a model correctly. Those are separate operational and empirical
obligations in the E-CPU and llm.asm work.
