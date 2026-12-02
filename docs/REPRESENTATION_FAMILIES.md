# Indexed Representation Families

## Purpose

\`RepresentationFamily\` formalizes a family of partial representations of one
source structure. It is intended for settings where information is distributed
across components—such as shards, sensor channels, independently produced
records, or heterogeneous encodings—and no single component is assumed to
describe the entire source faithfully.

The implementation is:

- \`VLMath/Core/RepresentationFamily.lean\`
- \`VLMath/Examples/RepresentationFamily.lean\`

## Definition

For a source structure \(S\) and an index type \(I\), a representation family
is a function

\[
F : I \to \mathrm{Representation}(S).
\]

Each \(F_i\) encodes the same source object into its own code type. The product
representation combines all codes into the dependent function

\[
\operatorname{encode}_F(x)(i) = \operatorname{encode}_{F_i}(x).
\]

The product code is therefore a dependent product of component code types.
The index is part of the representation; it is not inferred from filenames or
the order in which components arrive.

## Main theorem: joint faithfulness

The core theorem is

\[
F.\operatorname{product}.\operatorname{faithful}
\iff
F.\operatorname{jointlyFaithful}.
\]

The family is jointly faithful when equality of every component code forces
equality of the source objects. An equivalent pair-separation formulation is:

\[
x \ne y
\implies
\exists i \in I,\quad
\operatorname{encode}_{F_i}(x)
\ne
\operatorname{encode}_{F_i}(y).
\]

Thus the aggregate is faithful exactly when every distinct pair is separated
by at least one component. This is a precise invariant for a distributed
representation: there must be no two distinct sources hidden in the same
joint fiber.

## Consequences

The module also proves:

- product-code equality is equivalent to component-wise code equality;
- a single faithful component is sufficient for product faithfulness;
- every component may be lossy while the product remains faithful;
- if every component is faithful and the index type is nonempty, the product
  is faithful.

The nonempty-index hypothesis in the final statement is real. An empty
dependent product contains no component observations. The main equivalence
still handles the empty case correctly: joint faithfulness then says the
source itself has at most one element.

## Example

The example uses the source \(\mathrm{Bool}\times\mathrm{Bool}\).

- The first component encodes only the first coordinate.
- The second component encodes only the second coordinate.

Neither component is faithful: each loses one bit. Their product is faithful
because the two observations together recover the original pair.

This is the smallest demonstration that “every component is incomplete”
does not imply “the aggregate is incomplete.”

## Applying the invariant to model shards

For a model carrier \(M\), a shard family can be modeled by giving each
component index \(i\) a representation \(F_i : M \to C_i\) of the same
underlying model. The aggregate model-set code is then the indexed product of
all component codes.

The theorem does **not** assert that an arbitrary set of files is complete.
That remains a separate premise established by explicit index coverage,
source binding, tensor-directory checks, and architecture constraints (the
GGR-001/Q3SG-001 obligations in E-CPU).

Nor does it assert that a SHA-256 digest is mathematically injective.
Cryptographic digests are finite identifiers for potentially much larger byte
strings; equality of digests is not an unconditional theorem of byte equality.
A formal refinement from exact source bytes to digest-based identifiers must
state its collision-resistance assumption or retain exact byte identity in the
mathematical source model.

The Lean theorem establishes the abstract composition law. It does not prove
the correctness of GGUF parsing, the authenticity of model files, tokenizer
equivalence, neural execution, or numerical behavior.

## Verified status

The definitions and theorems in the module are Lean declarations included in
the root \`VLMath\` library. Their final verified status is contingent on the
pinned Lean build succeeding in CI and review confirming that the formal
carrier and code types match the intended application.
