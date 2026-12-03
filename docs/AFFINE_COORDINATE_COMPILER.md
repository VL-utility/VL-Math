# Affine coordinate compiler

**Status:** coordinate realization is Lean-formalized in `VLMath.Core.AffineObserverCoordinates`. It compiles a supplied finite basis of the future-observable row space into ordinary matrix/vector data. Canonical finite-field basis extraction and a portable checked certificate are the next implementation layer.

## 1. Input and output

The input is the same declared affine observer system as [the affine quotient](AFFINE_OBSERVER_QUOTIENT.md):

\[
T_a(x)=A_a x+b_a,\qquad H_i:V\to K.
\]

The abstract construction has already determined the least pullback-closed row space

\[
W^+=\operatorname{span}\{H_i\circ A_w \mid i\in I,\ w\in A^*\}.
\]

Choose a finite basis \(B=(\beta_j)_{j\in J}\) of \(W^+\). The compiler emits:

- one source-coordinate vector \(z(x)\in K^J\);
- one square transition matrix \(M_a\in K^{J\times J}\) per action;
- one affine offset \(c_a\in K^J\) per action;
- one decoder row \(D_i\in K^J\) per original observer.

The basis is a proof-carrying input. The Lean definitions do not disguise a noncomputable choice of basis as an executable algorithm. An executable producer can supply the basis and a separate checker can establish that it is the required basis.

## 2. Fixed orientation convention

Coordinates are column vectors and matrices act on the left. For every \(j,k\in J\), define the coefficient \(M_a[j,k]\) by

\[
\beta_j\circ A_a=\sum_{k\in J}M_a[j,k]\,\beta_k.
\]

The source coordinate and affine offset are

\[
z(x)_j=\beta_j(x),\qquad c_a[j]=\beta_j(b_a).
\]

For each original observer, the decoder coefficients are uniquely determined by

\[
H_i=\sum_{j\in J}D_i[j]\,\beta_j.
\]

This orientation matters. The pullback sends a basis row \(\beta_j\) to the linear combination indexed by row \(j\), so the quotient transition reads

\[
z(T_a(x))_j
 =\sum_k M_a[j,k]\,z(x)_k+c_a[j],
\]
hence

\[
\boxed{z(T_a(x))=M_a z(x)+c_a.}
\]

The induced matrix is not assumed to equal the original source matrix; it is the restricted dual pullback expressed in the selected observer basis.

## 3. Correctness contract

The Lean module proves the following properties for every finite basis \(B\) supplied to it.

**Source/quotient commutation**

\[
z(T_a(x))=M_a z(x)+c_a
\]

for every source state and every declared action.

**Observer reconstruction**

\[
H_i(x)=D_i z(x)
\]

for every source state and every original observer.

**Exact future equivalence**

\[
z(x)=z(y)
\iff
\forall w\in A^*,\ \forall i\in I,\ 
H_i(T_w(x))=H_i(T_w(y)).
\]

The third theorem follows from the already-proved exactness of the observer-native feature code and the fact that a basis coordinate map is a linear equivalence. Thus a change from one basis to another changes coordinates, not the represented quotient.

The quotient dimension is \(\dim W^+\), the rank of the generated future-observable dual space. This is minimal among linear feature spaces that preserve every finite-future observer distinction. It does not minimize arbitrary circuit size, memory layout, matrix multiplication cost, or physical execution latency.

## 4. Executable construction algorithm

For a finite-dimensional source with explicit action matrices, the compiler is finite. The construction can be written as a closure algorithm.

1. **Seed.** Insert every present observer row \(H_i\) into a row-space basis.
2. **Saturate.** For each retained row \(\beta_j\) and each action \(a\), compute its dual pullback \(\beta_j A_a\). Insert that row if it is independent of the current span.
3. **Terminate.** Every successful insertion raises rank. Rank is bounded by \(\dim V\), so at most \(\dim V\) independent rows can be inserted. Stop when every basis row's pullback is already in the span. This establishes pullback closure.
4. **Compile actions.** Solve each exact row equation \(\beta_j A_a=\sum_k M_a[j,k]\beta_k\).
5. **Compile offsets.** Evaluate \(c_a[j]=\beta_j(b_a)\).
6. **Compile decoders.** Solve \(H_i=\sum_jD_i[j]\beta_j\).
7. **Emit a certificate.** Include the basis rows, action coefficient matrices, bias vectors, decoders, and enough source-binding data to identify the exact matrices and observers.
8. **Verify independently.** Recompute the seed closure with an independent elimination procedure; check basis independence and equality of spans; check every source-to-quotient row equation, bias coordinate, and observer decoder equation.

The closure work is governed by dual row operations, not by enumeration of the \(K^{\dim V}\) source states or closure of the entire source operation monoid. For finite fields, a canonical pivot order makes the emitted basis deterministic. Other valid bases are permitted; the coordinate package changes by an invertible basis transformation while preserving the same quotient.

## 5. Existing concrete implementation: NCR-006

[Navigable-Compute NCR-006](https://github.com/VL-utility/Navigable-Compute/blob/main/docs/NCR-006.md) already implements this executable algorithm for binary affine systems:

- source rows, matrices, and biases are encoded as exact integer bitsets over \(\mathbb F_2\);
- `symbolic_quotient.py` uses deterministic high-pivot row reduction and dual Krylov closure;
- it constructs the quotient operators, offsets, and observer decoders;
- `symbolic_quotient_verify.py` uses a different low-pivot, frontier-based elimination and independently checks the row-space and transition identities;
- the tests include exhaustive pairwise future-equivalence oracles on small systems, noncommuting actions, constant zero-dimensional quotients, high-rank counterexamples, malformed inputs, and semantic-forgery rejection.

The formal and executable layers therefore have complementary roles:

| Layer | Responsibility |
|---|---|
| `VLMath.Core.AffineObserver` | Proves the abstract least future-observable row-space and exact affine quotient. |
| `VLMath.Core.AffineObserverCoordinates` | Proves the finite-basis coordinate compiler, matrix transition, decoder, and exactness of coordinates. |
| NCR-006 producer | Executes canonical \(\mathbb F_2\) row-space closure and constructs a concrete coordinate package. |
| NCR-006 independent verifier | Replays the proof obligations using an independently structured elimination algorithm. |
| Future Lean certificate checker | Checks the same serialized finite-field certificate inside the formal proof environment. |

The binary producer is already available as a runnable reference, not a hypothetical future algorithm. The remaining gap is to formalize its serialized certificate and make the Lean checker consume the same finite data.

## 6. Generalization and deliberate refusal

The abstract Lean layer works over a field and a finite basis, not only \(\mathbb F_2\). The current executable NCR-006 implementation is specifically binary and bitset-based. The VL-Buildout research implementation also explores \(\mathbb F_p\) row-space construction.

The algorithm must not promise a small quotient merely because the present observer is small. A shift register can expose every source bit after a sufficiently long future action word; then \(\dim W^+=\dim V\). A configured dimension or resource budget should refuse rather than silently truncate the closure.

The method assumes a fully declared total affine action family and linear observers. It does not infer unknown laws, prove a physical process follows those laws, or directly cover nonlinear, time-varying, or nondeterministic transitions. A nonlinear feature lift needs its own closure proof and growth bound.

## 7. First GF(2) certificate checker

The `VLMath.Core.BinaryAffineCertificate` module defines a finite packet over \\(\\mathbb F_2\\). Relative to a supplied source, the packet carries:

- proposed basis rows and a right-inverse matrix witnessing their independence;
- one induced quotient matrix and one affine offset per source action;
- a decoder row for every original observer;
- for each proposed basis row, a finite linear-combination witness built from actual finite-word observer pullbacks.

The Boolean verifier checks the following finite equations:

1. the right-inverse identity;
2. each proposed quotient-matrix row equals the corresponding source-matrix pullback of a basis row;
3. each affine offset equals that basis row evaluated on the source bias;
4. each original observer row is reconstructed by its decoder;
5. each basis row equals its submitted finite-future generation witness.

The module proves **soundness and completeness of the Boolean checker for this exact equation predicate**, and proves that the checked coordinate projection commutes with every source affine transition. The packet is source-relative: a changed transition or observer is checked against the changed source. A digest may be useful for transport integrity, but it is not used as a proof premise.

The key span theorem is now proved: a valid packet's proposed basis spans **exactly** the least dual row space generated by every finite-future observer pullback. Generation witnesses give the inclusion into the true future row space; observer decoders and pullback closure give the reverse inclusion.

The state-level consequence is also proved:

[
z(x)=z(y) iff
\forall w\in A^*,\ \forall i\in I,\quad H_i(T_w(x))=H_i(T_w(y)).
]

A separate adjoint theorem connects dual pullback to execution: pulling an observer row back through a finite word and evaluating it on a source-state difference is exactly the difference of the original observer outputs after executing that word. This makes the certificate's future-indistinguishability predicate identical to ordinary finite-word observer-output equality.

### Regression fixtures

The Lean examples include:

- a one-coordinate identity-source packet that is accepted;
- a packet with a corrupted quotient operator, rejected;
- a packet with a corrupted observer decoder, rejected;
- a two-bit shear whose present observer reads only the first bit, while one action mixes in the hidden second bit. Its exact future quotient has rank two, and its certificate is accepted;
- a theorem that the shear's hidden second bit is exposed by one action even when the present first-coordinate observations agree.

The binary shear is deliberately small: it is a direct witness that a one-bit present observer need not admit a one-bit future-stable quotient.

## 8. NCR-006 producer interoperability

The certificate checker now has a live producer bridge in [Navigable-Compute](https://github.com/VL-utility/Navigable-Compute), merged as [PR #1](https://github.com/VL-utility/Navigable-Compute/pull/1) at `ea1e5253`.

The NCR-006 exporter preserves its canonical high-pivot basis and adds two pieces of proof data that are required by this Lean packet format:

- a right-inverse matrix derived from the identity pivot columns of the reduced basis;
- for each basis row, a finite XOR derivation from actual finite-word observer pullbacks, tracked through the producer's row-reduction operations.

The exporter also carries the quotient matrices, affine offsets and observer decoders produced by NCR-006. An independent producer-side verifier replays the source-bound equations and future-span result before serialization. The canonical wire schema is `vl-math.binary-affine-certificate.v0.1`.

A dedicated cross-repository GitHub workflow checks out the current VL-Math `main`, builds the pinned Lean 4.36.0 / Mathlib kernel, generates Lean source from the actual NCR-006 output, and compiles the generated module. This has passed for the two-bit hidden-coordinate shear. The Python producer tests also exercise a 128-bit source with exact three-dimensional future quotient and a 10,269-byte packet.

This makes the boundary explicit: NCR-006 constructs a candidate quotient and its finite provenance; its independent Python audit checks source and certificate equations; Lean then verifies the same finite packet against the formal checker and supplies the exactness theorems. Source authentication and actual runtime execution remain distinct obligations.

## 9. Runtime boundary



Once the finite-field certificate is fully checked, the same matrix/vector package can be passed to an E-CPU or other runtime adapter. Source identity, authorization, execution, and observed runtime behaviour remain separate obligations from algebraic certificate correctness.
