# Time-varying affine observability

**Status:** Lean formalization under CI validation on the
\`research/non-autonomous-affine-observability\` branch. The theorem contracts
below describe the intended module \`VLMath.Core.TimeVaryingAffineObserver\`;
they should be treated as verified only after the exact branch head passes the
pinned Lean 4.36.0 / Mathlib 4.36.0 build.

## 1. Source and observer evolution

Let \(X\) be a vector space over a field \(K\), \(T\) a time type, and
\(\tau:T\to T\) the frame schedule. At each time \(t\), the affine source step
is

\[
S_t(x)=A_t x+b_t
\]

with \(A_t:X\to X\) linear and \(b_t\in X\). The observation family is also
time-dependent: \(H_{t,i}:X\to K\), indexed by \(i\in I\).

For initial time \(t\), define the scheduled trajectory by

\[
t_0=t,\quad x_0=x,\qquad
t_{n+1}=\tau(t_n),\quad x_{n+1}=A_{t_n}x_n+b_{t_n}.
\]

The implementation keeps the source carrier, scalar field, and observer index
type fixed, while allowing both \(A_t,b_t\) and \(H_{t,i}\) to vary with time.

## 2. Affine trajectory decomposition

Define the accumulated linear part \(L_{t,n}:X\to X\) and affine translation
\(d_{t,n}\in X\) by

\[
L_{t,0}=\mathrm{id},\quad d_{t,0}=0,
\]
\[
L_{t,n+1}=L_{\tau(t),n}\circ A_t,\qquad
d_{t,n+1}=L_{\tau(t),n}(b_t)+d_{\tau(t),n}.
\]

Then

\[
x_n=L_{t,n}x+d_{t,n}.
\]

The linear recursion composes in reverse temporal order, as required by
function composition. The translation recursion applies the remaining
future linear dynamics to the current bias before adding the future
accumulated bias.

## 3. Time-indexed future row space

The row corresponding to observer \(i\) at horizon \(n\), pulled back to the
initial source space, is

\[
r_{t,n,i}=H_{\tau^n(t),i}\circ L_{t,n}.
\]

The future-observable row space is

\[
W_t^+=\operatorname{span}_K
\{r_{t,n,i}:n\in\mathbb N,\ i\in I\}
\subseteq X^*.
\]

Affine translations cancel when two trajectories are subtracted. Accordingly,
the intended kernel characterization is

\[
x\sim_t^+y
\quad\Longleftrightarrow\quad
\forall w\in W_t^+,\;w(x-y)=0.
\]

This is the affine-coordinate realization of the evolving future-observer
kernel from [PR #38](https://github.com/VL-utility/VL-Math/pull/38), specialized
to linear observers on a vector space.

## 4. Pullback and quotient dynamics

The current linear map induces the covector pullback

\[
A_t^*:X^*\to X^*,\qquad A_t^*(w)=w\circ A_t.
\]

By horizon shifting,

\[
A_t^*(r_{\tau(t),n,i})=r_{t,n+1,i}.
\]

Thus \(A_t^*(W_{\tau(t)}^+)\subseteq W_t^+\), giving a restricted map

\[
P_t:W_{\tau(t)}^+\to W_t^+.
\]

Set the observer-native feature code to the dual row space

\[
C_t=(W_t^+)^*,\qquad p_t(x)(w)=w(x).
\]

Dualizing \(P_t\) gives the linear part of the quotient transition
\(P_t^*:C_t\to C_{\tau(t)}\). The current affine bias contributes

\[
\beta_t(w)=w(b_t),\qquad w\in W_{\tau(t)}^+.
\]

The intended exact execution law is

\[
p_{\tau(t)}(A_tx+b_t)
=P_t^*(p_t(x))+\beta_t.
\]

This permits the observer-native coordinate spaces at adjacent times to be
different; only the induced transition must commute with source execution.
When \(X\) is finite-dimensional, the generated row space and its dual feature
code are finite-dimensional as well.

## 5. Output reconstruction and information boundary

Every finite-future observer output should factor through the initial feature
code as

\[
H_{\tau^n(t),i}(x_n)
=p_t(x)(r_{t,n,i})
 + H_{\tau^n(t),i}(d_{t,n}).
\]

The second term is a declared affine offset; dropping it would preserve
pairwise indistinguishability but would not reconstruct the observer's actual
output.

This is a theorem about a declared deterministic, total affine transition
system. It does not establish that a concrete sensor, Ground, runtime,
E-CPU instruction stream, or physical substrate has been correctly identified.
Source evidence, identity, authorization, semantic correctness, and empirical
model validation remain separate contracts.

## 6. Ecosystem relations

- **VL-Math PR #38:** supplies the abstract all-finite-future kernel when the
  observer family and source step vary with time.
- **VL-Math PR #32:** supplies the nested affine row-space and feature-code
  restriction mathematics that motivates observer-native coordinates.
- **VL-Math PR #39:** supplies the exact finite-field packet checker for
  stationary affine systems. It is complementary, not a proof of the
  non-autonomous theorem.
- **Virtual-Layer-Dynamics:** may instantiate the framework for a time-varying
  Ground only after its transition contract is made deterministic and total.
- **Structural Vision:** can use the result for changing linearized views or
  observation channels; spatial sheaf gluing and empirical sensor calibration
  are separate problems.
- **E-CPU / R-CPU / Navigable-Compute:** can use the quotient map as an
  execution-facing representation boundary. A concrete adapter must supply
  and validate its own operators, states, and source evidence.
