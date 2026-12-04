# 0018 — Non-autonomous affine observability

## Decision

Specialize the generic time-varying future-observer kernel to affine source
dynamics and linear, time-indexed observers. The canonical development is
\`VLMath.Core.TimeVaryingAffineObserver\`.

## Definitions

At time \(t\), source evolution is \(S_t(x)=A_tx+b_t\), and the next observer
frame is \(\tau(t)\). The scheduled state trajectory is
\(x_{n+1}=S_{t_n}(x_n)\), \(t_{n+1}=\tau(t_n)\).

The n-step affine trajectory is decomposed as

\[
x_n=L_{t,n}x+d_{t,n},
\quad
L_{t,n+1}=L_{\tau(t),n}\circ A_t,
\quad
d_{t,n+1}=L_{\tau(t),n}(b_t)+d_{\tau(t),n}.
\]

The finite-future rows and their span are

\[
r_{t,n,i}=H_{\tau^n(t),i}\circ L_{t,n},\qquad
W_t^+=\operatorname{span}\{r_{t,n,i}\}.
\]

The observer-native code is \(C_t=(W_t^+)^*\), with projection
\(p_t(x)(w)=w(x)\). Restricted dual pullback induces
\(P_t^*:C_t\to C_{\tau(t)}\), and the affine bias induces
\(\beta_t(w)=w(b_t)\). The required compatibility law is

\[
p_{\tau(t)}(S_t(x))=P_t^*(p_t(x))+\beta_t.
\]

## Guarantees sought

- The source trajectory decomposes into its scheduled linear part and
  accumulated bias.
- The finite-future observation kernel is exactly the annihilator of
  \(W_t^+\).
- Pullback by \(A_t\) sends \(W_{\tau(t)}^+\) into \(W_t^+\).
- The induced affine feature-code transition commutes with source execution.
- Each future output factors through the current feature code plus its
  accumulated affine offset.
- Finite-dimensional source spaces induce finite-dimensional feature codes.

## Scope

The source carrier, scalar field, and observer index type are fixed. Dynamics
are deterministic and total. No theorem here authenticates empirical source
identity, hardware behavior, sensor calibration, or the semantics of a
concrete runtime.

## Validation

Do not characterize the module as kernel-verified until the exact branch head
passes the pinned Lean 4.36.0 / Mathlib 4.36.0 workflow.
