# 0017 — Future-observer completion for time-varying representation families

## Decision

Extend future-observation completion to a non-autonomous evolution in which
both the source transition and the representation family may vary at each
time step.

For an evolution with next-time map \(\tau\), representation family
\(F_t\), and source transition \(S_t\), define the trajectory
\((t_n,x_n)\) by

\[
t_0=t,\quad x_0=x,\qquad
t_{n+1}=\tau(t_n),\quad x_{n+1}=S_{t_n}(x_n).
\]

The completed kernel is

\[
x\sim_t^+y
\iff
\forall n\in\mathbb N,\forall i\in I,\;
(F_{t_n})_i(x_n)=(F_{t_n})_i(y_n).
\]

The completed family is indexed by \(\mathbb N\times I\).

## Guarantees

- The completed family refines the present observation kernel.
- Its kernel is preserved from time \(t\) to \(\tau(t)\) under \(S_t\).
- The generic time-varying quotient theorem therefore constructs a quotient
  transition between the completed future quotients.
- Every time-indexed relation contained in each present kernel and preserved
  by each scheduled transition is contained in the completed future kernel.
- The construction remains representation-relative: it requires no
  privileged coordinates, metric, or common raw code type across observers.

## Motivation

The stationary future-observer construction and the time-varying
representation-family construction were individually formalized. Runtime,
sensor, and substrate migrations require their combination: observation
frames may rotate or change while the source evolves. Treating the frame as
fixed can reject a valid co-evolution; treating any current observation as
sufficient can admit a quotient that forgets information needed later.

## Scope

The source carrier, action/observer index type, and code universe remain
fixed. Dynamics are deterministic and total. This is a formal statement about
declared transition systems; it does not establish that a concrete VGI,
E-CPU, R-CPU, model runtime, or physical substrate has been correctly
identified.

## Verification status

The Lean proofs must pass the pinned Lean 4.36.0 / Mathlib 4.36.0 CI build on
the exact commit before they are described as kernel-verified.
