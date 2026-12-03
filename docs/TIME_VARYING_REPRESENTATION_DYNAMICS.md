# Time-Varying Representation-Family Dynamics

## Purpose

The fixed-family dynamics module studies a source transition under one
representation-family kernel. This extension allows the representation family
to change with time while the source carrier remains fixed.

The formal development is in
**VLMath/Core/RepresentationFamilyEvolution.lean**, with a finite example in
**VLMath/Examples/RepresentationFamilyEvolution.lean**.

## Mathematical contract

Let \(F_t\) be the representation family at time \(t\), let
\(T_t : S \to S\) be the source transition, and let \(\tau(t)\) be the next
time. Define the time-indexed indistinguishability relation

\[
x \sim_t y
\quad\Longleftrightarrow\quad
\forall i,\; (F_t)_i(x)=(F_t)_i(y).
\]

The induced transition between information quotients exists exactly when

\[
x \sim_t y
\quad\Longrightarrow\quad
T_t(x)\sim_{\tau(t)}T_t(y).
\]

The theorem **transition_descends_iff** proves both directions:

- Necessity: any quotient transition commuting with the source quotient maps
  forces the kernel-compatibility condition.
- Sufficiency: the condition constructs the quotient transition by lifting
  the source step through the quotient constructor.

The induced map is unique (**quotientStep_unique**) and commutes with the
source transition (**quotientStep_mk**).

Unlike an endomorphism of one fixed quotient, this construction maps

\[
S/{\sim_t}\;\longrightarrow\;S/{\sim_{\tau(t)}}.
\]

The quotient type at the next time may therefore represent a different
information partition.

## Time-indexed invariants

A predicate \(P_t : S \to \mathrm{Prop}\) descends at time \(t\) exactly
when it is constant on each \(\sim_t\)-class. The theorem
**predicate_factors_iff_compatible** proves this is necessary and sufficient
for factorization through the quotient. The module defines the descended
predicate and proves that source-level invariance

\[
P_{\tau(t)}(T_t(x)) \Longleftrightarrow P_t(x)
\]

induces invariance across the quotient transition, assuming the predicate is
representable at both times.

## Worked example: a moving coordinate frame

The source state is a pair of Boolean coordinates \((a,b)\). Its transition
swaps the coordinates:

\[
T(a,b)=(b,a).
\]

The observer alternates in lockstep:

- at phase 0, it observes \(a\);
- at phase 1, it observes \(b\).

The kernel at the current phase is therefore carried into the kernel at the
next phase by the source transition. The moving frame is kernel-compatible,
and the quotient transition is well-defined.

The negative control holds the observer fixed at the first coordinate.
Then \((false,false)\) and \((false,true)\) are indistinguishable before the
swap, but their successor states have different first coordinates. No
transition on the fixed observer's quotient can implement this source step.

This example isolates a core distinction: a coordinate frame may need to
co-evolve with the represented dynamics. A fixed observation map can lose
the information needed to predict what becomes visible after a transition.

## Relation to VGI

The Virtual Ground Interpreter explicitly changes observer coordinates
without decoding the semantic value. The moving-frame example captures the
abstract compatibility obligation behind such behavior: source evolution
and observation-frame evolution must jointly preserve the relevant kernel.

This module does **not** yet formalize the VGI 8-PSK phasor algebra, phase
error bounds, robust equality decisions, or the concrete signal-state
machine. Those should be connected through a concrete representation family
and a proved compatibility instance, rather than assumed from this finite
example.

## Scope and limitations

- The source carrier is fixed across time.
- The transition is deterministic and total.
- The index type is fixed, though the component representation at each index
  may change.
- No metric, probability distribution, continuity, or physical semantics is
  assumed.
- The results establish quotient well-definedness, not that a chosen
  representation is adequate for a particular runtime.

Changing the source carrier, partial transitions, nondeterminism, probabilistic
dynamics, and quantitative approximation are separate extensions.
