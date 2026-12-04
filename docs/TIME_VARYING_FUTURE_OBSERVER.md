# Time-varying future-observer completion

**Status:** Formal specification and Lean proof development in
`VLMath.Core.TimeVaryingFutureObserver`. Kernel verification is determined by
the pinned Lean CI run for the exact branch/commit.

## Why this extension exists

Two existing mathematical constructions solve different problems:

- `RepresentationFamilyEvolution` allows the observation family to change
  with time and characterizes when a source transition descends between the
  current and next information quotients.
- `FutureObserver` adds every finite future observation for a stationary
  family and obtains the greatest transition-stable subrelation of the
  present observation kernel.

A missing bridge is the combination: the state evolves, the observation
boundary evolves, and future observations must be evaluated in the frame that
will actually be active at each future step.

## Definition

Let (X) be a fixed source carrier, let (	au:T\to T) be the next-time
map, let (F_t=(R_{t,i})_{i\in I}) be the representation family at time
(t), and let (S_t:X\to X) be the source transition at that time.

Define (t_0=t), (x_0=x), and recursively

[
t_{n+1}=\tau(t_n),\qquad x_{n+1}=S_{t_n}(x_n).
]

The evolving future kernel is

[
x\sim^{+}_{t}y
\quad\Longleftrightarrow\quad
\forall n\in\mathbb N,\;\forall i\in I,\;
R_{t_n,i}(x_n)=R_{t_n,i}(y_n).
]

Equivalently, the completed representation family at initial time (t) is
indexed by (mathbb N\times I), with coordinate ((n,i)) observing the
(i)-th representation at the (n)-th scheduled time and on the
corresponding (n)-step source state.

## Theorems

The Lean module establishes the following contracts.

1. **Exact characterization.** `futureIndistinguishable_iff` identifies
   equality under the completed family with equality of every component
   observation at every finite future horizon.
2. **No loss of present information.** `future_refines_present` proves
   (\sim^{+}_{t}\subseteq\sim_t).
3. **Time-shift compatibility.** `futureKernelCompatible` proves
   (x\sim^{+}_{t}y\Rightarrow
   S_t(x)\sim^{+}_{\tau(t)}S_t(y)). The proof is the horizon-shift law:
   observations from the next state at horizon (n) are observations from
   the current state at horizon (n+1).
4. **Quotient execution.** `futureEvolution` reuses the generic evolving
   quotient construction. `futureQuotientStep` constructs the unique
   quotient transition
   [
   X/{\sim^{+}_{t}}\longrightarrow X/{\sim^{+}_{\tau(t)}},
   \qquad [x]\longmapsto[S_t(x)].
   ]
   Its representative law is `futureQuotientStep_mk`.
5. **Maximal stable abstraction.** `stable_relation_subrelation_future`
   proves that any time-indexed relation (Q_t) satisfying
   [
   Q_t\subseteq\sim_t,\qquad
   xQ_ty\Rightarrow S_t(x)Q_{\tau(t)}S_t(y)
   ]
   is contained in the evolving future kernel. (Q_t) need not itself be
   an equivalence relation.

Thus the construction is the greatest temporally stable relation contained
in the current observation kernel, generalized to a co-evolving observation
frame. It yields the coarsest dynamically sound quotient retaining all
declared future observations.

## Ecosystem interpretation

- **Virtual-Ground-Interpreter:** each pair ((n,i)) is a structured
  observation context: a declared observer applied after a declared
  history. This is a dynamic slice of the proposed invariant relational
  atlas, not a proof of the universal atlas conjecture.
- **The-Virtual-Layer / Virtual-Layer-Dynamics:** a Ground may change its
  observer coordinates or phase while the represented state advances. The
  theorem separates a valid moving frame from an unsafe stationary frame.
- **E-CPU / VL-I / Navigable-Compute:** instruction, action, and model-state
  observers can be indexed by logical time. A concrete adapter must still
  supply the source carrier, actual transition law, and evidence tying that
  law to execution.
- **Structural-Vision:** multimodal observation families may evolve as
  sensors, views, or attention levels change. This theorem addresses the
  temporal quotient condition, not the spatial sheaf-gluing obstruction.
- **R-CPU:** physical IQ samples and their admission decisions can be exposed
  as time-indexed observations, but the mathematical theorem does not certify
  calibration, source identity, or physical channel behavior.

## Scope and exclusions

The development assumes a fixed source carrier, a deterministic total
transition at every scheduled time, a fixed observer index type, and a
fixed code universe for component representations. It uses finite future
horizons of arbitrary length; it does not assert that the quotient is finite
or computationally cheap.

Partial transitions, nondeterministic transitions, changing source carriers,
probabilistic observation, quantitative metric stability, and external
physical-law identification remain separate obligations. Infinite-horizon
semantic claims are limited to the explicitly defined family of all finite
future observations under the supplied transition schedule.
