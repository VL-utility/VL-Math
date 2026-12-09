# Operational Evidence Logic

## Formal object

An evidence value is a pair of Boolean coordinates:

\[
E(p)=(s,r)\in\mathbb{B}\times\mathbb{B}
\]

The coordinates record support for and refutation of a proposition independently. This creates four distinct states: neither, support only, refutation only, and conflict.

The classical embedding is:

\[
\iota(b)=(b,\neg b)
\]

The formalization proves that this embedding commutes with negation, conjunction, and disjunction. It also proves that the explicit legacy projection round-trips on the embedded Boolean fragment. The result is a conservative extension of the Boolean truth operations at the evidence-algebra level. Full machine-execution observational equivalence remains a subsequent theorem.

## Two orderings

The truth-order operations are:

\[
\neg(s,r)=(r,s)
\]

\[
(s_1,r_1)\land(s_2,r_2)
=(s_1\land s_2,r_1\lor r_2)
\]

\[
(s_1,r_1)\lor(s_2,r_2)
=(s_1\lor s_2,r_1\land r_2)
\]

Independent evidence is accumulated by the knowledge join:

\[
(s_1,r_1)\sqcup_k(s_2,r_2)
=(s_1\lor s_2,r_1\lor r_2)
\]

Lean proves that this join is commutative, associative, and idempotent. In particular, merging positive support and refutation produces conflict instead of silently replacing either observation.

## Operational projection

The admission rule is deliberately fail-closed:

| Evidence state | Admission | Legacy Boolean |
|---|---|---:|
| Support only | Allow | true |
| Refutation only | Deny | false |
| Neither | Defer | false |
| Conflict | Defer | false |

Unknown and conflict therefore share a conservative Boolean result without becoming the same internal state.

## Resource invariant

The initial machine-state example contains allocated capacity and total capacity. Its allocator returns a new state only when the requested allocation fits. Lean proves that every successful allocation preserves:

\[
\operatorname{used}(s)\leq\operatorname{capacity}(s)
\]

This is a deliberately small kernel theorem. It does not yet claim to verify a full process scheduler, physical memory manager, or operating-system implementation.

## Verification and next theorem

The file VLMath/Core/OperationalLogic.lean is imported by the VLMath umbrella module. Its examples are in VLMath/Examples/OperationalLogic.lean.

The next formal step is to define a labelled transition system with an invariant and an observer, then prove that the enriched transition semantics agrees with a classical machine on the embedded Boolean fragment. This will make the compatibility theorem about execution rather than only truth operations.
