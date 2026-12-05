import VLMath.Core.TimeVaryingFutureObserver
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Basic.Finite.Prod

universe u v wIndex wTime

namespace VLMath

namespace RepresentationFamilyEvolution

variable {S : Structure.{u}} {Index : Type wIndex} {Time : Type wTime}
variable (E : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)

/-- Advance the observer phase and both source states by one scheduled step. -/
def futurePairStep (state : Time × (S.Carrier × S.Carrier)) : Time × (S.Carrier × S.Carrier) :=
  (E.next state.1,
    (E.step state.1 state.2.1, E.step state.1 state.2.2))

/--
The observer phase and paired source states after a given number of future
steps. This augmented state is the finite-state object used by the lasso
certificate below.
-/
def futurePairStateAt
    (time : Time) (left right : S.Carrier) (horizon : Nat) :
    Time × (S.Carrier × S.Carrier) :=
  (E.futureTime horizon time,
    (E.futureState horizon time left, E.futureState horizon time right))

/--
A phase-indexed observation is packaged with its code type. The outer Sigma
type is fixed, even when the observer's code type changes with the phase.
-/
def phaseObservationCode
    (phase : Time) (index : Index) (source : S.Carrier) :
    Σ Code : Type v, Code :=
  let observer := (E.family phase).component index
  ⟨observer.Code, observer.encode source⟩

/--
A type-carrying observation code packages an observer's code type together
with the value encoded at a future horizon. The package has a phase-independent
outer type, so observations from different phases can be compared without
silently identifying their code types.
-/
def futureObservationCode
    (time : Time) (horizon : Nat) (index : Index)
    (source : S.Carrier) : Σ Code : Type v, Code :=
  E.phaseObservationCode (E.futureTime horizon time) index
    (E.futureState horizon time source)

/--
For a fixed horizon and observer index, equality of type-carrying observation
codes is equivalent to equality of the ordinary component codes.
-/
theorem futureObservationCode_eq_iff
    (time : Time) (horizon : Nat) (index : Index)
    (left right : S.Carrier) :
    E.futureObservationCode time horizon index left =
      E.futureObservationCode time horizon index right ↔
    ((E.family (E.futureTime horizon time)).component index).encode
        (E.futureState horizon time left) =
      ((E.family (E.futureTime horizon time)).component index).encode
        (E.futureState horizon time right) := by
  simp only [futureObservationCode, phaseObservationCode]
  constructor
  · intro h
    exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2
  · intro h
    exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq h⟩

/-- Shifting the initial phase by one step commutes with every finite future horizon. -/
theorem futureTime_next_commutes (horizon : Nat) (time : Time) :
    E.futureTime horizon (E.next time) =
      E.next (E.futureTime horizon time) := by
  induction horizon generalizing time with
  | zero =>
      rfl
  | succ horizon ih =>
      change E.futureTime horizon (E.next (E.next time)) =
        E.next (E.futureTime horizon (E.next time))
      exact ih (E.next time)

/--
Shifting the initial source state by one scheduled transition commutes with
every finite future horizon, after advancing the observer phase accordingly.
-/
theorem futureState_next_commutes
    (horizon : Nat) (time : Time) (source : S.Carrier) :
    E.futureState horizon (E.next time) (E.step time source) =
      E.step (E.futureTime horizon time)
        (E.futureState horizon time source) := by
  induction horizon generalizing time source with
  | zero =>
      rfl
  | succ horizon ih =>
      change
        E.futureState horizon (E.next (E.next time))
          (E.step (E.next time) (E.step time source)) =
        E.step (E.futureTime horizon (E.next time))
          (E.futureState horizon (E.next time) (E.step time source))
      exact ih (E.next time) (E.step time source)

/-- The phase after one additional step is the next phase after the current horizon. -/
theorem futureTime_succ (horizon : Nat) (time : Time) :
    E.futureTime (horizon + 1) time =
      E.next (E.futureTime horizon time) := by
  change E.futureTime horizon (E.next time) =
    E.next (E.futureTime horizon time)
  exact E.futureTime_next_commutes horizon time

/-- The source state after one additional step is the scheduled successor of the current state. -/
theorem futureState_succ
    (horizon : Nat) (time : Time) (source : S.Carrier) :
    E.futureState (horizon + 1) time source =
      E.step (E.futureTime horizon time)
        (E.futureState horizon time source) := by
  change E.futureState horizon (E.next time) (E.step time source) =
    E.step (E.futureTime horizon time)
      (E.futureState horizon time source)
  exact E.futureState_next_commutes horizon time source

/-- The augmented future state follows a deterministic one-step transition. -/
theorem futurePairStateAt_succ
    (time : Time) (left right : S.Carrier) (horizon : Nat) :
    E.futurePairStateAt time left right (horizon + 1) =
      E.futurePairStep (E.futurePairStateAt time left right horizon) := by
  unfold futurePairStateAt futurePairStep
  rw [E.futureTime_succ, E.futureState_succ, E.futureState_succ]

/--
In a finite observer-phase space and finite source-state space, two future
paired states must coincide. This is the pigeonhole foundation of an
eventual-periodicity certificate.
-/
theorem exists_futurePair_repetition
    [Finite Time] [Finite S.Carrier]
    (time : Time) (left right : S.Carrier) :
    ∃ first second, first ≠ second ∧
      E.futurePairStateAt time left right first =
        E.futurePairStateAt time left right second :=
  Finite.exists_ne_map_eq_of_infinite
    (E.futurePairStateAt time left right)

/--
A quantitative pigeonhole certificate: the first repeated pair of future
states occurs among horizons below one more than the augmented state-space
cardinality.  The augmented state contains the observer phase and both source
states, so its cardinality is exactly the product of those three finite
cardinalities.
-/
theorem exists_futurePair_repetition_bounded
    [Finite Time] [Finite S.Carrier]
    (time : Time) (left right : S.Carrier) :
    ∃ first second,
      first < Nat.card (Time × (S.Carrier × S.Carrier)) + 1 ∧
      second < Nat.card (Time × (S.Carrier × S.Carrier)) + 1 ∧
      first ≠ second ∧
      E.futurePairStateAt time left right first =
        E.futurePairStateAt time left right second := by
  classical
  letI : Fintype Time := Fintype.ofFinite Time
  letI : Fintype S.Carrier := Fintype.ofFinite S.Carrier
  let stateCard := Fintype.card (Time × (S.Carrier × S.Carrier))
  let states : Fin (stateCard + 1) →
      Time × (S.Carrier × S.Carrier) :=
    fun horizon => E.futurePairStateAt time left right horizon
  have hCard :
      Fintype.card (Time × (S.Carrier × S.Carrier)) <
        Fintype.card (Fin (stateCard + 1)) := by
    simp [stateCard]
  obtain ⟨first, second, hNe, hSame⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt states hCard
  have hFirst :
      (first : Nat) < Nat.card (Time × (S.Carrier × S.Carrier)) + 1 := by
    simpa [stateCard, Nat.card_eq_fintype_card] using first.isLt
  have hSecond :
      (second : Nat) < Nat.card (Time × (S.Carrier × S.Carrier)) + 1 := by
    simpa [stateCard, Nat.card_eq_fintype_card] using second.isLt
  have hNeNat : (first : Nat) ≠ (second : Nat) := by
    intro h
    exact hNe (Fin.ext h)
  exact ⟨(first : Nat), (second : Nat), hFirst, hSecond, hNeNat, hSame⟩

/-- Closed-form size of the augmented future-pair state space. -/
theorem futurePairStateSpace_card
    [Finite Time] [Finite S.Carrier] :
    Nat.card (Time × (S.Carrier × S.Carrier)) =
      Nat.card Time * (Nat.card S.Carrier) ^ 2 := by
  classical
  letI : Fintype Time := Fintype.ofFinite Time
  letI : Fintype S.Carrier := Fintype.ofFinite S.Carrier
  simp [Nat.card_eq_fintype_card, Fintype.card_prod, pow_two,
    Nat.mul_left_comm, Nat.mul_comm]

/--
Once an augmented future state repeats, determinism forces the entire
remaining paired future trajectory to repeat with the same offset.
-/
theorem futurePairStateAt_shift_of_eq
    (time : Time) (left right : S.Carrier)
    (first second : Nat)
    (sameState :
      E.futurePairStateAt time left right first =
        E.futurePairStateAt time left right second) :
    ∀ offset,
      E.futurePairStateAt time left right (first + offset) =
        E.futurePairStateAt time left right (second + offset) := by
  intro offset
  induction offset with
  | zero =>
      simpa using sameState
  | succ offset ih =>
      rw [Nat.add_succ, E.futurePairStateAt_succ,
        Nat.add_succ, E.futurePairStateAt_succ, ih]

/--
**Finite future-observer lasso theorem.**

When both the observer phase and source carrier are finite, every pair of
source trajectories has an eventually periodic augmented future: there is a
finite preperiod and a later return index such that the paired observer phase
and both source states repeat at every equal offset thereafter.

The cycle length is the positive difference between the two returned
indices. Thus an infinite future comparison can be represented by a finite
preperiod plus a finite cycle certificate.
-/
theorem exists_futurePair_lasso
    [Finite Time] [Finite S.Carrier]
    (time : Time) (left right : S.Carrier) :
    ∃ preperiod cycleStart, preperiod < cycleStart ∧
      ∀ offset,
        E.futurePairStateAt time left right (preperiod + offset) =
          E.futurePairStateAt time left right (cycleStart + offset) := by
  obtain ⟨first, second, hNe, hSame⟩ :=
    E.exists_futurePair_repetition time left right
  rcases lt_or_gt_of_ne hNe with hFirstSecond | hSecondFirst
  · exact ⟨first, second, hFirstSecond,
      E.futurePairStateAt_shift_of_eq time left right first second hSame⟩
  · exact ⟨second, first, hSecondFirst,
      E.futurePairStateAt_shift_of_eq time left right second first hSame.symm⟩



/--
The lasso return index is bounded by the number of augmented paired states.
Thus the lasso has a prefix and cycle entirely contained in the first
`Nat.card (Time × (Source × Source)) + 1` horizons.
-/
theorem exists_futurePair_lasso_bounded
    [Finite Time] [Finite S.Carrier]
    (time : Time) (left right : S.Carrier) :
    ∃ preperiod cycleStart,
      cycleStart ≤ Nat.card (Time × (S.Carrier × S.Carrier)) ∧
      preperiod < cycleStart ∧
      ∀ offset,
        E.futurePairStateAt time left right (preperiod + offset) =
          E.futurePairStateAt time left right (cycleStart + offset) := by
  obtain ⟨first, second, hFirstBound, hSecondBound, hNe, hSame⟩ :=
    E.exists_futurePair_repetition_bounded time left right
  rcases lt_or_gt_of_ne hNe with hFirstSecond | hSecondFirst
  · refine ⟨first, second, ?_, hFirstSecond, ?_⟩
    · omega
    · exact E.futurePairStateAt_shift_of_eq
        time left right first second hSame
  · refine ⟨second, first, ?_, hSecondFirst, ?_⟩
    · omega
    · exact E.futurePairStateAt_shift_of_eq
        time left right second first hSame.symm

/--
Every horizon of a finite paired future has an equivalent representative
strictly before the lasso's return index. This is the finite-prefix reduction:
after the cycle return, move backward by one cycle until the horizon lies
inside the finite prefix.
-/
theorem futurePairStateAt_representative_below
    [Finite Time] [Finite S.Carrier]
    (time : Time) (left right : S.Carrier)
    (preperiod cycleStart : Nat)
    (hCycle : preperiod < cycleStart)
    (hLasso :
      ∀ offset,
        E.futurePairStateAt time left right (preperiod + offset) =
          E.futurePairStateAt time left right (cycleStart + offset))
    (horizon : Nat) :
    ∃ representative, representative < cycleStart ∧
      E.futurePairStateAt time left right horizon =
        E.futurePairStateAt time left right representative := by
  have reduce :
      ∀ n, ∃ representative, representative < cycleStart ∧
        E.futurePairStateAt time left right n =
          E.futurePairStateAt time left right representative := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        by_cases hBefore : n < cycleStart
        · exact ⟨n, hBefore, rfl⟩
        · have hAfter : cycleStart ≤ n := Nat.le_of_not_gt hBefore
          let earlier := preperiod + (n - cycleStart)
          have hEarlierLt : earlier < n := by
            dsimp [earlier]
            calc
              preperiod + (n - cycleStart) <
                  cycleStart + (n - cycleStart) :=
                Nat.add_lt_add_right hCycle _
              _ = n := Nat.add_sub_of_le hAfter
          have hEarlierEq :
              E.futurePairStateAt time left right n =
                E.futurePairStateAt time left right earlier := by
            calc
              E.futurePairStateAt time left right n =
                  E.futurePairStateAt time left right
                    (cycleStart + (n - cycleStart)) := by
                  rw [Nat.add_sub_of_le hAfter]
              _ = E.futurePairStateAt time left right
                    (preperiod + (n - cycleStart)) :=
                  (hLasso (n - cycleStart)).symm
          obtain ⟨representative, hRepresentative, hReduced⟩ :=
            ih earlier hEarlierLt
          exact ⟨representative, hRepresentative,
            hEarlierEq.trans hReduced⟩
  exact reduce horizon

/--
For a finite deterministic observer system, agreement of two source states
at every future horizon is equivalent to agreement over the finite horizon
prefix ending at a lasso return index. The paired lasso carries both source
states and the observer phase, so equality of augmented states transports
every component observation at a horizon to its finite-prefix representative.
-/
theorem futureIndistinguishable_iff_finitePrefix
    [Finite Time] [Finite S.Carrier]
    (time : Time) (left right : S.Carrier)
    (preperiod cycleStart : Nat)
    (hCycle : preperiod < cycleStart)
    (hLasso :
      ∀ offset,
        E.futurePairStateAt time left right (preperiod + offset) =
          E.futurePairStateAt time left right (cycleStart + offset)) :
    (E.futureFamily time).indistinguishable left right ↔
      ∀ horizon, horizon < cycleStart → ∀ index,
        ((E.family (E.futureTime horizon time)).component index).encode
            (E.futureState horizon time left) =
          ((E.family (E.futureTime horizon time)).component index).encode
            (E.futureState horizon time right) := by
  constructor
  · intro h horizon hBound index
    exact (E.futureIndistinguishable_iff time left right).1 h
      horizon index
  · intro h
    apply (E.futureIndistinguishable_iff time left right).2
    intro horizon index
    obtain ⟨representative, hRepresentative, hState⟩ :=
      E.futurePairStateAt_representative_below time left right
        preperiod cycleStart hCycle hLasso horizon
    have hPhase :
        E.futureTime horizon time =
          E.futureTime representative time :=
      congrArg Prod.fst hState
    have hPair :
        (E.futureState horizon time left,
          E.futureState horizon time right) =
        (E.futureState representative time left,
          E.futureState representative time right) :=
      congrArg Prod.snd hState
    have hLeft :
        E.futureState horizon time left =
          E.futureState representative time left :=
      congrArg Prod.fst hPair
    have hRight :
        E.futureState horizon time right =
          E.futureState representative time right :=
      congrArg Prod.snd hPair
    have hLeftObservation :
        E.futureObservationCode time horizon index left =
          E.futureObservationCode time representative index left := by
      calc
        E.futureObservationCode time horizon index left =
            E.phaseObservationCode (E.futureTime horizon time) index
              (E.futureState horizon time left) := rfl
        _ = E.phaseObservationCode (E.futureTime representative time) index
              (E.futureState horizon time left) :=
          congrArg
            (fun phase => E.phaseObservationCode phase index
              (E.futureState horizon time left)) hPhase
        _ = E.phaseObservationCode (E.futureTime representative time) index
              (E.futureState representative time left) :=
          congrArg
            (fun source => E.phaseObservationCode
              (E.futureTime representative time) index source) hLeft
        _ = E.futureObservationCode time representative index left := rfl
    have hRightObservation :
        E.futureObservationCode time horizon index right =
          E.futureObservationCode time representative index right := by
      calc
        E.futureObservationCode time horizon index right =
            E.phaseObservationCode (E.futureTime horizon time) index
              (E.futureState horizon time right) := rfl
        _ = E.phaseObservationCode (E.futureTime representative time) index
              (E.futureState horizon time right) :=
          congrArg
            (fun phase => E.phaseObservationCode phase index
              (E.futureState horizon time right)) hPhase
        _ = E.phaseObservationCode (E.futureTime representative time) index
              (E.futureState representative time right) :=
          congrArg
            (fun source => E.phaseObservationCode
              (E.futureTime representative time) index source) hRight
        _ = E.futureObservationCode time representative index right := rfl
    have hRepresentativeObservation :
        E.futureObservationCode time representative index left =
          E.futureObservationCode time representative index right :=
      (E.futureObservationCode_eq_iff time representative index left right).2
        (h representative hRepresentative index)
    apply (E.futureObservationCode_eq_iff time horizon index left right).1
    exact hLeftObservation.trans
      (hRepresentativeObservation.trans hRightObservation.symm)

/--
**Finite verification theorem for future indistinguishability.**

Under finite observer-phase and source-state assumptions, two states are
future-indistinguishable exactly when there is a lasso certificate and all
component observations agree up to its return index. If the observer index
type is finite as well, this is a finite family of equality checks.
-/
theorem futureIndistinguishable_iff_lasso_and_finitePrefix
    [Finite Time] [Finite S.Carrier]
    (time : Time) (left right : S.Carrier) :
    (E.futureFamily time).indistinguishable left right ↔
      ∃ preperiod cycleStart,
        preperiod < cycleStart ∧
        (∀ offset,
          E.futurePairStateAt time left right (preperiod + offset) =
            E.futurePairStateAt time left right (cycleStart + offset)) ∧
        (∀ horizon, horizon < cycleStart → ∀ index,
          ((E.family (E.futureTime horizon time)).component index).encode
              (E.futureState horizon time left) =
            ((E.family (E.futureTime horizon time)).component index).encode
              (E.futureState horizon time right)) := by
  constructor
  · intro hFuture
    obtain ⟨preperiod, cycleStart, hCycle, hLasso⟩ :=
      E.exists_futurePair_lasso time left right
    refine ⟨preperiod, cycleStart, hCycle, hLasso, ?_⟩
    intro horizon hBound index
    exact (E.futureIndistinguishable_iff time left right).1 hFuture
      horizon index
  · rintro ⟨preperiod, cycleStart, hCycle, hLasso, hPrefix⟩
    exact (E.futureIndistinguishable_iff_finitePrefix
      time left right preperiod cycleStart hCycle hLasso).2 hPrefix

/--
**Cardinality-bounded finite verification criterion.**

For a finite observer-phase space and finite source carrier, future
indistinguishability is determined by the first
`Nat.card (Time × (Source × Source))` observation horizons. The bound is
the number of possible augmented states (observer phase, left state, right
state); the lasso cycle must repeat by that bound.
-/
theorem futureIndistinguishable_iff_cardBoundedPrefix
    [Finite Time] [Finite S.Carrier]
    (time : Time) (left right : S.Carrier) :
    (E.futureFamily time).indistinguishable left right ↔
      ∀ horizon,
        horizon < Nat.card (Time × (S.Carrier × S.Carrier)) →
          ∀ index,
            ((E.family (E.futureTime horizon time)).component index).encode
                (E.futureState horizon time left) =
              ((E.family (E.futureTime horizon time)).component index).encode
                (E.futureState horizon time right) := by
  constructor
  · intro hFuture horizon hBound index
    exact (E.futureIndistinguishable_iff time left right).1 hFuture
      horizon index
  · intro hPrefix
    obtain ⟨preperiod, cycleStart, hCycleBound, hCycle, hLasso⟩ :=
      E.exists_futurePair_lasso_bounded time left right
    have hFinitePrefix :
        ∀ horizon, horizon < cycleStart → ∀ index,
          ((E.family (E.futureTime horizon time)).component index).encode
              (E.futureState horizon time left) =
            ((E.family (E.futureTime horizon time)).component index).encode
              (E.futureState horizon time right) := by
      intro horizon hBefore index
      exact hPrefix horizon (lt_of_lt_of_le hBefore hCycleBound) index
    exact (E.futureIndistinguishable_iff_finitePrefix
      time left right preperiod cycleStart hCycle hLasso).2 hFinitePrefix


/--
The finite verification index pairs a horizon below the augmented-state
cardinality bound with one observer component. When the observer index type
is finite, this type enumerates every individual comparison needed by the
verifier.
-/
abbrev FutureVerifierIndex
    (_e : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time) :=
  Fin (Nat.card (Time × (S.Carrier × S.Carrier))) × Index

/--
The bounded future-observation profile of one source state. Each entry
packages its observer code type and encoded value, so the profile remains
well-typed even when the observer representation varies with time.
-/
def futureObservationProfile
    (time : Time) (source : S.Carrier) :
    E.FutureVerifierIndex → Σ Code : Type v, Code :=
  fun horizonAndIndex =>
    E.futureObservationCode time horizonAndIndex.1.val
      horizonAndIndex.2 source

/--
The finite profile exactly captures infinite future indistinguishability:
two source states are future-indistinguishable iff their bounded profiles
are equal as dependent functions.
-/
theorem futureIndistinguishable_iff_profile_eq
    [Finite Time] [Finite S.Carrier]
    (time : Time) (left right : S.Carrier) :
    (E.futureFamily time).indistinguishable left right ↔
      E.futureObservationProfile time left =
        E.futureObservationProfile time right := by
  constructor
  · intro hFuture
    funext check
    rcases check with ⟨horizon, index⟩
    exact (E.futureObservationCode_eq_iff time horizon.val index left right).2
      ((E.futureIndistinguishable_iff time left right).1 hFuture
        horizon.val index)
  · intro hProfile
    apply (E.futureIndistinguishable_iff_cardBoundedPrefix
      time left right).2
    intro horizon hBound index
    have hEntry := congrFun hProfile (⟨⟨horizon, hBound⟩, index⟩)
    exact (E.futureObservationCode_eq_iff time horizon index left right).1 hEntry

/--
Exact operation count for the bounded profile. For finite observer indices,
the verifier compares one code per pair (bounded horizon, observer component),
so the number of component comparisons is the augmented paired-state
cardinality multiplied by the number of observer components.
-/
theorem futureVerifierIndex_card
    [Finite Time] [Finite S.Carrier] [Finite Index] :
    Nat.card E.FutureVerifierIndex =
      Nat.card (Time × (S.Carrier × S.Carrier)) * Nat.card Index := by
  classical
  letI : Fintype Time := Fintype.ofFinite Time
  letI : Fintype S.Carrier := Fintype.ofFinite S.Carrier
  letI : Fintype Index := Fintype.ofFinite Index
  simp [FutureVerifierIndex, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_fin]


end RepresentationFamilyEvolution

end VLMath
