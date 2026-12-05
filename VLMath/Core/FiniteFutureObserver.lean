import VLMath.Core.TimeVaryingFutureObserver
import Mathlib.Data.Fintype.Pigeonhole

universe u v wIndex wTime

namespace VLMath

namespace RepresentationFamilyEvolution

variable {S : Structure.{u}} {Index : Type wIndex} {Time : Type wTime}
variable (E : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)

/-- The joint scheduled state of two source trajectories and their observer phase. -/
abbrev FuturePairState := Time × (S.Carrier × S.Carrier)

/-- Advance the observer phase and both source states by one scheduled step. -/
def futurePairStep (state : FuturePairState) : FuturePairState :=
  (E.next state.1,
    (E.step state.1 state.2.1, E.step state.1 state.2.2))

/--
The observer phase and paired source states after a given number of future
steps. This augmented state is the finite-state object used by the lasso
certificate below.
-/
def futurePairStateAt
    (time : Time) (left right : S.Carrier) (horizon : Nat) :
    FuturePairState :=
  (E.futureTime horizon time,
    (E.futureState horizon time left, E.futureState horizon time right))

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

end RepresentationFamilyEvolution

end VLMath
