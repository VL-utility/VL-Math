import VLMath.Core.FiniteFutureObserver

import Mathlib.Data.Finset.Card

universe u v wIndex wTime

namespace VLMath
namespace RepresentationFamilyEvolution

variable {S : Structure.{u}} {Index : Type wIndex} {Time : Type wTime}
variable (E : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)

/--
A verifier cursor holds the current observer phase, both source states being
compared, and the absolute future horizon. It is the mutable state of the
incremental verifier, expressed as an immutable Lean value.
-/
structure FutureVerifierCursor
    (E : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time) where
  horizon : Nat
  phase : Time
  left : S.Carrier
  right : S.Carrier

/-- The augmented paired state carried by a verifier cursor. -/
def FutureVerifierCursor.pairedState
    (cursor : E.FutureVerifierCursor) :
    Time × (S.Carrier × S.Carrier) :=
  (cursor.phase, (cursor.left, cursor.right))

/-- Start a comparison at the supplied observer phase and source pair. -/
def initialFutureVerifierCursor
    (evolution : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)
    (time : Time) (left right : S.Carrier) :
    FutureVerifierCursor evolution :=
  ⟨0, time, left, right⟩

/--
Advance one observation step. The cursor follows the same non-autonomous
schedule as the source dynamics: the current phase selects both source
transitions and the next observer phase.
-/
def advanceFutureVerifierCursor
    (evolution : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)
    (cursor : FutureVerifierCursor evolution) :
    FutureVerifierCursor evolution :=
  ⟨cursor.horizon + 1,
    evolution.next cursor.phase,
    evolution.step cursor.phase cursor.left,
    evolution.step cursor.phase cursor.right⟩

/-- Iterate the cursor transition by a finite number of observation steps. -/
def iterateFutureVerifierCursor
    (evolution : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)
    (cursor : FutureVerifierCursor evolution) : Nat → FutureVerifierCursor evolution
  | 0 => cursor
  | horizon + 1 =>
      advanceFutureVerifierCursor evolution
        (iterateFutureVerifierCursor evolution cursor horizon)

/-- Advancing a cursor before iterating is the same as iterating one step farther. -/
theorem iterateFutureVerifierCursor_advance
    (cursor : E.FutureVerifierCursor) (horizon : Nat) :
    E.iterateFutureVerifierCursor
        (E.advanceFutureVerifierCursor cursor) horizon =
      E.iterateFutureVerifierCursor cursor (horizon + 1) := by
  induction horizon with
  | zero => simp [iterateFutureVerifierCursor]
  | succ horizon ih =>
      simp [iterateFutureVerifierCursor, ih]

/-- The cursor reached from an initial state has the requested absolute horizon. -/
theorem iterateFutureVerifierCursor_horizon
    (cursor : E.FutureVerifierCursor) (horizon : Nat) :
    (E.iterateFutureVerifierCursor cursor horizon).horizon =
      cursor.horizon + horizon := by
  induction horizon with
  | zero => rfl
  | succ horizon ih =>
      simp only [iterateFutureVerifierCursor, advanceFutureVerifierCursor, ih]
      omega

/--
The augmented source pair in a cursor follows the deterministic paired
transition used by the lasso theorem.
-/
theorem advanceFutureVerifierCursor_pairedState
    (cursor : E.FutureVerifierCursor) :
    (E.advanceFutureVerifierCursor cursor).pairedState =
      E.futurePairStep cursor.pairedState := by
  rfl

/-- The cursor generated from an initial pair tracks the formal future pair exactly. -/
theorem futureVerifierCursorAt_pairedState
    (time : Time) (left right : S.Carrier) (horizon : Nat) :
    (E.iterateFutureVerifierCursor
      (E.initialFutureVerifierCursor time left right) horizon).pairedState =
      E.futurePairStateAt time left right horizon := by
  induction horizon with
  | zero => rfl
  | succ horizon ih =>
      calc
        (E.iterateFutureVerifierCursor
          (E.initialFutureVerifierCursor time left right) (horizon + 1)).pairedState =
            E.futurePairStep
              ((E.iterateFutureVerifierCursor
                (E.initialFutureVerifierCursor time left right) horizon).pairedState) := by
                  rfl
        _ = E.futurePairStep (E.futurePairStateAt time left right horizon) :=
          congrArg E.futurePairStep ih
        _ = E.futurePairStateAt time left right (horizon + 1) :=
          (E.futurePairStateAt_succ time left right horizon).symm

/--
The observer components that disagree on the current pair of source states.
This returns every disagreeing component at the current horizon; the
incremental scan stops at the first horizon for which this finite set is
nonempty.
-/
def futureVerifierMismatchesAt
    [Fintype Index] [DecidableEq Index]
    [∀ phase index, DecidableEq ((E.family phase).component index).Code]
    (phase : Time) (left right : S.Carrier) : Finset Index :=
  Finset.univ.filter fun index =>
    ((E.family phase).component index).encode left ≠
      ((E.family phase).component index).encode right

/-- Membership in the mismatch set is exactly component-code inequality. -/
theorem mem_futureVerifierMismatchesAt
    [Fintype Index] [DecidableEq Index]
    [∀ phase index, DecidableEq ((E.family phase).component index).Code]
    (phase : Time) (left right : S.Carrier) (index : Index) :
    index ∈ E.futureVerifierMismatchesAt phase left right ↔
      ((E.family phase).component index).encode left ≠
        ((E.family phase).component index).encode right := by
  simp [futureVerifierMismatchesAt]

/-- No component differs exactly when the current mismatch set is empty. -/
theorem futureVerifierMismatchesAt_eq_empty_iff
    [Fintype Index] [DecidableEq Index]
    [∀ phase index, DecidableEq ((E.family phase).component index).Code]
    (phase : Time) (left right : S.Carrier) :
    E.futureVerifierMismatchesAt phase left right = ∅ ↔
      ∀ index,
        ((E.family phase).component index).encode left =
          ((E.family phase).component index).encode right := by
  constructor
  · intro hEmpty index
    by_contra hDifferent
    have hMem := (E.mem_futureVerifierMismatchesAt
      phase left right index).2 hDifferent
    simpa [hEmpty] using hMem
  · intro hEqual
    apply Finset.ext
    intro index
    simp [futureVerifierMismatchesAt, hEqual index]

/-- The mismatching components at the cursor's current observer phase. -/
def FutureVerifierCursor.mismatches
    [Fintype Index] [DecidableEq Index]
    [∀ phase index, DecidableEq ((E.family phase).component index).Code]
    (cursor : E.FutureVerifierCursor) : Finset Index :=
  E.futureVerifierMismatchesAt cursor.phase cursor.left cursor.right

/-- Mismatches at the cursor's n-th successor are the mismatches at future horizon n. -/
theorem futureVerifierCursorAt_mismatches
    [Fintype Index] [DecidableEq Index]
    [∀ phase index, DecidableEq ((E.family phase).component index).Code]
    (time : Time) (left right : S.Carrier) (horizon : Nat) :
    (E.iterateFutureVerifierCursor
      (E.initialFutureVerifierCursor time left right) horizon).mismatches =
      E.futureVerifierMismatchesAt
        (E.futureTime horizon time)
        (E.futureState horizon time left)
        (E.futureState horizon time right) := by
  have hState := E.futureVerifierCursorAt_pairedState time left right horizon
  have hCompare := congrArg
    (fun state : Time × (S.Carrier × S.Carrier) =>
      E.futureVerifierMismatchesAt state.1 state.2.1 state.2.2) hState
  simpa [FutureVerifierCursor.mismatches,
    FutureVerifierCursor.pairedState,
    futurePairStateAt] using hCompare

/--
Incrementally inspect at most the supplied number of consecutive cursor
states. A nonempty mismatch set is returned with its absolute horizon;
otherwise the cursor advances exactly one scheduled step. Because recursion
proceeds in horizon order, any returned horizon is the first horizon with a
mismatch.
-/
def scanFutureVerifierCursor
    (evolution : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)
    [Fintype Index] [DecidableEq Index]
    [∀ phase index, DecidableEq ((evolution.family phase).component index).Code]
    (cursor : FutureVerifierCursor evolution) :
    Nat → Option (Nat × Finset Index)
  | 0 => none
  | fuel + 1 =>
      let mismatches := futureVerifierMismatchesAt
        (E := evolution) cursor.phase cursor.left cursor.right
      if mismatches = ∅ then
        scanFutureVerifierCursor evolution
          (advanceFutureVerifierCursor evolution cursor) fuel
      else
        some (cursor.horizon, mismatches)

/--
The incremental scan returns no mismatch exactly when every cursor position
inside its finite fuel window has equal component observations.
-/
theorem scanFutureVerifierCursor_none_iff
    [Fintype Index] [DecidableEq Index]
    [∀ phase index, DecidableEq ((E.family phase).component index).Code]
    (cursor : E.FutureVerifierCursor) (fuel : Nat) :
    E.scanFutureVerifierCursor cursor fuel = none ↔
      ∀ offset, offset < fuel →
        (E.iterateFutureVerifierCursor cursor offset).mismatches = ∅ := by
  induction fuel generalizing cursor with
  | zero =>
      simp [scanFutureVerifierCursor]
  | succ fuel ih =>
      by_cases hEmpty : cursor.mismatches = ∅
      · constructor
        · intro hScan offset hOffset
          by_cases hZero : offset = 0
          · subst offset
            simpa [iterateFutureVerifierCursor] using hEmpty
          · obtain ⟨previous, rfl⟩ :=
              Nat.exists_eq_succ_of_ne_zero hZero
            have hPrevious : previous < fuel := by omega
            have hEmpty' :
                E.futureVerifierMismatchesAt cursor.phase cursor.left cursor.right = ∅ := by
              simpa [FutureVerifierCursor.mismatches] using hEmpty
            have hTail :
                E.scanFutureVerifierCursor
                  (E.advanceFutureVerifierCursor cursor) fuel = none := by
              simpa [scanFutureVerifierCursor, hEmpty'] using hScan
            have hMismatch := (ih
              (E.advanceFutureVerifierCursor cursor)).1 hTail
              previous hPrevious
            simpa [E.iterateFutureVerifierCursor_advance] using hMismatch
        · intro hAll
          have hTail :
              ∀ offset, offset < fuel →
                (E.iterateFutureVerifierCursor
                  (E.advanceFutureVerifierCursor cursor) offset).mismatches = ∅ := by
            intro offset hOffset
            have hAtNext := hAll (offset + 1) (by omega)
            simpa [E.iterateFutureVerifierCursor_advance] using hAtNext
          have hScanTail := (ih
            (E.advanceFutureVerifierCursor cursor)).2 hTail
          have hEmpty' :
              E.futureVerifierMismatchesAt cursor.phase cursor.left cursor.right = ∅ := by
            simpa [FutureVerifierCursor.mismatches] using hEmpty
          simpa [scanFutureVerifierCursor, hEmpty'] using hScanTail
      · constructor
        · intro hScan
          have hNonempty' :
              E.futureVerifierMismatchesAt cursor.phase cursor.left cursor.right ≠ ∅ := by
            simpa [FutureVerifierCursor.mismatches] using hEmpty
          simp [scanFutureVerifierCursor, hNonempty'] at hScan
        · intro hAll
          have hAtZero : cursor.mismatches = ∅ := by
            simpa [iterateFutureVerifierCursor] using hAll 0 (by omega)
          exact (hEmpty hAtZero).elim

/--
A paired lasso certificate carries the preperiod, the cycle return index,
the finite-state cardinality bound, and the proof that the paired future
repeats at every equal offset.
-/
structure FuturePairLassoCertificate
    (time : Time) (left right : S.Carrier) where
  preperiod : Nat
  cycleStart : Nat
  cycleStart_bound :
    cycleStart ≤ Nat.card (Time × (S.Carrier × S.Carrier))
  preperiod_lt_cycleStart : preperiod < cycleStart
  repeats :
    ∀ offset,
      E.futurePairStateAt time left right (preperiod + offset) =
        E.futurePairStateAt time left right (cycleStart + offset)

/-- Build a proof-carrying lasso certificate from the finite-state theorem. -/
noncomputable def chooseFuturePairLassoCertificate
    [Finite Time] [Finite S.Carrier]
    (time : Time) (left right : S.Carrier) :
    E.FuturePairLassoCertificate time left right := by
  classical
  let hBounded :=
    E.exists_futurePair_lasso_bounded time left right
  let preperiod := Classical.choose hBounded
  have hAfterPreperiod := Classical.choose_spec hBounded
  let cycleStart := Classical.choose hAfterPreperiod
  have hCertificate := Classical.choose_spec hAfterPreperiod
  exact
    { preperiod := preperiod
      cycleStart := cycleStart
      cycleStart_bound := hCertificate.1
      preperiod_lt_cycleStart := hCertificate.2.1
      repeats := hCertificate.2.2 }

/--
Run the incremental verifier only through the certified prefix. The scan
does not enter the cycle: the lasso proves that every later paired state is
equal to one already reached before cycleStart.
-/
def verifyFutureWithLassoCertificate
    [Fintype Index] [DecidableEq Index]
    [∀ phase index, DecidableEq ((E.family phase).component index).Code]
    (time : Time) (left right : S.Carrier)
    (certificate : E.FuturePairLassoCertificate time left right) :
    Option (Nat × Finset Index) :=
  E.scanFutureVerifierCursor
    (E.initialFutureVerifierCursor time left right)
    certificate.cycleStart

/--
**Completeness of the incremental lasso verifier.** The certified-prefix scan
returns no mismatch exactly when the source states are indistinguishable under
the entire infinite future family. Thus the verifier checks each prefix
horizon once and uses the lasso proof to skip the repeating tail.
-/
theorem verifyFutureWithLassoCertificate_none_iff
    [Fintype Index] [DecidableEq Index]
    [∀ phase index, DecidableEq ((E.family phase).component index).Code]
    (time : Time) (left right : S.Carrier)
    (certificate : E.FuturePairLassoCertificate time left right) :
    E.verifyFutureWithLassoCertificate time left right certificate = none ↔
      (E.futureFamily time).indistinguishable left right := by
  have hScan := E.scanFutureVerifierCursor_none_iff
    (E.initialFutureVerifierCursor time left right)
    certificate.cycleStart
  constructor
  · intro hNoMismatch
    have hPrefix := hScan.1 hNoMismatch
    apply (E.futureIndistinguishable_iff_finitePrefix
      time left right certificate.preperiod certificate.cycleStart
      certificate.preperiod_lt_cycleStart certificate.repeats).2
    intro horizon hBound index
    have hEmpty := hPrefix horizon hBound
    rw [E.futureVerifierCursorAt_mismatches] at hEmpty
    exact (E.futureVerifierMismatchesAt_eq_empty_iff
      (E.futureTime horizon time)
      (E.futureState horizon time left)
      (E.futureState horizon time right)).1 hEmpty index
  · intro hFuture
    apply hScan.2
    intro horizon hBound
    rw [E.futureVerifierCursorAt_mismatches]
    apply (E.futureVerifierMismatchesAt_eq_empty_iff
      (E.futureTime horizon time)
      (E.futureState horizon time left)
      (E.futureState horizon time right)).2
    intro index
    exact (E.futureIndistinguishable_iff time left right).1
      hFuture horizon index

end RepresentationFamilyEvolution
end VLMath
