import VLMath.Core.TimeVaryingFutureObserver
import VLMath.Core.FiniteFutureObserver
import VLMath.Core.IncrementalFutureVerifier
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.Card
import VLMath.Examples.RepresentationFamilyEvolution
import VLMath.Examples.InvariantEvolution

namespace VLMath.Examples

open VLMath

/--
The moving-frame example from the time-varying quotient development, now
completed by all future observations of the co-evolving source and observer.
-/
def movingFrameFutureStep (phase : Bool) :
    (movingFrameEvolution.futureFamily phase).sourceQuotient →
      (movingFrameEvolution.futureFamily (!phase)).sourceQuotient :=
  movingFrameEvolution.futureQuotientStep phase

/-- The future quotient transition commutes with the coordinate swap. -/
theorem movingFrameFutureStep_commutes
    (phase : Bool) (source : movingFrameStructure.Carrier) :
    movingFrameFutureStep phase
        (Quotient.mk (movingFrameEvolution.futureFamily phase).setoid source) =
      Quotient.mk (movingFrameEvolution.futureFamily (!phase)).setoid
        (swapFrameCoordinates source) := by
  simpa [movingFrameFutureStep, movingFrameEvolution] using
    movingFrameEvolution.futureQuotientStep_mk phase source

/--
The stationary-frame counterexample is repaired by future completion: the
completed quotient always admits the scheduled transition, even when the
present-only quotient does not.
-/
theorem fixedFrame_future_kernel_is_compatible (phase : Bool) :
    (fixedFrameEvolution.futureEvolution).kernelCompatible phase :=
  fixedFrameEvolution.futureKernelCompatible phase

/-- The corresponding transition between the completed future quotients. -/
def fixedFrameFutureStep (phase : Bool) :
    (fixedFrameEvolution.futureFamily phase).sourceQuotient →
      (fixedFrameEvolution.futureFamily (!phase)).sourceQuotient :=
  fixedFrameEvolution.futureQuotientStep phase

/-- The completed transition follows the source coordinate swap exactly. -/
theorem fixedFrameFutureStep_commutes
    (phase : Bool) (source : movingFrameStructure.Carrier) :
    fixedFrameFutureStep phase
        (Quotient.mk (fixedFrameEvolution.futureFamily phase).setoid source) =
      Quotient.mk (fixedFrameEvolution.futureFamily (!phase)).setoid
        (swapFrameCoordinates source) :=
  fixedFrameEvolution.futureQuotientStep_mk phase source



/--
The fixed-frame future family recovers both Boolean coordinates. Horizon zero
observes the first coordinate; horizon one observes the second after the
source swap. Thus future completion restores joint faithfulness even though
the present-only observer is lossy.
-/
theorem fixedFrame_futureFamily_jointlyFaithful :
    (fixedFrameEvolution.futureFamily false).jointlyFaithful := by
  intro left right hFuture
  have hFirst : left.1 = right.1 := by
    have hAtZero :=
      (fixedFrameEvolution.futureIndistinguishable_iff
        false left right).1 hFuture 0 ()
    simpa [fixedFrameEvolution,
      RepresentationFamilyEvolution.futureTime,
      RepresentationFamilyEvolution.futureState, phaseFamily] using hAtZero
  have hSecond : left.2 = right.2 := by
    have hAtOne :=
      (fixedFrameEvolution.futureIndistinguishable_iff
        false left right).1 hFuture 1 ()
    simpa [fixedFrameEvolution,
      RepresentationFamilyEvolution.futureTime,
      RepresentationFamilyEvolution.futureState,
      phaseFamily, swapFrameCoordinates] using hAtOne
  exact Prod.ext hFirst hSecond

/-- The product code of the future-completed observer family is faithful. -/
theorem fixedFrame_futureProduct_faithful :
    (fixedFrameEvolution.futureFamily false).product.faithful :=
  (fixedFrameEvolution.futureFamily false).product_faithful_iff_jointly_faithful.mpr
    fixedFrame_futureFamily_jointlyFaithful

/--
The hidden second-coordinate invariant, rejected by the present fixed frame,
does descend through the future-completed observer quotient.
-/
theorem fixedFrame_hiddenCoordinate_descends_through_future :
    ∃ quotientValue :
        (fixedFrameEvolution.futureFamily false).sourceQuotient → Bool,
      ∀ source,
        quotientValue
          (Quotient.mk (fixedFrameEvolution.futureFamily false).setoid source) =
            (hiddenCoordinateInvariant false).value source :=
  (fixedFrameEvolution.futureInvariant_descends_iff_compatible
    false hiddenCoordinateInvariant).2 (by
      intro left right hFuture
      have hEqual := fixedFrame_futureFamily_jointlyFaithful left right hFuture
      simpa [hiddenCoordinateInvariant] using congrArg Prod.snd hEqual)

/--
A sharp present/future distinction: the second coordinate is unavailable on
the present quotient but is exactly representable after future completion.
-/
theorem fixedFrame_future_completion_recovers_hiddenCoordinate :
    (∃ quotientValue :
        (fixedFrameEvolution.futureFamily false).sourceQuotient → Bool,
      ∀ source,
        quotientValue
          (Quotient.mk (fixedFrameEvolution.futureFamily false).setoid source) =
            (hiddenCoordinateInvariant false).value source) ∧
    ¬ ∃ quotientValue :
        (fixedFrameEvolution.family false).sourceQuotient → Bool,
      ∀ source,
        quotientValue
          (Quotient.mk (fixedFrameEvolution.family false).setoid source) =
            (hiddenCoordinateInvariant false).value source :=
  ⟨fixedFrame_hiddenCoordinate_descends_through_future,
    hiddenCoordinate_does_not_descend⟩



/--
The augmented pair of observer phase and two source trajectories in the
fixed-frame swap system returns exactly after two steps, even though the
present observer itself remains fixed.
-/
theorem fixedFrame_futurePair_returns_after_two
    (left right : movingFrameStructure.Carrier) :
    fixedFrameEvolution.futurePairStateAt false left right 0 =
      fixedFrameEvolution.futurePairStateAt false left right 2 := by
  rcases left with ⟨leftFirst, leftSecond⟩
  rcases right with ⟨rightFirst, rightSecond⟩
  simp [RepresentationFamilyEvolution.futurePairStateAt,
    RepresentationFamilyEvolution.futureTime,
    RepresentationFamilyEvolution.futureState,
    fixedFrameEvolution, swapFrameCoordinates]

/--
The same two-step return propagates to every later offset. Thus this example's
future paired trajectory has an exact period-two certificate from horizon zero.
-/
theorem fixedFrame_futurePair_periodic_two
    (left right : movingFrameStructure.Carrier) :
    ∀ offset,
      fixedFrameEvolution.futurePairStateAt false left right offset =
        fixedFrameEvolution.futurePairStateAt false left right (2 + offset) :=
  by
    simpa using
      fixedFrameEvolution.futurePairStateAt_shift_of_eq
        false left right 0 2
        (fixedFrame_futurePair_returns_after_two left right)

/-- The generic finite-state lasso theorem also applies to the fixed-frame system. -/
theorem fixedFrame_futurePair_has_finite_lasso
    (left right : movingFrameStructure.Carrier) :
    ∃ preperiod cycleStart, preperiod < cycleStart ∧
      ∀ offset,
        fixedFrameEvolution.futurePairStateAt false left right (preperiod + offset) =
          fixedFrameEvolution.futurePairStateAt false left right (cycleStart + offset) :=
  by
    letI : Finite movingFrameStructure.Carrier := by
      change Finite (Bool × Bool)
      infer_instance
    exact fixedFrameEvolution.exists_futurePair_lasso false left right



/-- The source carrier of the Boolean frame has exactly four states. -/
theorem fixedFrame_source_state_card :
    Nat.card movingFrameStructure.Carrier = 4 := by
  classical
  letI : Finite movingFrameStructure.Carrier := by
    change Finite (Bool × Bool)
    infer_instance
  letI : Fintype movingFrameStructure.Carrier :=
    Fintype.ofFinite movingFrameStructure.Carrier
  norm_num [Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_bool, movingFrameStructure]

/--
The augmented state space for the fixed-frame Boolean example contains
exactly 32 states: two observer phases and four choices for each of the two
source trajectories.
-/
theorem fixedFrame_futurePair_stateSpace_card :
    Nat.card (Bool ×
      (movingFrameStructure.Carrier × movingFrameStructure.Carrier)) = 32 := by
  classical
  letI : Finite movingFrameStructure.Carrier := by
    change Finite (Bool × Bool)
    infer_instance
  letI : Fintype movingFrameStructure.Carrier :=
    Fintype.ofFinite movingFrameStructure.Carrier
  norm_num [Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_bool, movingFrameStructure]

/--
In this concrete observer system, the generic lasso theorem supplies a
return index no greater than 32, the exact cardinality of the paired
observer/source state space.
-/
theorem fixedFrame_futurePair_has_lasso_bound_32
    (left right : movingFrameStructure.Carrier) :
    ∃ preperiod cycleStart, cycleStart ≤ 32 ∧ preperiod < cycleStart ∧
      ∀ offset,
        fixedFrameEvolution.futurePairStateAt false left right
            (preperiod + offset) =
          fixedFrameEvolution.futurePairStateAt false left right
            (cycleStart + offset) := by
  letI : Finite movingFrameStructure.Carrier := by
    change Finite (Bool × Bool)
    infer_instance
  obtain ⟨preperiod, cycleStart, hBound, hCycle, hLasso⟩ :=
    fixedFrameEvolution.exists_futurePair_lasso_bounded false left right
  have hBound32 : cycleStart ≤ 32 := by
    simpa only [fixedFrame_futurePair_stateSpace_card] using hBound
  exact ⟨preperiod, cycleStart, hBound32, hCycle, hLasso⟩

/--
The fixed-frame Boolean system has an exact 32-horizon verifier: agreement
at horizons 0 through 31 is necessary and sufficient for agreement at every
future horizon.
-/
theorem fixedFrame_futureIndistinguishable_iff_first_32
    (left right : movingFrameStructure.Carrier) :
    (fixedFrameEvolution.futureFamily false).indistinguishable left right ↔
      ∀ horizon, horizon < 32 → ∀ index : Unit,
        ((fixedFrameEvolution.family
          (fixedFrameEvolution.futureTime horizon false)).component index).encode
            (fixedFrameEvolution.futureState horizon false left) =
          ((fixedFrameEvolution.family
            (fixedFrameEvolution.futureTime horizon false)).component index).encode
              (fixedFrameEvolution.futureState horizon false right) := by
  letI : Finite movingFrameStructure.Carrier := by
    change Finite (Bool × Bool)
    infer_instance
  simpa only [fixedFrame_futurePair_stateSpace_card] using
    fixedFrameEvolution.futureIndistinguishable_iff_cardBoundedPrefix
      false left right


/--
The Boolean fixture's bounded observation profile is a complete finite
representation of its infinite future: profile equality and future
indistinguishability are equivalent.
-/
theorem fixedFrame_futureProfile_eq_iff
    (left right : movingFrameStructure.Carrier) :
    (fixedFrameEvolution.futureFamily false).indistinguishable left right ↔
      fixedFrameEvolution.futureObservationProfile false left =
        fixedFrameEvolution.futureObservationProfile false right := by
  letI : Finite movingFrameStructure.Carrier := by
    change Finite (Bool × Bool)
    infer_instance
  exact fixedFrameEvolution.futureIndistinguishable_iff_profile_eq
    false left right

/--
Because this fixture has one observer component and 32 bounded horizons,
its complete finite verifier profile contains exactly 32 comparison entries.
-/
theorem fixedFrame_futureVerifierIndex_card :
    Nat.card fixedFrameEvolution.FutureVerifierIndex = 32 := by
  letI : Finite movingFrameStructure.Carrier := by
    change Finite (Bool × Bool)
    infer_instance
  have h := fixedFrameEvolution.futureVerifierIndex_card
  have hUnit : Nat.card Unit = 1 := by
    simp [Nat.card_eq_fintype_card]
  rw [fixedFrame_futurePair_stateSpace_card, hUnit] at h
  norm_num at h ⊢
  exact h



/--
A concrete certificate for the fixed-frame Boolean swap. The paired observer
phase and the two source states return after two transitions, with the exact
32-state cardinality bound established above.
-/
def fixedFrame_futurePair_lassoCertificate
    (left right : movingFrameStructure.Carrier) :
    fixedFrameEvolution.FuturePairLassoCertificate false left right where
  preperiod := 0
  cycleStart := 2
  cycleStart_bound := by
    simpa only [fixedFrame_futurePair_stateSpace_card] using
      (show 2 ≤ 32 by decide)
  preperiod_lt_cycleStart := by decide
  repeats := by
    intro offset
    simpa using fixedFrame_futurePair_periodic_two left right offset

/--
The incremental cursor verifier is complete on the fixed-frame Boolean
system: it finds no mismatch in the certified prefix exactly when the two
states are indistinguishable under every future observation.
-/
/-- The fixed-frame fixture's single observer code is Boolean in every phase. -/
local instance fixedFrameObserverCodeDecidableEq :
    (phase : Bool) → (index : Unit) →
      DecidableEq ((fixedFrameEvolution.family phase).component index).Code := by
  intro phase index
  change DecidableEq Bool
  infer_instance

theorem fixedFrame_incrementalVerifier_complete
    (left right : movingFrameStructure.Carrier) :
    fixedFrameEvolution.verifyFutureWithLassoCertificate false left right
        (fixedFrame_futurePair_lassoCertificate left right) = none ↔
      (fixedFrameEvolution.futureFamily false).indistinguishable left right := by
  letI : Fintype Unit := inferInstance
  letI : DecidableEq Unit := inferInstance
  letI : ∀ phase : Bool, ∀ index : Unit,
      DecidableEq ((fixedFrameEvolution.family phase).component index).Code := by
    intro phase index
    infer_instance
  exact fixedFrameEvolution.verifyFutureWithLassoCertificate_none_iff
    false left right (fixedFrame_futurePair_lassoCertificate left right)

/--
The scan is genuinely incremental: these two states agree at horizon zero
but differ at horizon one, so the verifier advances once and reports the
single observer component as the first mismatch.
-/
theorem fixedFrame_incrementalVerifier_firstMismatch :
    fixedFrameEvolution.verifyFutureWithLassoCertificate
        false (false, false) (false, true)
        (fixedFrame_futurePair_lassoCertificate
          (false, false) (false, true)) =
      some (1, {()}) := by
  letI : Fintype Unit := inferInstance
  letI : DecidableEq Unit := inferInstance
  letI : ∀ phase : Bool, ∀ index : Unit,
      DecidableEq ((fixedFrameEvolution.family phase).component index).Code := by
    intro phase index
    infer_instance
  simp [RepresentationFamilyEvolution.verifyFutureWithLassoCertificate,
    RepresentationFamilyEvolution.scanFutureVerifierCursor,
    RepresentationFamilyEvolution.FutureVerifierCursor.mismatches,
    RepresentationFamilyEvolution.futureVerifierMismatchesAt,
    RepresentationFamilyEvolution.initialFutureVerifierCursor,
    RepresentationFamilyEvolution.advanceFutureVerifierCursor,
    fixedFrame_futurePair_lassoCertificate,
    fixedFrameEvolution, phaseFamily, swapFrameCoordinates]

end VLMath.Examples
