import VLMath.Core.AffineObserver
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace VLMath.Examples

open VLMath

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev F2 := ZMod 2
abbrev TwoBitState := Fin 2 → F2

/-- Copy the hidden second coordinate into both source coordinates. -/
def copyHiddenToVisible : TwoBitState →ₗ[F2] TwoBitState where
  toFun state := fun _ => state 1
  map_add' := by
    intro x y
    ext index
    simp
  map_smul' := by
    intro scalar x
    ext index
    simp

/-- The present observer reads only the first coordinate. -/
def firstCoordinate : TwoBitState →ₗ[F2] F2 where
  toFun state := state 0
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro scalar x
    rfl

/-- One-action affine system over GF(2), with no translation. -/
def hiddenCopySystem :
    AffineObserverSystem F2 TwoBitState Unit Unit where
  linearPart := fun _ => copyHiddenToVisible
  bias := fun _ => 0
  observe := fun _ => firstCoordinate

/-- The source state with both coordinates zero. -/
def zeroTwoBit : TwoBitState := fun _ => 0

/-- A source state whose hidden coordinate is one and visible coordinate zero. -/
def hiddenOneTwoBit : TwoBitState := fun index =>
  if index = 1 then 1 else 0

/--
The original observer merges these states: their present first coordinates
are both zero.
-/
theorem presentObserver_merges_hidden_pair :
    hiddenCopySystem.representationFamily.indistinguishable
      zeroTwoBit hiddenOneTwoBit := by
  change ∀ index : Unit,
    firstCoordinate zeroTwoBit = firstCoordinate hiddenOneTwoBit
  intro index
  rfl

/--
After one declared action, the copied hidden coordinate becomes visible.
The all-future observer therefore separates the pair.
-/
theorem futureObserver_detects_hidden_pair :
    ¬ hiddenCopySystem.futureIndistinguishable
      zeroTwoBit hiddenOneTwoBit := by
  intro h
  have hFuture :=
    (hiddenCopySystem.futureIndistinguishable_iff
      zeroTwoBit hiddenOneTwoBit).1 h
  have hAfterOne := hFuture [()] ()
  change firstCoordinate
      (hiddenCopySystem.wordState [()] zeroTwoBit) =
    firstCoordinate
      (hiddenCopySystem.wordState [()] hiddenOneTwoBit) at hAfterOne
  norm_num [firstCoordinate, hiddenCopySystem,
    AffineObserverSystem.wordState, AffineObserverSystem.sourceStep,
    RepresentationFamily.actionWordIterate, copyHiddenToVisible,
    zeroTwoBit, hiddenOneTwoBit] at hAfterOne

/--
The observer-native affine feature code is exactly the future quotient:
states with equal feature codes have equal outputs after every finite action
word, and conversely.
-/
theorem featureCode_separates_hidden_pair :
    hiddenCopySystem.project zeroTwoBit ≠
      hiddenCopySystem.project hiddenOneTwoBit := by
  intro hEqual
  have hFuture :=
    (hiddenCopySystem.project_eq_iff_futureIndistinguishable
      zeroTwoBit hiddenOneTwoBit).1 hEqual
  exact futureObserver_detects_hidden_pair hFuture

/--
The induced feature transition preserves the projected state exactly,
including the source affine bias term.
-/
theorem feature_transition_correct (state : TwoBitState) :
    hiddenCopySystem.project
        (hiddenCopySystem.sourceStep () state) =
      hiddenCopySystem.quotientAction ()
        (hiddenCopySystem.project state) :=
  hiddenCopySystem.project_sourceStep () state

/-- The original observer is reconstructed from the quotient feature code. -/
theorem original_observer_decodes (state : TwoBitState) :
    hiddenCopySystem.observerDecoder ()
        (hiddenCopySystem.project state) =
      firstCoordinate state :=
  hiddenCopySystem.observerDecoder_project () state

end VLMath.Examples
