import VLMath.Core.ObserverQuotient
import VLMath.Examples.ObserverCoarsening

namespace VLMath.Examples

open VLMath

local instance : Nonempty boolPairIdentity.Code := ⟨(false, false)⟩

/-- The binary product is an upper bound of both Boolean-coordinate observers. -/
theorem boolPair_product_is_join_upper_bound :
    Observer.Class.ofObserver firstCoordinateObserver ≤
      Observer.Class.ofObserver
        (Observer.product firstCoordinateObserver secondCoordinateObserver) ∧
    Observer.Class.ofObserver secondCoordinateObserver ≤
      Observer.Class.ofObserver
        (Observer.product firstCoordinateObserver secondCoordinateObserver) :=
  ⟨
    (Observer.Class.product_is_join
      firstCoordinateObserver secondCoordinateObserver).1,
    (Observer.Class.product_is_join
      firstCoordinateObserver secondCoordinateObserver).2.1
  ⟩

/-- The common coarsening is a lower bound of the complete and first views. -/
theorem boolPair_common_coarsening_is_meet_lower_bound :
    Observer.Class.ofObserver
      (Observer.commonCoarsening
        boolPairIdentityObserver firstCoordinateObserver) ≤
        Observer.Class.ofObserver boolPairIdentityObserver ∧
    Observer.Class.ofObserver
      (Observer.commonCoarsening
        boolPairIdentityObserver firstCoordinateObserver) ≤
        Observer.Class.ofObserver firstCoordinateObserver :=
  ⟨
    (Observer.Class.commonCoarsening_is_meet
      boolPairIdentityObserver firstCoordinateObserver).1,
    (Observer.Class.commonCoarsening_is_meet
      boolPairIdentityObserver firstCoordinateObserver).2.1
  ⟩

/-- Equivalent observers with different view types denote the same quotient class. -/
theorem equivalent_observers_have_equal_classes :
    Observer.Class.ofObserver
      (Observer.commonCoarsening
        boolPairIdentityObserver firstCoordinateObserver) =
      Observer.Class.ofObserver firstCoordinateObserver := by
  apply Quotient.sound
  exact common_coarsening_with_identity_is_first_coordinate

/-- Join notation computes the class of the product observer. -/
theorem boolPair_join_is_product :
    Observer.Class.ofObserver firstCoordinateObserver ⊔
      Observer.Class.ofObserver secondCoordinateObserver =
      Observer.Class.ofObserver
        (Observer.product firstCoordinateObserver secondCoordinateObserver) := by
  simp

/-- Meet notation computes the class of the greatest common coarsening. -/
theorem boolPair_meet_is_common_coarsening :
    Observer.Class.ofObserver boolPairIdentityObserver ⊓
      Observer.Class.ofObserver firstCoordinateObserver =
      Observer.Class.ofObserver
        (Observer.commonCoarsening
          boolPairIdentityObserver firstCoordinateObserver) := by
  simp

/-- The standard supremum lemma proves the product is the least upper bound. -/
theorem boolPair_join_least :
    ∀ D : Observer.Class boolPairIdentity,
      Observer.Class.ofObserver firstCoordinateObserver ≤ D →
      Observer.Class.ofObserver secondCoordinateObserver ≤ D →
      (Observer.Class.ofObserver firstCoordinateObserver ⊔
        Observer.Class.ofObserver secondCoordinateObserver) ≤ D := by
  intro D h₁ h₂
  exact sup_le h₁ h₂

/-- The standard infimum lemma proves the common coarsening is greatest. -/
theorem boolPair_meet_greatest :
    ∀ D : Observer.Class boolPairIdentity,
      D ≤ Observer.Class.ofObserver boolPairIdentityObserver →
      D ≤ Observer.Class.ofObserver firstCoordinateObserver →
      D ≤ (Observer.Class.ofObserver boolPairIdentityObserver ⊓
        Observer.Class.ofObserver firstCoordinateObserver) := by
  intro D h₁ h₂
  exact le_inf h₁ h₂

end VLMath.Examples
