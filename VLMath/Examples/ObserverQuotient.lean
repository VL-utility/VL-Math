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

end VLMath.Examples
