import VLMath.Core.ObserverFamily
import VLMath.Examples.Prediction
import VLMath.Examples.ObserverProduct

namespace VLMath.Examples

open VLMath

/--
An indexed family of the two partial Boolean-pair observers. The index
selects which coordinate is visible.
-/
def boolPairObserverFamily : Bool → Observer boolPairIdentity
  | false => firstCoordinateObserver
  | true => secondCoordinateObserver

/-- Read both coordinates from the indexed product view. -/
def boolPairIndexedPredictor :
    Observer.Predictor
      (Observer.indexedProduct boolPairObserverFamily)
      boolPairIdentityTask where
  predict := fun observed => (observed.val false, observed.val true)

/--
The dependent-function product of the two partial observers predicts the
whole Boolean pair, even though either indexed component alone cannot.
-/
theorem indexed_product_recovers_pair :
    Observer.predicts
      (Observer.indexedProduct boolPairObserverFamily)
      boolPairIdentityTask := by
  refine ⟨boolPairIndexedPredictor, ?_⟩
  intro state
  rfl

/-- Each component of the family is a projection of the indexed product. -/
def indexedProductFirstProjection :
    Observer.Refinement
      (Observer.indexedProduct boolPairObserverFamily)
      firstCoordinateObserver :=
  Observer.IndexedProduct.projection (family := boolPairObserverFamily) false

def indexedProductSecondProjection :
    Observer.Refinement
      (Observer.indexedProduct boolPairObserverFamily)
      secondCoordinateObserver :=
  Observer.IndexedProduct.projection (family := boolPairObserverFamily) true

/--
Any fine observer refining both indexed components factors into the
indexed product by combining its component refinement maps.
-/
def boolPairIndexedUniversalFactor
    {Fine : Observer boolPairIdentity}
    (first : Observer.Refinement Fine firstCoordinateObserver)
    (second : Observer.Refinement Fine secondCoordinateObserver) :
    Observer.Refinement Fine
      (Observer.indexedProduct boolPairObserverFamily) :=
  Observer.IndexedProduct.combineRefinements
    (fun index => by
      cases index
      · exact first
      · exact second)

/-- Component-wise view equality is sufficient to recover the pair. -/
theorem boolPair_family_fiber_consistent :
    Observer.IndexedProduct.fiberConsistent
      (family := boolPairObserverFamily) boolPairIdentityTask := by
  intro x y hViews
  exact Prod.ext (hViews false) (hViews true)

/-- The family-level prediction criterion recovers the Boolean pair. -/
theorem indexed_product_recovers_pair_by_family_criterion :
    Observer.predicts
      (Observer.indexedProduct boolPairObserverFamily)
      boolPairIdentityTask :=
  (Observer.IndexedProduct.predicts_iff_fiber_consistent
    (family := boolPairObserverFamily) boolPairIdentityTask).2
    boolPair_family_fiber_consistent

/-- The same joint family admits an exact safe action policy. -/
def boolPairExactActionTask : ActionTask boolPairDomain where
  Action := Bool × Bool
  valid := fun state action => action = state

theorem indexed_product_has_safe_pair_action :
    Observer.hasSafePolicy
      (Observer.indexedProduct boolPairObserverFamily)
      boolPairExactActionTask := by
  apply (Observer.IndexedProduct.hasSafePolicy_iff_fiber_action_sufficient
    (family := boolPairObserverFamily) boolPairExactActionTask).2
  intro state
  refine ⟨state, ?_⟩
  intro other hViews
  exact (Prod.ext (hViews false) (hViews true)).symm

end VLMath.Examples
