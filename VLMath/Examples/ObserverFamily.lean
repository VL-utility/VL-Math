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

end VLMath.Examples
