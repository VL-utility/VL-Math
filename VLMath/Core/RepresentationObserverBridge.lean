import VLMath.Core.RepresentationFamily
import VLMath.Core.ObserverFamily

universe u v wIndex wAns

namespace VLMath

namespace RepresentationFamily

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/--
The identity representation exposes each source object as its own code.
It provides a common substrate on which every component representation
can be reinterpreted as an observer.
-/
def sourceRepresentation
    (_family : RepresentationFamily.{u, v, wIndex} S Index) :
    Representation S where
  Code := S.Carrier
  encode := id

/--
View one component representation as an observer over the identity source
representation. Its observer map is exactly that component's encoder.
-/
def componentObserver (index : Index) :
    Observer F.sourceRepresentation where
  View := (F.component index).Code
  observe := (F.component index).encode

/--
The observer family corresponding to a representation family. It uses the
existing indexed observer-product construction rather than duplicating its
algebra or task semantics.
-/
def observerProduct : Observer F.sourceRepresentation :=
  Observer.indexedProduct F.componentObserver

/--
The observer product's view is definitionally the dependent-product
representation code. This is the central bridge between the two abstractions.
-/
theorem observerProduct_view_eq_product_encode
    (source : S.Carrier) :
    Observer.view F.observerProduct source = F.product.encode source := by
  rfl

/--
The observer product and representation family induce exactly the same
indistinguishability kernel on the source.
-/
theorem observerProduct_indistinguishable_iff
    (x y : S.Carrier) :
    Observer.indistinguishable F.observerProduct x y ↔
      F.indistinguishable x y := by
  change
    (F.product.encode x = F.product.encode y) ↔
      F.indistinguishable x y
  exact F.product_encode_eq_iff_componentwise x y

/--
A prediction target is consistent with a representation family when it is
constant on the family kernel. This is the exact condition for an observer
built from the family to predict the target perfectly.
-/
def fiberConsistent (task : PredictionTask S) : Prop :=
  ∀ x y, F.indistinguishable x y → task.target x = task.target y

/--
Reuse the established observer-family prediction theorem: a predictor from
the joint observer exists exactly when the target is constant on the
representation family's joint fibers.
-/
theorem predicts_iff_fiberConsistent
    (task : PredictionTask S) :
    Observer.predicts F.observerProduct task ↔ F.fiberConsistent task := by
  change
    Observer.predicts (Observer.indexedProduct F.componentObserver) task ↔
      F.fiberConsistent task
  rw [Observer.IndexedProduct.predicts_iff_fiber_consistent
    (family := F.componentObserver) task]
  rfl

/--
An action task is family-sufficient when every joint indistinguishability
class has at least one action valid for every source in that class.
-/
def fiberActionSufficient (task : ActionTask S) : Prop :=
  ∀ x, ∃ action : task.Action,
    ∀ y, F.indistinguishable y x → task.valid y action

/--
Reuse the indexed observer-family action theorem: a safe policy based on the
joint observer exists exactly when every representation-family fiber has a
common valid action.
-/
theorem hasSafePolicy_iff_fiberActionSufficient
    (task : ActionTask S) :
    Observer.hasSafePolicy F.observerProduct task ↔
      F.fiberActionSufficient task := by
  change
    Observer.hasSafePolicy (Observer.indexedProduct F.componentObserver) task ↔
      F.fiberActionSufficient task
  rw [Observer.IndexedProduct.hasSafePolicy_iff_fiber_action_sufficient
    (family := F.componentObserver) task]
  rfl

/--
For a family-consistent prediction task, the canonical quotient factor is a
predictor defined directly on the information quotient.
-/
def quotientPredictor
    (task : PredictionTask S)
    (consistent : F.fiberConsistent task) :
    F.sourceQuotient → task.Answer :=
  F.factorThrough task.target consistent

/-- The quotient predictor agrees with the task target on every source class. -/
theorem quotientPredictor_correct
    (task : PredictionTask S)
    (consistent : F.fiberConsistent task)
    (source : S.Carrier) :
    F.quotientPredictor task consistent (Quotient.mk F.setoid source) =
      task.target source :=
  F.factorThrough_mk task.target consistent source

/--
Every family-consistent target factors uniquely through the canonical
information quotient, so the quotient is sufficient for all tasks that the
family itself can solve.
-/
theorem quotientPredictor_unique
    (task : PredictionTask S)
    (consistent : F.fiberConsistent task)
    (candidate : F.sourceQuotient → task.Answer)
    (candidate_correct :
      ∀ source,
        candidate (Quotient.mk F.setoid source) = task.target source) :
    candidate = F.quotientPredictor task consistent :=
  F.factorThrough_unique task.target consistent candidate candidate_correct

end RepresentationFamily
end VLMath
