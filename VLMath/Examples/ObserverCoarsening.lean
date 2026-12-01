import VLMath.Core.ObserverCoarsening
import VLMath.Examples.ObserverProduct

namespace VLMath.Examples

open VLMath

local instance : Nonempty boolPairIdentity.Code := ⟨(false, false)⟩

/-- The complete Boolean-pair observer, before discarding a coordinate. -/
def boolPairIdentityObserver : Observer boolPairIdentity where
  View := Bool × Bool
  observe := id

/-- The complete observer refines the first-coordinate observer. -/
def boolPairIdentityRefinesFirst :
    Observer.Refinement boolPairIdentityObserver firstCoordinateObserver where
  mapView := Prod.fst
  preserves := by
    intro code
    rfl

/--
The common coarsening of the complete observer and the first-coordinate
observer is equivalent to the first-coordinate observer itself.
-/
theorem common_coarsening_with_identity_is_first_coordinate :
    Observer.equivalent
      (Observer.commonCoarsening
        boolPairIdentityObserver firstCoordinateObserver)
      firstCoordinateObserver := by
  refine ⟨?_, ?_⟩
  · exact ⟨Observer.CommonCoarsening.factorThrough
      boolPairIdentityRefinesFirst (Observer.Refinement.identity firstCoordinateObserver)⟩
  · exact ⟨Observer.CommonCoarsening.secondRefines
      boolPairIdentityObserver firstCoordinateObserver⟩

/--
A transitive chain can connect codes even when neither observer directly
identifies the two endpoints: the first observer identifies the first edge,
and the second observer identifies the second edge.
-/ 
theorem generated_relation_uses_both_kernels_transitively :
    Observer.CommonCoarsening.GeneratedRelation
      firstCoordinateObserver secondCoordinateObserver
      (false, false) (true, true) := by
  exact Observer.CommonCoarsening.GeneratedRelation.trans
    (Observer.CommonCoarsening.GeneratedRelation.first
      (O₁ := firstCoordinateObserver) (O₂ := secondCoordinateObserver)
      (false, false) (false, true) rfl)
    (Observer.CommonCoarsening.GeneratedRelation.second
      (O₁ := firstCoordinateObserver) (O₂ := secondCoordinateObserver)
      (false, true) (true, true) rfl)

/--
The generated equivalence closure matters: common coarsening is derived from
the two full observation kernels, not from a hand-selected sensor.
-/
theorem common_coarsening_projects_to_both :
    Observer.Refinement.refines
      boolPairIdentityObserver
      (Observer.commonCoarsening
        boolPairIdentityObserver firstCoordinateObserver) ∧
    Observer.Refinement.refines
      firstCoordinateObserver
      (Observer.commonCoarsening
        boolPairIdentityObserver firstCoordinateObserver) :=
  ⟨⟨Observer.CommonCoarsening.firstRefines
      boolPairIdentityObserver firstCoordinateObserver⟩,
    ⟨Observer.CommonCoarsening.secondRefines
      boolPairIdentityObserver firstCoordinateObserver⟩⟩

end VLMath.Examples
