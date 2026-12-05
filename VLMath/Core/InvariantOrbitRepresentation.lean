import VLMath.Core.InvariantSpec
import Mathlib.GroupTheory.GroupAction.Basic

universe u v w

namespace VLMath

namespace InvariantSpec

variable {S : Structure.{u}} {Value : Type v}
variable {G : Type w} [Group G] [MulAction G S.Carrier]
variable (I : InvariantSpec.{u, v} S Value)

/--
An invariant is preserved by the group action when changing a state within
its orbit never changes the invariant value.
-/
def PreservedUnderAction : Prop :=
  ∀ symmetry : G, ∀ state : S.Carrier,
    I.value (symmetry • state) = I.value state

/--
The representation whose codes are complete group-action orbits. Two source
states receive the same code exactly when they lie in the same orbit.
-/
def orbitRepresentation (_I : InvariantSpec.{u, v} S Value) : Representation S where
  Code := Quotient (MulAction.orbitRel G S.Carrier)
  encode := fun state => Quotient.mk (MulAction.orbitRel G S.Carrier) state

/--
An invariant is constant on the fibers of the orbit representation exactly
when it is preserved by every acting group element.
-/
theorem constantOnOrbitFibers_iff_preservedUnderAction :
    I.ConstantOnFibers (I.orbitRepresentation (G := G)) ↔
      I.PreservedUnderAction (G := G) := by
  constructor
  · intro hFibers symmetry state
    symm
    apply hFibers state (symmetry • state)
    apply Quotient.sound
    change state ∈ MulAction.orbit G (symmetry • state)
    exact ⟨symmetry⁻¹, by simp⟩
  · intro hAction left right hEncoded
    have hSameOrbit :
        MulAction.orbitRel G S.Carrier left right :=
      Quotient.exact hEncoded
    obtain ⟨symmetry, hSymmetry⟩ :=
      (MulAction.orbitRel_apply).1 hSameOrbit
    calc
      I.value left = I.value (symmetry • right) := by rw [← hSymmetry]
      _ = I.value right := hAction symmetry right

/--
The value-valued invariant descends through the orbit representation if and
only if it is preserved by the group action. This joins the generic
representation-adequacy calculus to symmetry-relative invariants.
-/
theorem factorsThrough_orbitRepresentation_iff_preservedUnderAction :
    I.FactorsThrough (I.orbitRepresentation (G := G)) ↔
      I.PreservedUnderAction (G := G) :=
  (I.factorsThrough_iff_constantOnFibers
      (I.orbitRepresentation (G := G))).trans
    (I.constantOnOrbitFibers_iff_preservedUnderAction (G := G))

end InvariantSpec
end VLMath
