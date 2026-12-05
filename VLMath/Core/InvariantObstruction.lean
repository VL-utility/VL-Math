import VLMath.Core.InvariantSpec
import VLMath.Core.Representation
import Mathlib.Algebra.Module.LinearMap.Basic

universe u v w

namespace VLMath

namespace InvariantSpec

variable {S : Structure.{u}} {Value : Type v}
variable (I : InvariantSpec S Value)

/--
A concrete pair of source states showing that an invariant cannot descend
through a representation: the encoder identifies the pair but the invariant
does not.
-/
structure FiberObstruction (R : Representation S) where
  left : S.Carrier
  right : S.Carrier
  sameCode : R.encode left = R.encode right
  differentInvariant : I.value left ≠ I.value right

/-- Failure to factor through a representation yields a concrete fiber witness. -/
theorem exists_fiberObstruction_of_not_factorsThrough
    (R : Representation S)
    (hNotFactor : ¬ I.FactorsThrough R) :
    Nonempty (I.FiberObstruction R) := by
  classical
  by_contra hNoWitness
  apply hNotFactor
  apply (I.factorsThrough_iff_constantOnFibers R).2
  intro left right hCode
  by_contra hDifferent
  exact hNoWitness ⟨⟨left, right, hCode, hDifferent⟩⟩

end InvariantSpec

namespace LinearObstruction

variable {K : Type u} [Semiring K]
variable {V : Type v} {W : Type w}
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/--
A dual obstruction to a global linear section of the equation
coboundary x = offset.

The witness is a linear functional that annihilates the entire image of the
coboundary map but evaluates nontrivially on the proposed offset. In matrix
coordinates this is the certificate y in the left kernel of the coboundary
matrix with y paired with the offset nonzero.
-/
def HasDualObstruction
    (coboundary : V →ₗ[K] W)
    (offset : W) : Prop :=
  ∃ dual : W →ₗ[K] K,
    dual.comp coboundary = 0 ∧ dual offset ≠ 0

/--
A dual obstruction is a complete impossibility certificate: no global
section can solve the inhomogeneous linear compatibility equations.
-/
theorem no_globalSection_of_dualObstruction
    (coboundary : V →ₗ[K] W)
    (offset : W)
    (hObstruction : HasDualObstruction coboundary offset) :
    ¬ ∃ candidate : V, coboundary candidate = offset := by
  rintro ⟨candidate, hCandidate⟩
  obtain ⟨dual, hAnnihilates, hResidual⟩ := hObstruction
  apply hResidual
  calc
    dual offset = dual (coboundary candidate) := by rw [hCandidate]
    _ = (dual.comp coboundary) candidate := rfl
    _ = 0 := by rw [hAnnihilates]; simp

end LinearObstruction
end VLMath
