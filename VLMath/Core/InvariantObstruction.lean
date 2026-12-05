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
  have hNotConstant : ¬ I.ConstantOnFibers R :=
    fun hConstant => hNotFactor
      ((I.factorsThrough_iff_constantOnFibers R).2 hConstant)
  push Not at hNotConstant
  obtain ⟨left, right, hCode, hValue⟩ := hNotConstant
  exact ⟨⟨left, right, hCode, hValue⟩⟩

end InvariantSpec

section LinearObstruction

variable {K : Type u} [Field K]
variable {V : Type v} {W : Type w}
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/--
A dual obstruction to a global linear section of the equation
coboundary x = offset.

The witness is a linear functional that annihilates the entire image of the
coboundary map but evaluates nontrivially on the proposed offset. In matrix
coordinates this is the certificate y in ker((delta-zero) transpose)
with y paired with c nonzero.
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
    ¬ ∃ section : V, coboundary section = offset := by
  rintro ⟨section, hSection⟩
  obtain ⟨dual, hAnnihilates, hResidual⟩ := hObstruction
  apply hResidual
  calc
    dual offset = dual (coboundary section) := by rw [hSection]
    _ = (dual.comp coboundary) section := rfl
    _ = 0 := by rw [hAnnihilates]; simp

end LinearObstruction
end VLMath
