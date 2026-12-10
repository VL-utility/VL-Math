import VLMath.Core.InvariantSpec
import VLMath.Core.Representation
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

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
First-class proof-carrying obstruction data. The functional is the
machine-checkable dual witness; the two propositions certify that it
annihilates every coboundary and detects the inconsistent offset.
-/
structure DualObstructionCertificate
    (coboundary : V →ₗ[K] W)
    (offset : W) where
  functional : W →ₗ[K] K
  annihilatesCoboundary : functional.comp coboundary = 0
  detectsOffset : functional offset ≠ 0

/-- Forget the certificate record and retain its logical obstruction claim. -/
theorem DualObstructionCertificate.toHasDualObstruction
    {coboundary : V →ₗ[K] W} {offset : W}
    (certificate : DualObstructionCertificate coboundary offset) :
    HasDualObstruction coboundary offset :=
  ⟨certificate.functional, certificate.annihilatesCoboundary,
    certificate.detectsOffset⟩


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


/-- A first-class dual obstruction certificate directly proves no global section exists. -/
theorem no_globalSection_of_certificate
    (coboundary : V →ₗ[K] W)
    (offset : W)
    (certificate : DualObstructionCertificate coboundary offset) :
    ¬ ∃ candidate : V, coboundary candidate = offset :=
  no_globalSection_of_dualObstruction
    coboundary offset certificate.toHasDualObstruction

end LinearObstruction

namespace LinearObstruction

variable {K : Type u} [Ring K]
variable {V : Type v} {W : Type w}
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/--
If the quotient of the target by the coboundary image is projective, every
offset outside that image admits a dual obstruction witness.

The projectivity hypothesis is the exact algebraic separation condition used
by the dual-module lemma. It holds in particular for quotients that are
projective vector spaces over a field; no finite-dimensional assumption is
built into this theorem.
-/
theorem exists_dualObstruction_of_not_mem_range
    (coboundary : V →ₗ[K] W)
    (offset : W)
    (quotientProjective :
      Module.Projective K (W ⧸ LinearMap.range coboundary))
    (offsetNotInRange : offset ∉ LinearMap.range coboundary) :
    HasDualObstruction coboundary offset := by
  obtain ⟨dual, hOffset, hImage⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem
      offsetNotInRange quotientProjective
  refine ⟨dual, ?_, hOffset⟩
  apply LinearMap.ext
  intro source
  have hPair :
      dual (coboundary source) ∈
        (LinearMap.range coboundary).map dual := by
    exact ⟨coboundary source, ⟨source, rfl⟩, rfl⟩
  rw [hImage] at hPair
  exact (Submodule.mem_bot K).mp hPair

end LinearObstruction


namespace LinearObstruction

variable {K : Type u} [DivisionRing K]
variable {V : Type v} {W : Type w}
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/--
Over a division ring, a dual obstruction exists exactly when the offset is
outside the image of the coboundary map.

This is the full algebraic alternative for linear compatibility: either a
global section solves the equation, or a linear functional separates the
offset from every coboundary. No finite-dimensional assumption is needed.
-/
theorem dualObstruction_iff_not_mem_range
    (coboundary : V →ₗ[K] W)
    (offset : W) :
    HasDualObstruction coboundary offset ↔
      offset ∉ LinearMap.range coboundary := by
  constructor
  · rintro ⟨dual, hAnnihilates, hResidual⟩ hInRange
    obtain ⟨source, hSource⟩ := hInRange
    apply hResidual
    calc
      dual offset = dual (coboundary source) := by rw [hSource]
      _ = (dual.comp coboundary) source := rfl
      _ = 0 := by rw [hAnnihilates]; simp
  · intro hNotRange
    exact exists_dualObstruction_of_not_mem_range
      coboundary offset inferInstance hNotRange

end LinearObstruction

end VLMath
