import VLMath.Core.AffineObserver
import Mathlib.LinearAlgebra.Matrix.Basis

universe uK uV uLabel uObserver uIndex

namespace VLMath
namespace AffineObserverSystem

open Matrix

variable {K : Type uK} {V : Type uV}
variable {Label : Type uLabel} {Observer : Type uObserver}
variable [Field K] [AddCommGroup V] [Module K V]
variable (G : AffineObserverSystem K V Label Observer)

variable {ι : Type uIndex} [Fintype ι] [DecidableEq ι]

/--
A choice of basis for the future-observable row space turns the abstract
observer-native feature code into ordinary finite coordinates.
-/ 
noncomputable def coordinateEquiv
    (B : Module.Basis ι K G.futureRowSpace) :
    G.FeatureCode ≃ₗ[K] (ι → K) :=
  B.dualBasis.equivFun

/-- Coordinates of a source state in the chosen future-observable basis. -/
noncomputable def sourceCoordinates
    (B : Module.Basis ι K G.futureRowSpace) (state : V) : ι → K :=
  G.coordinateEquiv B (G.project state)

/-- Each compiled source coordinate is evaluation of one retained row. -/
theorem sourceCoordinates_apply
    (B : Module.Basis ι K G.futureRowSpace) (state : V) (i : ι) :
    G.sourceCoordinates B state i = (B i).1 state := by
  simp [sourceCoordinates, coordinateEquiv, project, Module.Basis.dualBasis_equivFun]

/--
The linear transition written in the selected coordinates. This is the
conjugate of the already-proved observer-native quotient transition.
-/ 
noncomputable def coordinateLinear
    (B : Module.Basis ι K G.futureRowSpace) (action : Label) :
    (ι → K) →ₗ[K] (ι → K) :=
  (G.coordinateEquiv B).toLinearMap.comp
    ((G.quotientLinear action).comp
      (G.coordinateEquiv B).symm.toLinearMap)

/-- The affine offset in compiled coordinates. -/
noncomputable def coordinateBias
    (system : AffineObserverSystem K V Label Observer)
    (B : Module.Basis ι K system.futureRowSpace) (action : Label) : ι → K :=
  fun i => (B i).1 (system.bias action)

/--
The ordinary matrix of the conjugated quotient linear map, in the standard
basis of the finite coordinate function space.
-/ 
noncomputable def coordinateMatrix
    (B : Module.Basis ι K G.futureRowSpace) (action : Label) : Matrix ι ι K :=
  LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι)
    (G.coordinateLinear B action)

/-- The coordinate matrix implements the conjugated linear quotient map. -/
theorem coordinateMatrix_mulVec
    (B : Module.Basis ι K G.futureRowSpace) (action : Label)
    (code : G.FeatureCode) :
    G.coordinateMatrix B action *ᵥ G.coordinateEquiv B code =
      G.coordinateLinear B action (G.coordinateEquiv B code) := by
  simpa [coordinateMatrix, Pi.basisFun_repr] using
    (LinearMap.toMatrix_mulVec_repr
      (v₁ := Pi.basisFun K ι)
      (v₂ := Pi.basisFun K ι)
      (f := G.coordinateLinear B action)
      (x := G.coordinateEquiv B code))

/-- The coordinate map commutes with the quotient's linear action. -/
theorem coordinateEquiv_quotientLinear
    (B : Module.Basis ι K G.futureRowSpace) (action : Label)
    (code : G.FeatureCode) :
    G.coordinateEquiv B (G.quotientLinear action code) =
      G.coordinateLinear B action (G.coordinateEquiv B code) := by
  simp [coordinateLinear, LinearMap.comp_apply]

/-- The coordinate form of the affine offset is exactly row evaluation. -/
theorem coordinateEquiv_quotientBias
    (B : Module.Basis ι K G.futureRowSpace) (action : Label) :
    G.coordinateEquiv B (G.quotientBias action) =
      G.coordinateBias B action := by
  ext i
  simp [coordinateEquiv, coordinateBias, quotientBias,
    Module.Basis.dualBasis_equivFun]

/--
Executable coordinate law: after choosing a finite basis of the future row
space, every source action is represented by a matrix-vector product plus
its compiled bias.
-/ 
theorem sourceCoordinates_sourceStep
    (B : Module.Basis ι K G.futureRowSpace) (action : Label) (state : V) :
    G.sourceCoordinates B (G.sourceStep action state) =
      G.coordinateMatrix B action *ᵥ G.sourceCoordinates B state +
        G.coordinateBias B action := by
  have h := congrArg (G.coordinateEquiv B)
    (G.project_sourceStep action state)
  rw [quotientAction, map_add] at h
  rw [G.coordinateEquiv_quotientLinear,
    G.coordinateEquiv_quotientBias] at h
  rw [← G.coordinateMatrix_mulVec B action (G.project state)] at h
  simpa [sourceCoordinates] using h

/-- Decode an original observer directly from the compiled coordinate vector. -/
noncomputable def coordinateDecoder
    (B : Module.Basis ι K G.futureRowSpace) (index : Observer) :
    (ι → K) →ₗ[K] K :=
  (G.observerDecoder index).comp (G.coordinateEquiv B).symm.toLinearMap

/-- Every original observer is reconstructed exactly from compiled coordinates. -/
theorem coordinateDecoder_sourceCoordinates
    (B : Module.Basis ι K G.futureRowSpace) (index : Observer) (state : V) :
    G.coordinateDecoder B index (G.sourceCoordinates B state) =
      G.observe index state := by
  simp [coordinateDecoder, sourceCoordinates, observerDecoder_project]

/--
The compiled coordinates retain exactly the same state distinctions as the
observer-native feature code, hence exactly the all-finite-future quotient.
-/ 
theorem sourceCoordinates_eq_iff_futureIndistinguishable
    (B : Module.Basis ι K G.futureRowSpace) (x y : V) :
    G.sourceCoordinates B x = G.sourceCoordinates B y ↔
      G.futureIndistinguishable x y := by
  constructor
  · intro h
    apply (G.project_eq_iff_futureIndistinguishable x y).1
    exact (G.coordinateEquiv B).injective h
  · intro h
    exact congrArg (G.coordinateEquiv B)
      ((G.project_eq_iff_futureIndistinguishable x y).2 h)

end AffineObserverSystem
end VLMath
