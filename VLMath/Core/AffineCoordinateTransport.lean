import VLMath.Core.AffineObserverCoordinates
import Mathlib.Data.Matrix.Mul

universe uK uV uLabel uObserver uIndex

namespace VLMath
namespace AffineObserverSystem

open Matrix
open scoped Matrix

variable {K : Type uK} {V : Type uV}
variable {Label : Type uLabel} {Observer : Type uObserver}
variable [Field K] [AddCommGroup V] [Module K V]
variable (G : AffineObserverSystem K V Label Observer)

variable {ι : Type uIndex} [Fintype ι] [DecidableEq ι]

/--
Transport coordinates from basis B to basis C of the same future-observable
row space. This is the change-of-coordinates isomorphism induced by the two
basis equivalences with the common observer-native feature code.
-/
noncomputable def coordinateTransport
    (B C : Module.Basis ι K G.futureRowSpace) :
    (ι → K) ≃ₗ[K] (ι → K) :=
  (G.coordinateEquiv B).symm.trans (G.coordinateEquiv C)

/--
Changing the coordinate basis does not change the source state represented:
the transport maps B-coordinates of a source state to its C-coordinates.
-/
theorem coordinateTransport_sourceCoordinates
    (B C : Module.Basis ι K G.futureRowSpace) (state : V) :
    G.coordinateTransport B C (G.sourceCoordinates B state) =
      G.sourceCoordinates C state := by
  change
    G.coordinateEquiv C
      ((G.coordinateEquiv B).symm
        (G.coordinateEquiv B (G.project state))) =
      G.coordinateEquiv C (G.project state)
  simp

/--
Coordinate transport conjugates the linear action matrices' underlying
linear maps. The observer-native quotient action is independent of the
chosen basis, so its two coordinate realizations commute with transport.
-/
theorem coordinateTransport_coordinateLinear
    (B C : Module.Basis ι K G.futureRowSpace)
    (action : Label) (coordinates : ι → K) :
    G.coordinateTransport B C (G.coordinateLinear B action coordinates) =
      G.coordinateLinear C action
        (G.coordinateTransport B C coordinates) := by
  change
    G.coordinateEquiv C
      ((G.coordinateEquiv B).symm
        (G.coordinateEquiv B
          (G.quotientLinear action
            ((G.coordinateEquiv B).symm coordinates)))) =
    G.coordinateEquiv C
      (G.quotientLinear action
        ((G.coordinateEquiv C).symm
          (G.coordinateEquiv C
            ((G.coordinateEquiv B).symm coordinates))))
  simp

/--
The affine offset is transported by the same change-of-coordinates map.
No extra correction term is needed: each coordinate is the evaluation of
the corresponding basis row on the source bias.
-/
theorem coordinateTransport_coordinateBias
    (B C : Module.Basis ι K G.futureRowSpace) (action : Label) :
    G.coordinateTransport B C (G.coordinateBias B action) =
      G.coordinateBias C action := by
  change
    G.coordinateEquiv C
      ((G.coordinateEquiv B).symm (G.coordinateBias B action)) =
    G.coordinateBias C action
  rw [← G.coordinateEquiv_quotientBias B action]
  simp only [LinearEquiv.symm_apply_apply]
  exact G.coordinateEquiv_quotientBias C action

/--
Every original observer decoder is invariant under coordinate transport:
reading an observer before or after changing basis yields the same result.
This holds for every coordinate vector, including vectors not currently
known to arise from a source state.
-/
theorem coordinateTransport_coordinateDecoder
    (B C : Module.Basis ι K G.futureRowSpace)
    (index : Observer) (coordinates : ι → K) :
    G.coordinateDecoder C index
        (G.coordinateTransport B C coordinates) =
      G.coordinateDecoder B index coordinates := by
  change
    G.observerDecoder index
      ((G.coordinateEquiv C).symm
        (G.coordinateEquiv C
          ((G.coordinateEquiv B).symm coordinates))) =
    G.observerDecoder index
      ((G.coordinateEquiv B).symm coordinates)
  simp

/--
The matrix-vector action commutes with basis transport. This is the
executable matrix form of conjugacy, not merely an abstract statement about
the quotient linear map.
-/
theorem coordinateTransport_matrix_mulVec
    (B C : Module.Basis ι K G.futureRowSpace)
    (action : Label) (coordinates : ι → K) :
    G.coordinateTransport B C
        (Matrix.mulVec (G.coordinateMatrix B action) coordinates) =
      Matrix.mulVec (G.coordinateMatrix C action)
        (G.coordinateTransport B C coordinates) := by
  have hB := G.coordinateMatrix_mulVec B action
    ((G.coordinateEquiv B).symm coordinates)
  have hC := G.coordinateMatrix_mulVec C action
    ((G.coordinateEquiv B).symm coordinates)
  have hB' :
      Matrix.mulVec (G.coordinateMatrix B action) coordinates =
        G.coordinateLinear B action coordinates := by
    simpa using hB
  have hC' :
      Matrix.mulVec (G.coordinateMatrix C action)
          (G.coordinateTransport B C coordinates) =
        G.coordinateLinear C action
          (G.coordinateTransport B C coordinates) := by
    simpa [coordinateTransport] using hC
  calc
    G.coordinateTransport B C
        (Matrix.mulVec (G.coordinateMatrix B action) coordinates) =
      G.coordinateTransport B C
        (G.coordinateLinear B action coordinates) := by rw [hB']
    _ = G.coordinateLinear C action
          (G.coordinateTransport B C coordinates) :=
      G.coordinateTransport_coordinateLinear B C action coordinates
    _ = Matrix.mulVec (G.coordinateMatrix C action)
          (G.coordinateTransport B C coordinates) := by rw [hC']

/--
The complete affine transition commutes with basis transport: both the
linear matrix term and affine offset transform together.
-/
theorem coordinateTransport_affineStep
    (B C : Module.Basis ι K G.futureRowSpace)
    (action : Label) (coordinates : ι → K) :
    G.coordinateTransport B C
        (Matrix.mulVec (G.coordinateMatrix B action) coordinates +
          G.coordinateBias B action) =
      Matrix.mulVec (G.coordinateMatrix C action)
          (G.coordinateTransport B C coordinates) +
        G.coordinateBias C action := by
  rw [map_add, G.coordinateTransport_matrix_mulVec,
    G.coordinateTransport_coordinateBias]

/--
Successive changes of basis compose coherently. Passing from B to C and
then C to D is exactly the direct transport from B to D.
-/
theorem coordinateTransport_trans
    (B C D : Module.Basis ι K G.futureRowSpace)
    (coordinates : ι → K) :
    G.coordinateTransport C D
        (G.coordinateTransport B C coordinates) =
      G.coordinateTransport B D coordinates := by
  change
    G.coordinateEquiv D
      ((G.coordinateEquiv C).symm
        (G.coordinateEquiv C
          ((G.coordinateEquiv B).symm coordinates))) =
    G.coordinateEquiv D
      ((G.coordinateEquiv B).symm coordinates)
  simp

/-- Transport from a basis to itself is the identity map. -/
theorem coordinateTransport_refl
    (B : Module.Basis ι K G.futureRowSpace)
    (coordinates : ι → K) :
    G.coordinateTransport B B coordinates = coordinates := by
  change
    G.coordinateEquiv B
      ((G.coordinateEquiv B).symm coordinates) = coordinates
  exact LinearEquiv.apply_symm_apply _ coordinates

/--
Transport in the reverse direction is the inverse coordinate isomorphism.
-/
theorem coordinateTransport_symm
    (B C : Module.Basis ι K G.futureRowSpace)
    (coordinates : ι → K) :
    G.coordinateTransport C B
        (G.coordinateTransport B C coordinates) = coordinates := by
  rw [G.coordinateTransport_trans B C B coordinates]
  exact G.coordinateTransport_refl B coordinates

end AffineObserverSystem
end VLMath
