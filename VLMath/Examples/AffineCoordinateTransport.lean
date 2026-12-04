import VLMath.Examples.AffineObserver
import VLMath.Core.AffineCoordinateTransport

namespace VLMath.Examples

open VLMath

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/--
For the hidden-coordinate-copy affine system, any two finite bases of its
future-observable row space assign equal coordinates to exactly the same
source-state pairs. The coordinate representation changes, not the
future-observation quotient.
-/
theorem hiddenCopy_basisChange_preserves_futureQuotient
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B C : Module.Basis ι F2 hiddenCopySystem.futureRowSpace)
    (left right : TwoBitState) :
    hiddenCopySystem.sourceCoordinates B left =
        hiddenCopySystem.sourceCoordinates B right ↔
      hiddenCopySystem.sourceCoordinates C left =
        hiddenCopySystem.sourceCoordinates C right := by
  rw [hiddenCopySystem.sourceCoordinates_eq_iff_futureIndistinguishable,
    hiddenCopySystem.sourceCoordinates_eq_iff_futureIndistinguishable]

/--
The hidden-copy source transition has the same operational content in every
basis: changing coordinates commutes with the matrix transition.
-/
theorem hiddenCopy_basisChange_commutes_with_action
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B C : Module.Basis ι F2 hiddenCopySystem.futureRowSpace)
    (coordinates : ι → F2) :
    hiddenCopySystem.coordinateTransport B C
        (Matrix.mulVec (hiddenCopySystem.coordinateMatrix B ())
          coordinates) =
      Matrix.mulVec (hiddenCopySystem.coordinateMatrix C ())
        (hiddenCopySystem.coordinateTransport B C coordinates) :=
  hiddenCopySystem.coordinateTransport_matrix_mulVec B C () coordinates

end VLMath.Examples
