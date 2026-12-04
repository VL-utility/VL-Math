import VLMath.Examples.AffineObserver
import VLMath.Core.AffineObserverSubspace

namespace VLMath.Examples

open VLMath

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The canonical future row space is pullback-stable by construction. -/
theorem hiddenCopy_futureRows_pullbackStable :
    hiddenCopySystem.RowPullbackStable hiddenCopySystem.futureRowSpace := by
  intro action row hrow
  exact hiddenCopySystem.covectorPullback_mem_futureRowSpace action hrow

/-- The full dual space is stable under every source pullback. -/
theorem hiddenCopy_fullDual_pullbackStable :
    hiddenCopySystem.RowPullbackStable
      (⊤ : Submodule F2 (TwoBitState →ₗ[F2] F2)) := by
  intro action row hrow
  exact Submodule.mem_top

/--
The full-dual observer code refines the canonical future-observer code:
equality on every linear covector implies equality on all finite-future rows.
-/
theorem hiddenCopy_fullDual_refines_futureCode
    (left right : TwoBitState)
    (hEqual :
      hiddenCopySystem.rowCodeProjection
        (⊤ : Submodule F2 (TwoBitState →ₗ[F2] F2)) left =
      hiddenCopySystem.rowCodeProjection
        (⊤ : Submodule F2 (TwoBitState →ₗ[F2] F2)) right) :
    hiddenCopySystem.project left = hiddenCopySystem.project right := by
  have hRestricted :=
    hiddenCopySystem.rowCodeProjection_eq_of_larger_eq
      (W₁ := hiddenCopySystem.futureRowSpace)
      (W₂ := (⊤ : Submodule F2 (TwoBitState →ₗ[F2] F2)))
      le_top left right hEqual
  simpa [hiddenCopySystem.rowCodeProjection_future] using hRestricted

/--
Restriction from all covectors to the canonical future row space commutes
with the full affine feature transition, including its bias.
-/
theorem hiddenCopy_fullDual_affineRestriction_commutes
    (action : Unit)
    (code : hiddenCopySystem.RowCode
      (⊤ : Submodule F2 (TwoBitState →ₗ[F2] F2))) :
    hiddenCopySystem.rowCodeRestriction (le_top :
        hiddenCopySystem.futureRowSpace ≤
          (⊤ : Submodule F2 (TwoBitState →ₗ[F2] F2)))
        (hiddenCopySystem.rowCodeAffineAction
          (⊤ : Submodule F2 (TwoBitState →ₗ[F2] F2))
          hiddenCopy_fullDual_pullbackStable action code) =
      hiddenCopySystem.rowCodeAffineAction
        hiddenCopySystem.futureRowSpace
        hiddenCopy_futureRows_pullbackStable action
        (hiddenCopySystem.rowCodeRestriction (le_top :
          hiddenCopySystem.futureRowSpace ≤
            (⊤ : Submodule F2 (TwoBitState →ₗ[F2] F2))) code) :=
  hiddenCopySystem.rowCodeRestriction_affine_commutes
    le_top hiddenCopy_futureRows_pullbackStable
    hiddenCopy_fullDual_pullbackStable action code

end VLMath.Examples
