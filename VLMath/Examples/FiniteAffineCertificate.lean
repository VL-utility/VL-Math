import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import VLMath.Core.FiniteAffineCertificate

namespace VLMath.Examples.FiniteAffineCertificate

open VLMath.FiniteAffineCertificate

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

abbrev F3 := ZMod 3

/-- A two-dimensional shear over F_3; the observer initially sees only x₀. -/
def shearSource : Source (K := F3) 2 Unit Unit where
  transition := fun _ i j =>
    if i = 0 then 1 else if j = 1 then 1 else 0
  bias := fun _ _ => 0
  observerRows := fun _ coordinate => if coordinate = 0 then 1 else 0

/--
The future-observable basis is (e₀,e₁). The second row is witnessed by
(e₀ pulled back once) - e₀, so its witness really uses a non-binary scalar.
-/
def shearPacket : Packet (K := F3) 2 Unit Unit shearSource where
  rank := 2
  basisRows := fun i coordinate =>
    if i = 0 then (if coordinate = 0 then 1 else 0)
    else (if coordinate = 1 then 1 else 0)
  rightInverse := fun row column => if row = column then 1 else 0
  quotientMatrices := fun _ i j =>
    if i = 0 then 1 else if j = 1 then 1 else 0
  quotientBias := fun _ _ => 0
  observerDecoder := fun _ i => if i = 0 then 1 else 0
  futureWitnesses := fun i =>
    if i = 0 then [([], (), 1)]
    else [([()], (), 1), ([], (), -1)]

/-- The field-generic executable checker accepts the F_3 packet. -/
theorem shearPacket_accepted :
    verify shearSource shearPacket = true := by
  decide

/-- The accepted F_3 packet spans exactly the full future-observable row space. -/
theorem shearPacket_rows_exact :
    packetRowSpace shearPacket = futureRowSpace shearSource :=
  packetRowSpace_eq_futureRowSpace shearSource shearPacket
    (verify_sound shearSource shearPacket shearPacket_accepted)

/-- Coordinate equality is exactly equality of all finite-future observations. -/
theorem shearPacket_execution_exact (left right : Fin 2 → F3) :
    project shearPacket left = project shearPacket right ↔
      ∀ word : List Unit, ∀ observer : Unit,
        observe shearSource observer (wordState shearSource word left) =
          observe shearSource observer (wordState shearSource word right) :=
  (project_eq_iff_futureIndistinguishable shearSource shearPacket
    (verify_sound shearSource shearPacket shearPacket_accepted) left right).trans
    (futureIndistinguishable_iff_futureObserverOutputs shearSource left right)

/-- The F_3 quotient transition is the exact projection of the source action. -/
theorem shearPacket_transition_exact (state : Fin 2 → F3) :
    project shearPacket (sourceStep shearSource () state) =
      quotientStep shearPacket () (project shearPacket state) :=
  project_sourceStep shearSource shearPacket
    (verify_sound shearSource shearPacket shearPacket_accepted) () state

end VLMath.Examples.FiniteAffineCertificate
