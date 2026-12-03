import VLMath.Core.BinaryAffineCertificate

namespace VLMath.Examples.BinaryAffineCertificate

open VLMath.BinaryAffineCertificate

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A single row observing the first coordinate of a two-bit source. -/
def firstRow : Fin 2 → F2 :=
  fun coordinate => if coordinate = 0 then 1 else 0

/-- Identity transition, no bias, and the first-coordinate observer. -/
def identitySource : Source 2 Unit Unit where
  transition := fun _ => 1
  bias := fun _ => 0
  observerRows := fun _ => firstRow

/--
A one-coordinate certificate for the identity source. Its right inverse is
the first source coordinate; the induced operator and observer decoder are
both the one-dimensional identity.
-/
def identityPacket : Packet 2 Unit Unit identitySource where
  rank := 1
  basisRows := fun _ => firstRow
  rightInverse := fun row _ => firstRow row
  quotientMatrices := fun _ => 1
  quotientBias := fun _ _ => 0
  observerDecoder := fun _ _ => 1
  futureWitnesses := fun _ => [([], (), 1)]

/-- The exact certificate is accepted by the executable checker. -/
theorem identityPacket_accepted :
    verify identitySource identityPacket = true := by
  decide

/-- A certificate with a corrupt induced operator is rejected. -/
def corruptOperatorPacket : Packet 2 Unit Unit identitySource :=
  { identityPacket with quotientMatrices := fun _ => 0 }

theorem corruptOperatorPacket_rejected :
    verify identitySource corruptOperatorPacket = false := by
  decide

/-- A certificate with a corrupt original-observer decoder is rejected. -/
def corruptDecoderPacket : Packet 2 Unit Unit identitySource :=
  { identityPacket with observerDecoder := fun _ _ => 0 }

theorem corruptDecoderPacket_rejected :
    verify identitySource corruptDecoderPacket = false := by
  decide

/--
The accepted packet also satisfies the source/quotient transition theorem.
This exercises the checker-to-correctness bridge on a concrete packet.
-/
theorem identityPacket_transition (state : Fin 2 → F2) :
    project identityPacket (sourceStep identitySource () state) =
      quotientStep identityPacket () (project identityPacket state) :=
  project_sourceStep identitySource identityPacket
    (verify_sound identitySource identityPacket identityPacket_accepted) () state

end VLMath.Examples.BinaryAffineCertificate
