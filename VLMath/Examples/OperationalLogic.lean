import VLMath.Core.OperationalLogic

namespace VLMath.Examples

open VLMath
open VLMath.Evidence

theorem noEvidenceHasNeitherStatus :
    Evidence.status Evidence.noEvidence = Evidence.Status.neither := by
  rfl

theorem conflictHasConflictStatus :
    Evidence.status Evidence.conflict = Evidence.Status.conflict := by
  rfl

theorem conflictIsNotNoEvidence :
    Evidence.conflict ≠ Evidence.noEvidence := by
  decide

theorem booleanProjectionRoundTrips (b : Bool) :
    Evidence.legacyProjection (Evidence.ofBool b) = b :=
  Evidence.legacyProjection_ofBool b

end VLMath.Examples
