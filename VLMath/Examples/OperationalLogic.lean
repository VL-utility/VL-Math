import VLMath.Core.OperationalLogic

namespace VLMath.Examples

open VLMath
open VLMath.Evidence

theorem noEvidenceDefers :
    Evidence.admission Evidence.noEvidence = Evidence.AdmissionDisposition.defer := by
  rfl

theorem conflictingEvidenceDefers :
    Evidence.admission Evidence.conflict = Evidence.AdmissionDisposition.defer := by
  rfl

theorem conflictIsNotNoEvidence :
    Evidence.conflict ≠ Evidence.noEvidence := by
  decide

theorem booleanProjectionRoundTrips (b : Bool) :
    Evidence.legacyProjection (Evidence.ofBool b) = b :=
  Evidence.legacyProjection_ofBool b

end VLMath.Examples
