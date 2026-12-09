import VLMath.Core.LegacyExecution

namespace VLMath.Examples.LegacyExecution

open VLMath.LegacyExecution

/-- A small mixed Boolean program used to exercise whole-program preservation. -/
def sampleProgram : Program :=
  [ (0, .literal true)
  , (1, .both (.literal true) (.literal false))
  , (0, .negate (.literal false))
  , (2, .either (.literal false) (.literal true))
  ]

/-- The richer machine preserves every result of the sample legacy program. -/
theorem sampleProgram_preserves_legacy_results (store : BooleanStore) :
    runEvidence sampleProgram (liftStore store) =
      liftStore (runBool sampleProgram store) :=
  runEvidence_preserves_boolean sampleProgram store

end VLMath.Examples.LegacyExecution
