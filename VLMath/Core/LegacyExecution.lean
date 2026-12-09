import VLMath.Core.OperationalLogic

namespace VLMath

namespace LegacyExecution

/--
Expressions in the classical Boolean instruction fragment.

The expression language is intentionally small: it is a concrete executable
fragment on which the richer evidence semantics can be shown to agree exactly
with ordinary Boolean evaluation.
-/
inductive Expression where
  | literal : Bool → Expression
  | negate : Expression → Expression
  | both : Expression → Expression → Expression
  | either : Expression → Expression → Expression
  deriving DecidableEq, Repr

/-- Ordinary Boolean evaluation. -/
def evalBool : Expression → Bool
  | .literal value => value
  | .negate inner => !(evalBool inner)
  | .both left right => evalBool left && evalBool right
  | .either left right => evalBool left || evalBool right

/-- Evaluation of the same syntax in the richer evidence algebra. -/
def evalEvidence : Expression → Evidence
  | .literal value => Evidence.ofBool value
  | .negate inner => Evidence.complement (evalEvidence inner)
  | .both left right =>
      Evidence.conjunction (evalEvidence left) (evalEvidence right)
  | .either left right =>
      Evidence.disjunction (evalEvidence left) (evalEvidence right)

/--
The richer evaluator agrees exactly with the Boolean evaluator on every
classical expression. This is an execution-level conservative-extension
lemma for the expression language, not merely a truth-table correspondence.
-/
theorem evalEvidence_preserves_boolean (expression : Expression) :
    evalEvidence expression = Evidence.ofBool (evalBool expression) := by
  induction expression with
  | literal value =>
      rfl
  | negate inner ih =>
      simp [evalEvidence, evalBool, ih, Evidence.complement_ofBool]
  | both left right ihLeft ihRight =>
      simp [evalEvidence, evalBool, ihLeft, ihRight,
        Evidence.conjunction_ofBool]
  | either left right ihLeft ihRight =>
      simp [evalEvidence, evalBool, ihLeft, ihRight,
        Evidence.disjunction_ofBool]

abbrev BooleanStore := Nat → Bool
abbrev EvidenceStore := Nat → Evidence

/-- Lift a classical store into the embedded Boolean part of an evidence store. -/
def liftStore (store : BooleanStore) : EvidenceStore :=
  fun address => Evidence.ofBool (store address)

/-- Write the value of an expression into a classical store. -/
def writeBool (store : BooleanStore) (address : Nat)
    (expression : Expression) : BooleanStore :=
  fun cell => if cell = address then evalBool expression else store cell

/-- Execute the same write in an evidence store. -/
def writeEvidence (store : EvidenceStore) (address : Nat)
    (expression : Expression) : EvidenceStore :=
  fun cell => if cell = address then evalEvidence expression else store cell

/--
A single classical write commutes with lifting the store into the evidence
machine.
-/
theorem writeEvidence_preserves_boolean
    (store : BooleanStore) (address : Nat) (expression : Expression) :
    writeEvidence (liftStore store) address expression =
      liftStore (writeBool store address expression) := by
  funext cell
  by_cases h : cell = address
  · subst cell
    simp [writeEvidence, liftStore, writeBool,
      evalEvidence_preserves_boolean]
  · simp [writeEvidence, liftStore, writeBool, h]

abbrev Program := List (Nat × Expression)

/-- Run a finite classical program, writing each expression to its target cell. -/
def runBool : Program → BooleanStore → BooleanStore
  | [], store => store
  | (address, expression) :: rest, store =>
      runBool rest (writeBool store address expression)

/-- Run the same finite instruction sequence in the evidence machine. -/
def runEvidence : Program → EvidenceStore → EvidenceStore
  | [], store => store
  | (address, expression) :: rest, store =>
      runEvidence rest (writeEvidence store address expression)

/--
Whole-program observational compatibility for the classical fragment:
running a finite Boolean program in the richer machine produces exactly the
lift of the original Boolean result at every address.
-/
theorem runEvidence_preserves_boolean
    (program : Program) (store : BooleanStore) :
    runEvidence program (liftStore store) =
      liftStore (runBool program store) := by
  induction program generalizing store with
  | nil =>
      rfl
  | cons instruction rest ih =>
      rcases instruction with ⟨address, expression⟩
      change runEvidence rest
          (writeEvidence (liftStore store) address expression) =
        liftStore (runBool rest (writeBool store address expression))
      rw [writeEvidence_preserves_boolean]
      exact ih _

end LegacyExecution

end VLMath
