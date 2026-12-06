import Mathlib.Data.Nat.Basic

namespace VLMath

/-- Strength of the validator used to identify a source revision. -/
inductive RevisionStrength where
  | strong
  | weak
  | unknown
  deriving DecidableEq, Repr

/-- A source-revision pin carried by an observation or restored session. -/
structure RevisionPin (Source Revision : Type) where
  source : Source
  revision : Revision
  strength : RevisionStrength

namespace RevisionPin

/--
A retained observation can be reused under a current pin only when its
source, revision, and validator strength still match. Strong pins permit
reuse; weak pins require explicit opt-in; unknown pins never permit reuse.
This is a reuse rule, not a statement about remote-source authenticity.
-/
def reusableUnder
    {Source Revision : Type}
    (recorded current : RevisionPin Source Revision)
    (allowWeak : Bool) : Prop :=
  recorded.source = current.source ∧
    recorded.revision = current.revision ∧
    recorded.strength = current.strength ∧
    (match current.strength with
      | .strong => True
      | .weak => allowWeak = true
      | .unknown => False)

/-- A successful reuse preserves the source identity. -/
theorem reusableUnder_same_source
    {Source Revision : Type}
    (recorded current : RevisionPin Source Revision)
    (allowWeak : Bool)
    (h : recorded.reusableUnder current allowWeak) :
    recorded.source = current.source :=
  h.1

/-- A successful reuse preserves the pinned revision identity. -/
theorem reusableUnder_same_revision
    {Source Revision : Type}
    (recorded current : RevisionPin Source Revision)
    (allowWeak : Bool)
    (h : recorded.reusableUnder current allowWeak) :
    recorded.revision = current.revision :=
  h.2.1

/-- Weak revision pins cannot authorize reuse without explicit opt-in. -/
theorem weak_reuse_requires_opt_in
    {Source Revision : Type}
    (recorded : RevisionPin Source Revision)
    (source : Source) (revision : Revision)
    (allowWeak : Bool)
    (h : recorded.reusableUnder ⟨source, revision, .weak⟩ allowWeak) :
    allowWeak = true := by
  exact h.2.2.2

/-- An unknown revision validator can never authorize observation reuse. -/
theorem unknown_revision_never_reusable
    {Source Revision : Type}
    (recorded : RevisionPin Source Revision)
    (source : Source) (revision : Revision)
    (allowWeak : Bool) :
    ¬ recorded.reusableUnder ⟨source, revision, .unknown⟩ allowWeak := by
  intro h
  exact h.2.2.2

/-- Matching strong revision pins authorize reuse without a weak-pin override. -/
theorem matching_strong_pin_reusable
    {Source Revision : Type}
    (source : Source) (revision : Revision) :
    (⟨source, revision, .strong⟩ : RevisionPin Source Revision).reusableUnder
      ⟨source, revision, .strong⟩ false := by
  exact ⟨rfl, rfl, rfl, trivial⟩

end RevisionPin

/-- Evidence scope distinguishes a verified partial range from a complete object. -/
inductive EvidenceScope where
  | verifiedRange
  | completeObject
  deriving DecidableEq, Repr

namespace EvidenceScope

/--
A scope covers a requested scope when the recorded evidence is at least as
strong as the requested claim. A complete object can support range claims;
a verified range cannot establish completeness of the whole object.
-/
def covers : EvidenceScope → EvidenceScope → Prop
  | .verifiedRange, .verifiedRange => True
  | .verifiedRange, .completeObject => False
  | .completeObject, _ => True

/-- Complete-object evidence can support a verified-range claim. -/
theorem completeObject_covers_verifiedRange :
    covers .completeObject .verifiedRange := by
  trivial

/-- A verified range alone cannot establish complete-object coverage. -/
theorem verifiedRange_does_not_cover_completeObject :
    ¬ covers .verifiedRange .completeObject := by
  simp [covers]

/-- Every evidence scope covers itself. -/
theorem covers_refl (scope : EvidenceScope) :
    covers scope scope := by
  cases scope <;> trivial

/-- Scope coverage is transitive: downstream claims cannot exceed the original evidence. -/
theorem covers_trans
    (recorded intermediate requested : EvidenceScope)
    (hRecorded : covers recorded intermediate)
    (hRequested : covers intermediate requested) :
    covers recorded requested := by
  cases recorded <;> cases intermediate <;> cases requested <;>
    simp_all [covers]

end EvidenceScope

/-- Resource consumption recorded by an observation or realization. -/
structure ResourceVector where
  bytesRead : Nat
  requests : Nat
  memoryBytes : Nat
  verificationOps : Nat
  deriving DecidableEq, Repr

namespace ResourceVector

/-- Componentwise resource-budget order. -/
def le (left right : ResourceVector) : Prop :=
  left.bytesRead ≤ right.bytesRead ∧
    left.requests ≤ right.requests ∧
    left.memoryBytes ≤ right.memoryBytes ∧
    left.verificationOps ≤ right.verificationOps

/-- A measured resource vector is within an admitted budget. -/
def within (used budget : ResourceVector) : Prop :=
  ResourceVector.le used budget

/--
Reducing consumption in every resource coordinate preserves compliance
with an already satisfied budget.
-/
theorem within_of_le
    (smaller used budget : ResourceVector)
    (hSmaller : ResourceVector.le smaller used)
    (hWithin : ResourceVector.within used budget) :
    ResourceVector.within smaller budget :=
  ⟨Nat.le_trans hSmaller.1 hWithin.1,
    Nat.le_trans hSmaller.2.1 hWithin.2.1,
    Nat.le_trans hSmaller.2.2.1 hWithin.2.2.1,
    Nat.le_trans hSmaller.2.2.2 hWithin.2.2.2⟩

end ResourceVector

/--
A revision-bound observation receipt. The digest identifies the observed
payload; the range and scope describe exactly what that payload represents.
The receipt itself does not assert that a parser or semantic interpretation
is correct.
-/
structure ObservationReceipt (Source Revision : Type) where
  pin : RevisionPin Source Revision
  rangeStart : Nat
  rangeLength : Nat
  contentDigest : String
  scope : EvidenceScope
  resources : ResourceVector

namespace ObservationReceipt

/-- A receipt can support only claims covered by its recorded evidence scope. -/
def supportsScope
    {Source Revision : Type}
    (receipt : ObservationReceipt Source Revision)
    (requested : EvidenceScope) : Prop :=
  EvidenceScope.covers receipt.scope requested

/-- Receipt scope can support a downstream scope exactly when it covers it. -/
theorem supportsScope_iff
    {Source Revision : Type}
    (receipt : ObservationReceipt Source Revision)
    (requested : EvidenceScope) :
    receipt.supportsScope requested ↔ EvidenceScope.covers receipt.scope requested :=
  Iff.rfl

/-- Reuse is governed by the receipt's original source pin. -/
def reusableUnder
    {Source Revision : Type}
    (receipt : ObservationReceipt Source Revision)
    (current : RevisionPin Source Revision)
    (allowWeak : Bool) : Prop :=
  receipt.pin.reusableUnder current allowWeak

/-- A reusable receipt necessarily belongs to the same source. -/
theorem reusableUnder_same_source
    {Source Revision : Type}
    (receipt : ObservationReceipt Source Revision)
    (current : RevisionPin Source Revision)
    (allowWeak : Bool)
    (h : receipt.reusableUnder current allowWeak) :
    receipt.pin.source = current.source :=
  h.1

/-- A reusable receipt necessarily belongs to the same source revision. -/
theorem reusableUnder_same_revision
    {Source Revision : Type}
    (receipt : ObservationReceipt Source Revision)
    (current : RevisionPin Source Revision)
    (allowWeak : Bool)
    (h : receipt.reusableUnder current allowWeak) :
    receipt.pin.revision = current.revision :=
  h.2.1

end ObservationReceipt

/-- The lifecycle states supported by FileVisor's pure-operation ledger. -/
inductive PureOperationState where
  | prepared (operationId inputDigest : String)
  | committed (operationId inputDigest resultDigest : String)
  | published (operationId inputDigest resultDigest : String)
  deriving DecidableEq, Repr

/--
Commit a deterministic operation result. Repeating a commit with the same
result digest is idempotent; assigning a different result to a committed or
published operation is rejected.
-/
def commitPureOperation :
    PureOperationState → String → Option PureOperationState
  | .prepared operationId inputDigest, resultDigest =>
      some (.committed operationId inputDigest resultDigest)
  | .committed operationId inputDigest existingDigest, resultDigest =>
      if existingDigest = resultDigest then
        some (.committed operationId inputDigest existingDigest)
      else
        none
  | .published operationId inputDigest existingDigest, resultDigest =>
      if existingDigest = resultDigest then
        some (.published operationId inputDigest existingDigest)
      else
        none

/--
Publish a committed pure result. Prepared operations cannot be published;
repeating publication of an already published result is idempotent.
-/
def publishPureOperation : PureOperationState → Option PureOperationState
  | .prepared _ _ => none
  | .committed operationId inputDigest resultDigest =>
      some (.published operationId inputDigest resultDigest)
  | .published operationId inputDigest resultDigest =>
      some (.published operationId inputDigest resultDigest)

/-- A prepared pure operation can be committed with a result. -/
theorem prepared_operation_can_commit
    (operationId inputDigest resultDigest : String) :
    commitPureOperation
      (.prepared operationId inputDigest) resultDigest =
        some (.committed operationId inputDigest resultDigest) := by
  rfl

/-- Recommitting the same result to a committed operation is idempotent. -/
theorem committed_operation_recommit_same_result
    (operationId inputDigest resultDigest : String) :
    commitPureOperation
      (.committed operationId inputDigest resultDigest) resultDigest =
        some (.committed operationId inputDigest resultDigest) := by
  simp [commitPureOperation]

/-- A conflicting result cannot overwrite a committed result. -/
theorem committed_operation_rejects_conflicting_result
    (operationId inputDigest existingDigest newDigest : String)
    (hDifferent : existingDigest ≠ newDigest) :
    commitPureOperation
      (.committed operationId inputDigest existingDigest) newDigest = none := by
  simp [commitPureOperation, hDifferent]

/-- A committed result can be published. -/
theorem committed_operation_can_publish
    (operationId inputDigest resultDigest : String) :
    publishPureOperation
      (.committed operationId inputDigest resultDigest) =
        some (.published operationId inputDigest resultDigest) := by
  rfl

/-- A prepared operation cannot be published before its result is committed. -/
theorem prepared_operation_cannot_publish
    (operationId inputDigest : String) :
    publishPureOperation (.prepared operationId inputDigest) = none := by
  rfl

/-- Repeating publication does not change an already published result. -/
theorem published_operation_republish_is_idempotent
    (operationId inputDigest resultDigest : String) :
    publishPureOperation
      (.published operationId inputDigest resultDigest) =
        some (.published operationId inputDigest resultDigest) := by
  rfl

end VLMath
