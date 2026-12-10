import VLMath.Core.NondeterministicOperationalQuotient

universe u v w x y z q

namespace VLMath

namespace NondeterministicDurableBridge

/--
The default allowed-result relation when a durable request commits one
successor of a nondeterministic operational action.

The relation retains both operation admission and the selected transition.
It is a convenient specialization of DurableOperationSpec when the durable
result is the successor state itself.
-/
def admittedSuccessorResult
    {State : Type u} {Action : Type v} {View : Type w}
    (system :
      NondeterministicPartialOperationalSystem State Action View)
    (source : State) (action : Action) (successor : State) : Prop :=
  Evidence.admitsOperation (system.permission source action) = true ∧
    system.transition source action successor

/--
Every result admitted by the default bridge is a successor that is permitted
by the exact operation evidence for the source/action pair.
-/
theorem admittedSuccessorResult_spec
    {State : Type u} {Action : Type v} {View : Type w}
    (system :
      NondeterministicPartialOperationalSystem State Action View)
    (source : State) (action : Action) (successor : State)
    (allowed :
      admittedSuccessorResult system source action successor) :
    Evidence.admitsOperation (system.permission source action) = true ∧
      system.transition source action successor :=
  allowed

end NondeterministicDurableBridge

/--
A durable operation specification binds one request to an identity, a
descriptor, an allowed-result relation, a verifiable effect witness, and a
deterministic commit-receipt constructor.

The request is an immutable parameter of the phase machine. Every phase
therefore refers to the same operation identity and descriptor.
-/
structure DurableOperationSpec
    (Request : Type u)
    (Identity : Type v)
    (Descriptor : Type w)
    (Result : Type x)
    (IntentReceipt : Type y)
    (EffectReceipt : Type z)
    (CommitReceipt : Type q) where
  identity : Request → Identity
  descriptor : Request → Descriptor
  verifyIntent : Request → IntentReceipt → Prop
  allowedResult : Request → Result → Prop
  verifyEffect : Request → Result → EffectReceipt → Prop
  commitReceipt :
    Request → IntentReceipt → Result → EffectReceipt → CommitReceipt

/--
The durable lifecycle for one fixed request.

The intent receipt is present before an effect witness can be recorded.
Effect application must select a result allowed by the request specification
and provide a verified effect receipt. Commit binds that exact result and
effect receipt. Publication carries the same commit receipt unchanged.
-/
inductive DurableOperationPhase
    {Request : Type u}
    {Identity : Type v}
    {Descriptor : Type w}
    {Result : Type x}
    {IntentReceipt : Type y}
    {EffectReceipt : Type z}
    {CommitReceipt : Type q}
    (spec : DurableOperationSpec Request Identity Descriptor Result
      IntentReceipt EffectReceipt CommitReceipt)
    (request : Request) where
  | unprepared
  | intentPersisted
      (intentReceipt : IntentReceipt)
      (intentVerified : spec.verifyIntent request intentReceipt)
  | effectApplied
      (intentReceipt : IntentReceipt)
      (intentVerified : spec.verifyIntent request intentReceipt)
      (result : Result)
      (effectReceipt : EffectReceipt)
      (resultAllowed : spec.allowedResult request result)
      (effectVerified : spec.verifyEffect request result effectReceipt)
  | committed
      (intentReceipt : IntentReceipt)
      (intentVerified : spec.verifyIntent request intentReceipt)
      (result : Result)
      (effectReceipt : EffectReceipt)
      (resultAllowed : spec.allowedResult request result)
      (effectVerified : spec.verifyEffect request result effectReceipt)
      (commitReceipt : CommitReceipt)
      (receiptBound :
        commitReceipt =
          spec.commitReceipt request intentReceipt result effectReceipt)
  | published
      (intentReceipt : IntentReceipt)
      (intentVerified : spec.verifyIntent request intentReceipt)
      (result : Result)
      (effectReceipt : EffectReceipt)
      (resultAllowed : spec.allowedResult request result)
      (effectVerified : spec.verifyEffect request result effectReceipt)
      (commitReceipt : CommitReceipt)
      (receiptBound :
        commitReceipt =
          spec.commitReceipt request intentReceipt result effectReceipt)

namespace DurableOperationPhase

variable
    {Request : Type u}
    {Identity : Type v}
    {Descriptor : Type w}
    {Result : Type x}
    {IntentReceipt : Type y}
    {EffectReceipt : Type z}
    {CommitReceipt : Type q}
    {spec : DurableOperationSpec Request Identity Descriptor Result
      IntentReceipt EffectReceipt CommitReceipt}
    {request : Request}

/-- A monotone rank for the durable operation lifecycle. -/
def rank : DurableOperationPhase spec request → Nat
  | .unprepared => 0
  | .intentPersisted _ _ => 1
  | .effectApplied _ _ _ _ _ _ => 2
  | .committed _ _ _ _ _ _ _ _ => 3
  | .published _ _ _ _ _ _ _ _ => 4

end DurableOperationPhase

/--
One legal step in the receiver-owned durable operation protocol.

The four transitions encode the required ordering:
persist intent, apply an allowed effect, commit its receipt, publish the
committed result. There is no transition that applies a second effect after
the first effect witness has been recorded.
-/
inductive DurableOperationStep
    {Request : Type u}
    {Identity : Type v}
    {Descriptor : Type w}
    {Result : Type x}
    {IntentReceipt : Type y}
    {EffectReceipt : Type z}
    {CommitReceipt : Type q}
    (spec : DurableOperationSpec Request Identity Descriptor Result
      IntentReceipt EffectReceipt CommitReceipt)
    (request : Request) :
    DurableOperationPhase spec request →
      DurableOperationPhase spec request → Prop where
  | persistIntent
      (intentReceipt : IntentReceipt)
      (intentVerified : spec.verifyIntent request intentReceipt) :
      DurableOperationStep spec request
        .unprepared
        (.intentPersisted intentReceipt intentVerified)
  | applyEffect
      (intentReceipt : IntentReceipt)
      (intentVerified : spec.verifyIntent request intentReceipt)
      (result : Result)
      (effectReceipt : EffectReceipt)
      (resultAllowed : spec.allowedResult request result)
      (effectVerified : spec.verifyEffect request result effectReceipt) :
      DurableOperationStep spec request
        (.intentPersisted intentReceipt intentVerified)
        (.effectApplied intentReceipt intentVerified result effectReceipt
          resultAllowed effectVerified)
  | commit
      (intentReceipt : IntentReceipt)
      (intentVerified : spec.verifyIntent request intentReceipt)
      (result : Result)
      (effectReceipt : EffectReceipt)
      (resultAllowed : spec.allowedResult request result)
      (effectVerified : spec.verifyEffect request result effectReceipt) :
      DurableOperationStep spec request
        (.effectApplied intentReceipt intentVerified result effectReceipt
          resultAllowed effectVerified)
        (.committed intentReceipt intentVerified result effectReceipt
          resultAllowed effectVerified
          (spec.commitReceipt request intentReceipt result effectReceipt) rfl)
  | publish
      (intentReceipt : IntentReceipt)
      (intentVerified : spec.verifyIntent request intentReceipt)
      (result : Result)
      (effectReceipt : EffectReceipt)
      (resultAllowed : spec.allowedResult request result)
      (effectVerified : spec.verifyEffect request result effectReceipt) :
      DurableOperationStep spec request
        (.committed intentReceipt intentVerified result effectReceipt
          resultAllowed effectVerified
          (spec.commitReceipt request intentReceipt result effectReceipt) rfl)
        (.published intentReceipt intentVerified result effectReceipt
          resultAllowed effectVerified
          (spec.commitReceipt request intentReceipt result effectReceipt) rfl)

/--
Every legal durable operation step strictly advances the lifecycle rank.

This excludes transitions that silently return a committed or published
operation to a pre-effect phase.
-/
theorem durableOperationStep_rank_increases
    {Request : Type u}
    {Identity : Type v}
    {Descriptor : Type w}
    {Result : Type x}
    {IntentReceipt : Type y}
    {EffectReceipt : Type z}
    {CommitReceipt : Type q}
    (spec : DurableOperationSpec Request Identity Descriptor Result
      IntentReceipt EffectReceipt CommitReceipt)
    (request : Request)
    {before after : DurableOperationPhase spec request}
    (step : DurableOperationStep spec request before after) :
    before.rank < after.rank := by
  cases step <;> simp [DurableOperationPhase.rank]

/--
A recovered committed operation. Identity and descriptor are taken from the
original immutable request; the result, effect receipt, and commit receipt
are taken from the durable committed phase.
-/
structure RecoveredDurableOperation
    (spec : DurableOperationSpec Request Identity Descriptor Result
      IntentReceipt EffectReceipt CommitReceipt)
    (request : Request) where
  operationId : Identity
  descriptor : Descriptor
  result : Result
  effectReceipt : EffectReceipt
  commitReceipt : CommitReceipt

namespace DurableOperationPhase

variable
    {Request : Type u}
    {Identity : Type v}
    {Descriptor : Type w}
    {Result : Type x}
    {IntentReceipt : Type y}
    {EffectReceipt : Type z}
    {CommitReceipt : Type q}
    {spec : DurableOperationSpec Request Identity Descriptor Result
      IntentReceipt EffectReceipt CommitReceipt}
    {request : Request}

/--
Recovery exposes a result only after its commit receipt exists.

The committed and published cases return the same operation identity,
descriptor, result, effect receipt, and commit receipt. An intent-only or
effect-applied-but-uncommitted phase does not publish a recoverable result.
-/
def recover :
    DurableOperationPhase spec request →
      Option (RecoveredDurableOperation spec request)
  | DurableOperationPhase.unprepared => none
  | DurableOperationPhase.intentPersisted _ _ => none
  | DurableOperationPhase.effectApplied _ _ _ _ _ _ => none
  | DurableOperationPhase.committed _ _ result effectReceipt _ _ commitReceipt _ =>
      some {
        operationId := spec.identity request
        descriptor := spec.descriptor request
        result := result
        effectReceipt := effectReceipt
        commitReceipt := commitReceipt
      }
  | DurableOperationPhase.published _ _ result effectReceipt _ _ commitReceipt _ =>
      some {
        operationId := spec.identity request
        descriptor := spec.descriptor request
        result := result
        effectReceipt := effectReceipt
        commitReceipt := commitReceipt
      }

/--
Publishing a committed operation advances it once. Calling the publication
operation on an already-published phase returns that same phase, making
publication idempotent without reapplying the effect.
-/
def publish :
    DurableOperationPhase spec request →
      Option (DurableOperationPhase spec request)
  | DurableOperationPhase.committed intentReceipt intentVerified result effectReceipt
      resultAllowed effectVerified commitReceipt receiptBound =>
      some (DurableOperationPhase.published intentReceipt intentVerified result effectReceipt
        resultAllowed effectVerified commitReceipt receiptBound)
  | DurableOperationPhase.published intentReceipt intentVerified result effectReceipt
      resultAllowed effectVerified commitReceipt receiptBound =>
      some (DurableOperationPhase.published intentReceipt intentVerified result effectReceipt
        resultAllowed effectVerified commitReceipt receiptBound)
  | _ => none

/-- A committed phase is recoverable with its exact chosen result and receipt. -/
theorem recover_committed
    (intentReceipt : IntentReceipt)
    (intentVerified : spec.verifyIntent request intentReceipt)
    (result : Result)
    (effectReceipt : EffectReceipt)
    (resultAllowed : spec.allowedResult request result)
    (effectVerified : spec.verifyEffect request result effectReceipt)
    (commitReceipt : CommitReceipt)
    (receiptBound :
      commitReceipt =
        spec.commitReceipt request intentReceipt result effectReceipt) :
    recover (DurableOperationPhase.committed intentReceipt intentVerified result effectReceipt
      resultAllowed effectVerified commitReceipt receiptBound) =
    some {
      operationId := spec.identity request
      descriptor := spec.descriptor request
      result := result
      effectReceipt := effectReceipt
      commitReceipt := commitReceipt
    } := rfl

/-- Publication does not change the operation result or its commit receipt. -/
theorem recover_published_eq_committed
    (intentReceipt : IntentReceipt)
    (intentVerified : spec.verifyIntent request intentReceipt)
    (result : Result)
    (effectReceipt : EffectReceipt)
    (resultAllowed : spec.allowedResult request result)
    (effectVerified : spec.verifyEffect request result effectReceipt)
    (commitReceipt : CommitReceipt)
    (receiptBound :
      commitReceipt =
        spec.commitReceipt request intentReceipt result effectReceipt) :
    recover (DurableOperationPhase.published intentReceipt intentVerified result effectReceipt
      resultAllowed effectVerified commitReceipt receiptBound) =
    recover (DurableOperationPhase.committed intentReceipt intentVerified result effectReceipt
      resultAllowed effectVerified commitReceipt receiptBound) := rfl

/-- Publishing an already-published phase is an idempotent replay. -/
theorem publish_published_idempotent
    (intentReceipt : IntentReceipt)
    (intentVerified : spec.verifyIntent request intentReceipt)
    (result : Result)
    (effectReceipt : EffectReceipt)
    (resultAllowed : spec.allowedResult request result)
    (effectVerified : spec.verifyEffect request result effectReceipt)
    (commitReceipt : CommitReceipt)
    (receiptBound :
      commitReceipt =
        spec.commitReceipt request intentReceipt result effectReceipt) :
    publish (DurableOperationPhase.published intentReceipt intentVerified result effectReceipt
      resultAllowed effectVerified commitReceipt receiptBound) =
    some (DurableOperationPhase.published intentReceipt intentVerified result effectReceipt
      resultAllowed effectVerified commitReceipt receiptBound) := rfl

/--
An effect-applied but uncommitted phase does not expose a recoverable result.
The effect witness is not treated as a commit receipt.
-/
theorem recover_effectApplied_is_none
    (intentReceipt : IntentReceipt)
    (intentVerified : spec.verifyIntent request intentReceipt)
    (result : Result)
    (effectReceipt : EffectReceipt)
    (resultAllowed : spec.allowedResult request result)
    (effectVerified : spec.verifyEffect request result effectReceipt) :
    recover (DurableOperationPhase.effectApplied intentReceipt intentVerified result effectReceipt
      resultAllowed effectVerified) = none := rfl

/-- An intent-only phase does not expose a recoverable result. -/
theorem recover_intentPersisted_is_none
    (intentReceipt : IntentReceipt)
    (intentVerified : spec.verifyIntent request intentReceipt) :
    recover (DurableOperationPhase.intentPersisted intentReceipt intentVerified) = none := rfl

end DurableOperationPhase

/--
Two requests may reuse one idempotency identity only when their descriptors
agree. A different descriptor under the same identity is a conflict, not a
second interpretation of the old operation.
-/
structure DurableRequest
    (Identity : Type v) (Descriptor : Type w) (Payload : Type u) where
  identity : Identity
  descriptor : Descriptor
  payload : Payload

namespace DurableRequest

variable {Identity : Type v} {Descriptor : Type w} {Payload : Type u}

/-- Descriptor compatibility required for an idempotency-key reuse. -/
def compatible
    (left right : DurableRequest Identity Descriptor Payload) : Prop :=
  left.identity ≠ right.identity ∨ left.descriptor = right.descriptor

/-- Equal identities and compatible requests force equal descriptors. -/
theorem descriptor_eq_of_same_identity_and_compatible
    (left right : DurableRequest Identity Descriptor Payload)
    (sameIdentity : left.identity = right.identity)
    (compatible : left.compatible right) :
    left.descriptor = right.descriptor := by
  rcases compatible with differentIdentity | sameDescriptor
  · exact False.elim (differentIdentity sameIdentity)
  · exact sameDescriptor

end DurableRequest

end VLMath
