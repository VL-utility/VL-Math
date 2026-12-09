import Mathlib

namespace VLMath

/--
A proposition represented by independent positive and negative evidence.

Unlike a Boolean, an Evidence value can record neither side or both sides.
The Boolean fragment is embedded by ofBool below.
-/
structure Evidence where
  supports : Bool
  refutes : Bool
  deriving DecidableEq, Repr

namespace Evidence

/-- No evidence for either side. -/
def noEvidence : Evidence := ⟨false, false⟩

/-- Both positive and negative evidence are present. -/
def conflict : Evidence := ⟨true, true⟩

/-- Embed classical Boolean truth without changing its two classical cases. -/
def ofBool (b : Bool) : Evidence := ⟨b, !b⟩

/-- The four possible combinations of support and refutation. -/
inductive Status where
  | neither
  | supportOnly
  | refutationOnly
  | conflict
  deriving DecidableEq, Repr

/-- Classify the evidence pair without collapsing absence and conflict. -/
def status (e : Evidence) : Status :=
  if e.supports && e.refutes then .conflict
  else if e.supports then .supportOnly
  else if e.refutes then .refutationOnly
  else .neither

/-- Negation exchanges support and refutation. -/
def complement (e : Evidence) : Evidence := ⟨e.refutes, e.supports⟩

/-- Conjunction in the truth ordering. -/
def conjunction (a b : Evidence) : Evidence :=
  ⟨a.supports && b.supports, a.refutes || b.refutes⟩

/-- Disjunction in the truth ordering. -/
def disjunction (a b : Evidence) : Evidence :=
  ⟨a.supports || b.supports, a.refutes && b.refutes⟩

/-- Join in the information ordering: retain all evidence from either source. -/
def knowledgeJoin (a b : Evidence) : Evidence :=
  ⟨a.supports || b.supports, a.refutes || b.refutes⟩

/-- Meet in the information ordering: retain only evidence common to both. -/
def knowledgeMeet (a b : Evidence) : Evidence :=
  ⟨a.supports && b.supports, a.refutes && b.refutes⟩

/--
An explicit lossy truth projection for legacy Boolean-only interfaces.
It is not an authorization decision: only the proposition's positive truth
view is projected, with every non-classical evidence state mapped to false.
-/ 
def legacyProjection (e : Evidence) : Bool :=
  e.supports && !e.refutes

/-- The Boolean embedding commutes with negation. -/
theorem complement_ofBool (b : Bool) :
    complement (ofBool b) = ofBool (!b) := by
  cases b <;> rfl

/-- The Boolean embedding commutes with conjunction. -/
theorem conjunction_ofBool (a b : Bool) :
    conjunction (ofBool a) (ofBool b) = ofBool (a && b) := by
  cases a <;> cases b <;> rfl

/-- The Boolean embedding commutes with disjunction. -/
theorem disjunction_ofBool (a b : Bool) :
    disjunction (ofBool a) (ofBool b) = ofBool (a || b) := by
  cases a <;> cases b <;> rfl

/-- The conservative legacy projection is exactly the original Boolean. -/
theorem legacyProjection_ofBool (b : Bool) :
    legacyProjection (ofBool b) = b := by
  cases b <;> rfl

/-- The classical embedding is injective. -/
theorem ofBool_injective : Function.Injective ofBool := by
  intro a b h
  have hs : (ofBool a).supports = (ofBool b).supports :=
    congrArg Evidence.supports h
  simpa [ofBool] using hs

/-- Accumulating evidence is commutative. -/
theorem knowledgeJoin_comm (a b : Evidence) :
    knowledgeJoin a b = knowledgeJoin b a := by
  cases a with
  | mk ap ar =>
    cases b with
    | mk bp br =>
      cases ap <;> cases ar <;> cases bp <;> cases br <;> rfl

/-- Accumulating evidence is associative. -/
theorem knowledgeJoin_assoc (a b c : Evidence) :
    knowledgeJoin (knowledgeJoin a b) c =
      knowledgeJoin a (knowledgeJoin b c) := by
  cases a with
  | mk ap ar =>
    cases b with
    | mk bp br =>
      cases c with
      | mk cp cr =>
        cases ap <;> cases ar <;> cases bp <;> cases br <;>
          cases cp <;> cases cr <;> rfl

/-- Repeatedly accumulating the same evidence does not change it. -/
theorem knowledgeJoin_idem (a : Evidence) :
    knowledgeJoin a a = a := by
  cases a with
  | mk ap ar =>
    cases ap <;> cases ar <;> rfl

/-- Absence of evidence has its own status. -/
theorem noEvidence_status : status noEvidence = .neither := by
  rfl

/-- Contradictory evidence has its own status. -/
theorem conflict_status : status conflict = .conflict := by
  rfl

/-- Absence of evidence and conflict are different states. -/
theorem conflict_ne_noEvidence : conflict ≠ noEvidence := by
  decide

end Evidence

/--
A minimal resource state for the first operating-system invariant:
the amount allocated must not exceed the declared capacity.
-/
structure ResourceState where
  used : Nat
  capacity : Nat
  deriving DecidableEq, Repr

namespace ResourceState

/-- The memory-capacity invariant. -/
def invariant (s : ResourceState) : Prop :=
  s.used ≤ s.capacity

/--
Allocate an amount only when the resulting usage stays within capacity.
Failure is represented by none; it never creates an over-capacity state.
-/
def allocate (s : ResourceState) (amount : Nat) : Option ResourceState :=
  if s.used + amount ≤ s.capacity then
    some ⟨s.used + amount, s.capacity⟩
  else
    none

/-- Every successful allocation preserves the capacity invariant. -/
theorem allocate_preserves_invariant
    (s : ResourceState) (amount : Nat)
    (hFits : s.used + amount ≤ s.capacity) :
    ∀ next, allocate s amount = some next → invariant next := by
  intro next hStep
  have hNext : next = ⟨s.used + amount, s.capacity⟩ := by
    simpa [allocate, hFits] using hStep.symm
  rw [hNext]
  exact hFits

end ResourceState

end VLMath
