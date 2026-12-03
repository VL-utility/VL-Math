import VLMath.Core.RepresentationFamilyDynamics

universe u v wIndex wAction

namespace VLMath

namespace RepresentationFamily

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/--
The source state after a finite number of applications of a deterministic
transition. The recursion is oriented so that the next iterate is obtained by
first taking one source transition.
-/
def sourceIterate (step : S.Carrier → S.Carrier) :
    Nat → S.Carrier → S.Carrier
  | 0 => fun source => source
  | n + 1 => fun source => sourceIterate step n (step source)

@[simp]
theorem sourceIterate_zero
    (step : S.Carrier → S.Carrier) (source : S.Carrier) :
    sourceIterate step 0 source = source := rfl

@[simp]
theorem sourceIterate_succ
    (step : S.Carrier → S.Carrier) (n : Nat) (source : S.Carrier) :
    sourceIterate step (n + 1) source =
      sourceIterate step n (step source) := rfl

/--
The future-closed representation family observes every original component at
every finite future time. Its index is the product of time and observer index.

This is the canonical dynamical completion of a static representation
family: it adds precisely the future observations needed to make the source
transition compatible with the family kernel.
-/
def futureFamily (step : S.Carrier → S.Carrier) :
    RepresentationFamily.{u, v, wIndex} S (Nat × Index) where
  component := fun timeAndIndex =>
    { Code := (F.component timeAndIndex.2).Code
      encode := fun source =>
        (F.component timeAndIndex.2).encode
          (sourceIterate step timeAndIndex.1 source) }

/--
Two states are future-indistinguishable exactly when every original observer
returns the same code at every finite iterate of the source transition.
-/
theorem futureIndistinguishable_iff
    (step : S.Carrier → S.Carrier)
    (x y : S.Carrier) :
    (F.futureFamily step).indistinguishable x y ↔
      ∀ time index,
        (F.component index).encode (sourceIterate step time x) =
          (F.component index).encode (sourceIterate step time y) := by
  constructor
  · intro h time index
    exact h (time, index)
  · intro h timeAndIndex
    exact h timeAndIndex.1 timeAndIndex.2

/--
The future-closed family kernel is transition-compatible by construction:
shifting both source states forward by one step only removes the first
observation from the future-observation sequence.
-/
theorem future_transitionCompatible
    (step : S.Carrier → S.Carrier) :
    (F.futureFamily step).transitionCompatible step := by
  intro x y h
  apply (F.futureIndistinguishable_iff step (step x) (step y)).2
  have hFuture :=
    (F.futureIndistinguishable_iff step x y).1 h
  intro time index
  exact hFuture (time + 1) index

/--
Future indistinguishability always refines present indistinguishability.
The completed family never forgets an observation already available now.
-/
theorem future_refines_present
    (step : S.Carrier → S.Carrier)
    {x y : S.Carrier}
    (h : (F.futureFamily step).indistinguishable x y) :
    F.indistinguishable x y := by
  have hFuture := (F.futureIndistinguishable_iff step x y).1 h
  intro index
  exact hFuture 0 index

/--
The future kernel is the greatest transition-stable relation contained in
the present observation kernel.

More precisely, every relation that is (1) contained in the current family
kernel and (2) preserved by the source transition is contained in the
future-indistinguishability relation. No larger stable abstraction can be
formed without merging states that some future observation separates.
-/
theorem stable_relation_subrelation_future
    (step : S.Carrier → S.Carrier)
    (relation : S.Carrier → S.Carrier → Prop)
    (present :
      ∀ x y, relation x y → F.indistinguishable x y)
    (stable :
      ∀ x y, relation x y → relation (step x) (step y))
    {x y : S.Carrier}
    (hxy : relation x y) :
    (F.futureFamily step).indistinguishable x y := by
  apply (F.futureIndistinguishable_iff step x y).2
  have orbitStable :
      ∀ n, ∀ a b, relation a b →
        relation (sourceIterate step n a)
          (sourceIterate step n b) := by
    intro n
    induction n with
    | zero =>
        intro a b hab
        simpa [RepresentationFamily.sourceIterate] using hab
    | succ n ih =>
        intro a b hab
        apply ih
        exact stable a b hab
  intro time index
  exact present
    (sourceIterate step time x)
    (sourceIterate step time y)
    (orbitStable time x y hxy) index

/--
The transition induced on the future quotient. Unlike a quotient by the
current observation kernel, this quotient is always a valid deterministic
state abstraction for the declared source transition.
-/
def futureQuotientTransition
    (step : S.Carrier → S.Carrier) :
    (F.futureFamily step).sourceQuotient →
      (F.futureFamily step).sourceQuotient :=
  (F.futureFamily step).quotientTransition step
    (F.future_transitionCompatible step)

/-- The future-quotient transition commutes with the source quotient map. -/
theorem futureQuotientTransition_mk
    (step : S.Carrier → S.Carrier)
    (source : S.Carrier) :
    F.futureQuotientTransition step
        (Quotient.mk (F.futureFamily step).setoid source) =
      Quotient.mk (F.futureFamily step).setoid (step source) :=
  (F.futureFamily step).quotientTransition_mk step
    (F.future_transitionCompatible step) source

/--
An observer coordinate at any chosen future time can be read directly from
the future quotient. This gives the quotient an explicit interpretation as
a lossless state space for the entire declared observation trajectory.
-/
def futureObservation
    (step : S.Carrier → S.Carrier)
    (time : Nat) (index : Index) :
    (F.futureFamily step).sourceQuotient →
      (F.component index).Code :=
  (F.futureFamily step).factorThrough
    (fun source =>
      (F.component index).encode (sourceIterate step time source))
    (by
      intro x y h
      exact (F.futureIndistinguishable_iff step x y).1 h time index)

/-- The quotient observation agrees with the source observation on classes. -/
theorem futureObservation_mk
    (step : S.Carrier → S.Carrier)
    (time : Nat) (index : Index) (source : S.Carrier) :
    F.futureObservation step time index
        (Quotient.mk (F.futureFamily step).setoid source) =
      (F.component index).encode (sourceIterate step time source) := rfl

/--
Apply a finite word of transition labels from left to right. The empty word
is the identity transition.
-/
def actionWordIterate {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) :
    List Label → S.Carrier → S.Carrier
  | [], source => source
  | label :: rest, source =>
      actionWordIterate step rest (step label source)

@[simp]
theorem actionWordIterate_nil {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (source : S.Carrier) :
    actionWordIterate step [] source = source := rfl

@[simp]
theorem actionWordIterate_cons {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (label : Label) (rest : List Label) (source : S.Carrier) :
    actionWordIterate step (label :: rest) source =
      actionWordIterate step rest (step label source) := rfl


/--
Sequential execution of two action words is execution of their concatenation:
the prefix word acts first, then the suffix word.
-/
theorem actionWordIterate_append {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (prefixWord suffixWord : List Label) (source : S.Carrier) :
    actionWordIterate step (prefixWord ++ suffixWord) source =
      actionWordIterate step suffixWord (actionWordIterate step prefixWord source) := by
  induction prefixWord generalizing source with
  | nil => rfl
  | cons label rest ih =>
      simp [actionWordIterate, ih]

/--
The action-labelled future family observes every original component after
every finite word of declared actions. This is the transition-system form of
future-observer completion; single-step iteration is its deterministic
special case.
-/
def actionFutureFamily {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) :
    RepresentationFamily.{u, v, max wAction wIndex} S (List Label × Index) where
  component := fun wordAndIndex =>
    { Code := (F.component wordAndIndex.2).Code
      encode := fun source =>
        (F.component wordAndIndex.2).encode
          (actionWordIterate step wordAndIndex.1 source) }

/--
Two states are indistinguishable under the action-labelled future family
exactly when every finite action word and every original observer agree.
-/
theorem actionFutureIndistinguishable_iff {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (x y : S.Carrier) :
    (F.actionFutureFamily step).indistinguishable x y ↔
      ∀ word index,
        (F.component index).encode (actionWordIterate step word x) =
          (F.component index).encode (actionWordIterate step word y) := by
  constructor
  · intro h word index
    exact h (word, index)
  · intro h wordAndIndex
    exact h wordAndIndex.1 wordAndIndex.2

/--
The action-labelled future kernel is stable under every declared action.
Prepending an action to a future word proves the required shifted observation
equality.
-/
theorem actionFuture_transitionCompatible {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (label : Label) :
    (F.actionFutureFamily step).transitionCompatible (step label) := by
  intro x y h
  apply (F.actionFutureIndistinguishable_iff step (step label x) (step label y)).2
  have hFuture := (F.actionFutureIndistinguishable_iff step x y).1 h
  intro word index
  exact hFuture (label :: word) index

/-- The action-future kernel refines every present observer component. -/
theorem actionFuture_refines_present {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    {x y : S.Carrier}
    (h : (F.actionFutureFamily step).indistinguishable x y) :
    F.indistinguishable x y := by
  have hFuture := (F.actionFutureIndistinguishable_iff step x y).1 h
  intro index
  exact hFuture [] index

/--
Every relation contained in the present observation kernel and preserved by
each declared action is contained in the action-labelled future kernel.
This is the greatest action-stable subrelation of the present kernel.
-/
theorem action_stable_relation_subrelation_future {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (relation : S.Carrier → S.Carrier → Prop)
    (present :
      ∀ x y, relation x y → F.indistinguishable x y)
    (stable :
      ∀ label x y, relation x y → relation (step label x) (step label y))
    {x y : S.Carrier}
    (hxy : relation x y) :
    (F.actionFutureFamily step).indistinguishable x y := by
  apply (F.actionFutureIndistinguishable_iff step x y).2
  have orbitStable :
      ∀ word, ∀ a b, relation a b →
        relation (actionWordIterate step word a)
          (actionWordIterate step word b) := by
    intro word
    induction word with
    | nil =>
        intro a b hab
        simpa [actionWordIterate] using hab
    | cons label rest ih =>
        intro a b hab
        apply ih
        exact stable label a b hab
  intro word index
  exact present
    (actionWordIterate step word x)
    (actionWordIterate step word y)
    (orbitStable word x y hxy) index

/--
Each action induces a unique transition on the action-future quotient.
-/
def actionFutureQuotientTransition {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (label : Label) :
    (F.actionFutureFamily step).sourceQuotient →
      (F.actionFutureFamily step).sourceQuotient :=
  (F.actionFutureFamily step).quotientTransition (step label)
    (F.actionFuture_transitionCompatible step label)

/-- The induced quotient action commutes with the source quotient map. -/
theorem actionFutureQuotientTransition_mk {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (label : Label) (source : S.Carrier) :
    F.actionFutureQuotientTransition step label
        (Quotient.mk (F.actionFutureFamily step).setoid source) =
      Quotient.mk (F.actionFutureFamily step).setoid (step label source) :=
  (F.actionFutureFamily step).quotientTransition_mk (step label)
    (F.actionFuture_transitionCompatible step label) source

/--
Any future observation after an arbitrary action word can be read directly
from the action-future quotient.
-/
def actionFutureObservation {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (word : List Label) (index : Index) :
    (F.actionFutureFamily step).sourceQuotient →
      (F.component index).Code :=
  (F.actionFutureFamily step).factorThrough
    (fun source =>
      (F.component index).encode (actionWordIterate step word source))
    (by
      intro x y h
      exact (F.actionFutureIndistinguishable_iff step x y).1 h word index)

/-- The action-future observation factors correctly on quotient representatives. -/
theorem actionFutureObservation_mk {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (word : List Label) (index : Index) (source : S.Carrier) :
    F.actionFutureObservation step word index
        (Quotient.mk (F.actionFutureFamily step).setoid source) =
      (F.component index).encode (actionWordIterate step word source) := rfl



/--
The complete future-observation behaviour of a source state, indexed by all
finite action words and all original observer coordinates. This is a
rooted, action-labelled observation tree written extensionally as a function
on words.
-/
def actionBehavior {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (source : S.Carrier) :
    ∀ wordAndIndex : List Label × Index,
      (F.component wordAndIndex.2).Code :=
  fun wordAndIndex =>
    (F.component wordAndIndex.2).encode
      (actionWordIterate step wordAndIndex.1 source)

/--
Taking one action and then observing the remaining future tree is the same
as taking the corresponding action-prefixed subtree of the original tree.
This is the derivative/shift law for future behaviour.
-/
theorem actionBehavior_shift {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (label : Label) (source : S.Carrier)
    (word : List Label) (index : Index) :
    F.actionBehavior step (step label source) (word, index) =
      F.actionBehavior step source (label :: word, index) := rfl

/--
The action-future quotient is faithfully represented by complete future
behaviour trees. It is the quotient's canonical product encoding.
-/
def actionFutureBehavior {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) :
    (F.actionFutureFamily step).sourceQuotient →
      ∀ wordAndIndex : List Label × Index,
        (F.component wordAndIndex.2).Code :=
  (F.actionFutureFamily step).quotientEncode

/-- The future-behaviour code on a quotient class is its source behaviour. -/
theorem actionFutureBehavior_mk {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) (source : S.Carrier) :
    F.actionFutureBehavior step
        (Quotient.mk (F.actionFutureFamily step).setoid source) =
      F.actionBehavior step source := rfl

/-- Distinct action-future quotient states have distinct behaviour trees. -/
theorem actionFutureBehavior_injective {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier) :
    Function.Injective (F.actionFutureBehavior step) :=
  (F.actionFutureFamily step).quotientEncode_injective

/--
Each induced quotient action acts on the behaviour tree by taking its
corresponding derivative: the coordinate at word w after action a is
the original coordinate at the prefixed word a :: w.
-/
theorem actionFutureQuotientTransition_behavior_shift {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (label : Label) (source : S.Carrier)
    (word : List Label) (index : Index) :
    F.actionFutureBehavior step
        (F.actionFutureQuotientTransition step label
          (Quotient.mk (F.actionFutureFamily step).setoid source))
        (word, index) =
      F.actionFutureBehavior step
        (Quotient.mk (F.actionFutureFamily step).setoid source)
        (label :: word, index) := by
  rw [F.actionFutureQuotientTransition_mk]
  rfl



/--
Monotonicity of future closure: if the present kernel of F is contained in
the present kernel of G, then the future kernel of F is contained in the
future kernel of G. Adding retained distinctions before closure cannot make
the completed observer less informative.
-/
theorem actionFuture_monotone {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (G : RepresentationFamily.{u, v, wIndex} S Index)
    (hFG : ∀ x y, F.indistinguishable x y → G.indistinguishable x y)
    {x y : S.Carrier}
    (h : (F.actionFutureFamily step).indistinguishable x y) :
    (G.actionFutureFamily step).indistinguishable x y := by
  apply (G.actionFutureIndistinguishable_iff step x y).2
  have hFuture := (F.actionFutureIndistinguishable_iff step x y).1 h
  intro word index
  apply hFG
  intro componentIndex
  exact hFuture word componentIndex

/--
Idempotence of action-future completion. Closing a family a second time
does not add distinctions: every pair of successive finite action words is
itself one finite action word.
-/
theorem actionFuture_idempotent {Label : Type wAction}
    (step : Label → S.Carrier → S.Carrier)
    (x y : S.Carrier) :
    ((F.actionFutureFamily step).actionFutureFamily step).indistinguishable x y
      ↔ (F.actionFutureFamily step).indistinguishable x y := by
  constructor
  · intro h
    apply (F.actionFutureIndistinguishable_iff step x y).2
    intro word index
    have hNested := h ([], (word, index))
    simpa [RepresentationFamily.actionFutureFamily,
      RepresentationFamily.actionWordIterate] using hNested
  · intro h
    apply (((F.actionFutureFamily step).actionFutureIndistinguishable_iff step x y).2)
    intro outerWord innerIndex
    rcases innerIndex with ⟨innerWord, index⟩
    have hFuture := (F.actionFutureIndistinguishable_iff step x y).1 h
    have hCombined := hFuture (outerWord ++ innerWord) index
    simpa [RepresentationFamily.actionFutureFamily,
      RepresentationFamily.actionWordIterate_append] using hCombined


end RepresentationFamily
end VLMath
