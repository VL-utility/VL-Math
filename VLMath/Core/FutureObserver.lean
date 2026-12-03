import VLMath.Core.RepresentationFamilyDynamics

universe u v wIndex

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
    F.sourceIterate step 0 source = source := rfl

@[simp]
theorem sourceIterate_succ
    (step : S.Carrier → S.Carrier) (n : Nat) (source : S.Carrier) :
    F.sourceIterate step (n + 1) source =
      F.sourceIterate step n (step source) := rfl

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
          (F.sourceIterate step timeAndIndex.1 source) }

/--
Two states are future-indistinguishable exactly when every original observer
returns the same code at every finite iterate of the source transition.
-/
theorem futureIndistinguishable_iff
    (step : S.Carrier → S.Carrier)
    (x y : S.Carrier) :
    (F.futureFamily step).indistinguishable x y ↔
      ∀ time index,
        (F.component index).encode (F.sourceIterate step time x) =
          (F.component index).encode (F.sourceIterate step y) := by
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
        relation (F.sourceIterate step n a)
          (F.sourceIterate step n b) := by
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
    (F.sourceIterate step time x)
    (F.sourceIterate step time y)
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
      (F.component index).encode (F.sourceIterate step time source))
    (by
      intro x y h
      exact (F.futureIndistinguishable_iff step x y).1 h time index)

/-- The quotient observation agrees with the source observation on classes. -/
theorem futureObservation_mk
    (step : S.Carrier → S.Carrier)
    (time : Nat) (index : Index) (source : S.Carrier) :
    F.futureObservation step time index
        (Quotient.mk (F.futureFamily step).setoid source) =
      (F.component index).encode (F.sourceIterate step time source) := rfl

end RepresentationFamily
end VLMath
