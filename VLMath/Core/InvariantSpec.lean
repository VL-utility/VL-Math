import VLMath.Core.Representation
import Mathlib.Data.Set.Operations

universe u v w

namespace VLMath

/-- The state reached after n applications of one transformation. -/
def iterateState {S : Structure.{u}}
    (step : S.Carrier → S.Carrier) : Nat → S.Carrier → S.Carrier
  | 0, source => source
  | n + 1, source => iterateState step n (step source)

/--
An invariant is a value assigned to each state of a source domain.

The value type is explicit so propositions, finite codes, algebraic
quantities, and other observations can all be treated uniformly.  This
definition does not assert that the value is preserved; preservation is
always stated relative to an explicit transformation.
-/
structure InvariantSpec (S : Structure.{u}) (Value : Type v) where
  value : S.Carrier → Value

namespace InvariantSpec

variable {S : Structure.{u}} {Value : Type v}
variable (I : InvariantSpec.{u, v} S Value)

/-- Exact preservation of an invariant by one declared state transformation. -/
def PreservedBy (step : S.Carrier → S.Carrier) : Prop :=
  ∀ source, I.value (step source) = I.value source

/--
Exact preservation by every member of a declared transformation family.

The index type names the permitted transformations.  No group, monoid, or
closure laws are assumed unless a particular application supplies them.
-/
def PreservedUnder
    (Transform : Type w)
    (apply : Transform → S.Carrier → S.Carrier) : Prop :=
  ∀ transformation source,
    I.value (apply transformation source) = I.value source

/-- A family-level preservation contract is pointwise preservation by each member. -/
theorem preservedUnder_iff_forall_preservedBy
    (Transform : Type w)
    (apply : Transform → S.Carrier → S.Carrier) :
    I.PreservedUnder Transform apply ↔
      ∀ transformation, I.PreservedBy (apply transformation) := by
  rfl

/--
A one-step preservation proof automatically extends to every finite iterate.
This is an algebraic closure result; it makes no finiteness assumption on the
carrier and does not claim anything about infinite limits.
-/
theorem iterate_preserves
    (step : S.Carrier → S.Carrier)
    (hStep : I.PreservedBy step)
    (n : Nat)
    (source : S.Carrier) :
    I.value (iterateState step n source) = I.value source := by
  revert source
  induction n with
  | zero =>
      intro source
      rfl
  | succ n ih =>
      intro source
      change I.value (iterateState step n (step source)) = I.value source
      exact (ih (step source)).trans (hStep source)

/--
An invariant factors through a representation when its value can be
computed from the representation code, on the image of the encoder.

Using the image avoids inventing values for unreachable codes.
-/
def FactorsThrough (R : Representation S) : Prop :=
  ∃ factor : Set.range R.encode → Value,
    ∀ source,
      factor ⟨R.encode source, ⟨source, rfl⟩⟩ = I.value source

/--
The invariant is constant on every fiber of the representation encoder.

This is precisely the condition that the representation has not erased a
distinction needed to determine the invariant.
-/
def ConstantOnFibers (R : Representation S) : Prop :=
  ∀ x y, R.encode x = R.encode y → I.value x = I.value y

/--
Construct the factor map on the representation image whenever the invariant
is constant on encoder fibers.  The representative is chosen only inside a
nonempty fiber, so no default value is required.
-/
noncomputable def factorThrough
    (R : Representation S)
    (hFibers : I.ConstantOnFibers R) :
    Set.range R.encode → Value :=
  fun code => I.value (Classical.choose code.property)

/-- The descended invariant agrees with the original invariant on every source state. -/
theorem factorThrough_apply
    (R : Representation S)
    (hFibers : I.ConstantOnFibers R)
    (source : S.Carrier) :
    I.factorThrough R hFibers
        ⟨R.encode source, ⟨source, rfl⟩⟩ = I.value source := by
  classical
  change
    I.value
      (Classical.choose
        (show ∃ x, R.encode x = R.encode source from ⟨source, rfl⟩)) =
      I.value source
  exact hFibers _ _ (Classical.choose_spec
    (show ∃ x, R.encode x = R.encode source from ⟨source, rfl⟩))

/--
An invariant is expressible through a representation if and only if it is
constant on that representation's fibers.

This is the central representation-adequacy criterion for value-valued
invariants.  It separates preservation by a transition from the independent
question of whether an observer can recover the invariant at all.
-/
theorem factorsThrough_iff_constantOnFibers
    (R : Representation S) :
    I.FactorsThrough R ↔ I.ConstantOnFibers R := by
  constructor
  · rintro ⟨factor, hfactor⟩ x y hCode
    calc
      I.value x =
          factor ⟨R.encode x, ⟨x, rfl⟩⟩ := (hfactor x).symm
      _ = factor ⟨R.encode y, ⟨y, rfl⟩⟩ :=
        congrArg factor (Subtype.ext hCode)
      _ = I.value y := hfactor y
  · intro hFibers
    exact
      ⟨ I.factorThrough R hFibers
      , I.factorThrough_apply R hFibers ⟩

/--
Every invariant factors through a faithful representation, because a
faithful encoder has singleton fibers.
-/
theorem factorsThrough_of_faithful
    (R : Representation S)
    (hFaithful : R.faithful) :
    I.FactorsThrough R :=
  (I.factorsThrough_iff_constantOnFibers R).2 (by
    intro x y hCode
    exact congrArg I.value (hFaithful hCode))

/--
Transfer exact preservation across a surjective commuting representation
map, provided both invariant specifications assign the same value to
corresponding states.

Surjectivity is essential for the conclusion on every target state.  Without
it, the same argument establishes preservation only on the image.
-/
theorem preservedBy_of_surjective_intertwining
    {T : Structure.{w}}
    (J : InvariantSpec.{w, v} T Value)
    (sourceStep : S.Carrier → S.Carrier)
    (targetStep : T.Carrier → T.Carrier)
    (map : S.Carrier → T.Carrier)
    (hSurjective : Function.Surjective map)
    (hValue : ∀ source, J.value (map source) = I.value source)
    (hIntertwines :
      ∀ source, map (sourceStep source) = targetStep (map source))
    (hSource : I.PreservedBy sourceStep) :
    J.PreservedBy targetStep := by
  intro target
  obtain ⟨source, rfl⟩ := hSurjective target
  calc
    J.value (targetStep (map source)) =
        J.value (map (sourceStep source)) :=
      congrArg J.value (hIntertwines source).symm
    _ = I.value (sourceStep source) := hValue _
    _ = I.value source := hSource source
    _ = J.value (map source) := (hValue source).symm

end InvariantSpec
end VLMath
