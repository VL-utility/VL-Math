import Mathlib.Order.Defs.PartialOrder
import VLMath.Core.ObserverCoarsening

universe u v w

namespace VLMath

namespace Observer

variable {S : Structure.{u}}

/-- Mutual refinement identifies observers with the same information content. -/
def equivalenceSetoid (R : Representation S) : Setoid (Observer R) where
  r := Observer.equivalent
  iseqv := ⟨Observer.equivalent_refl, Observer.equivalent_symm, Observer.equivalent_trans⟩

/-- Observers modulo lossless changes of view coordinates. -/
abbrev Class (R : Representation S) := Quotient (equivalenceSetoid R)

namespace Class

variable {R : Representation S}

/-- The equivalence class of a concrete observer. -/
def ofObserver (O : Observer R) : Class R :=
  Quotient.mk (equivalenceSetoid R) O

/-- Refinement is invariant under replacing either observer by an equivalent representative. -/
theorem refines_congr
    {Coarse Coarse' Fine Fine' : Observer R}
    (hCoarse : Observer.equivalent Coarse Coarse')
    (hFine : Observer.equivalent Fine Fine') :
    Observer.Refinement.refines Fine Coarse ↔
      Observer.Refinement.refines Fine' Coarse' := by
  constructor
  · intro h
    exact Observer.refines_trans (Observer.refines_trans hFine.2 h) hCoarse.1
  · intro h
    exact Observer.refines_trans (Observer.refines_trans hFine.1 h) hCoarse.2

/--
The information order is oriented so that more informative observers are
larger: [O₁] ≤ [O₂] iff O₂ refines O₁.
-/
def le (coarse fine : Class R) : Prop :=
  Quotient.liftOn₂ coarse fine
    (fun OCoarse OFine => Observer.Refinement.refines OFine OCoarse)
    (by
      intro OCoarse OFine OCoarse' OFine' hCoarse hFine
      exact propext (refines_congr hCoarse hFine))

instance : LE (Class R) where
  le := le

/-- The quotient order is reflexive, transitive, and antisymmetric. -/
instance : PartialOrder (Class R) where
  le := le
  le_refl := by
    intro observerClass
    induction observerClass using Quotient.inductionOn with
    | _ O => exact Observer.refines_refl O
  le_trans := by
    intro a b c hab hbc
    induction a using Quotient.inductionOn with
    | _ Oa =>
      induction b using Quotient.inductionOn with
      | _ Ob =>
        induction c using Quotient.inductionOn with
        | _ Oc => exact Observer.refines_trans hbc hab
  le_antisymm := by
    intro a b hab hba
    induction a using Quotient.inductionOn with
    | _ Oa =>
      induction b using Quotient.inductionOn with
      | _ Ob =>
        apply Quotient.sound
        exact ⟨hba, hab⟩

/-- A class-level comparison reduces to the corresponding refinement arrow. -/
theorem ofObserver_le_iff (O₁ O₂ : Observer R) :
    ofObserver O₁ ≤ ofObserver O₂ ↔
      Observer.Refinement.refines O₂ O₁ := by
  rfl

/-- The product observer is the join in the information order. -/
theorem product_is_join (O₁ O₂ : Observer R) :
    ofObserver O₁ ≤ ofObserver (Observer.product O₁ O₂) ∧
    ofObserver O₂ ≤ ofObserver (Observer.product O₁ O₂) ∧
    (∀ D : Observer R,
      ofObserver O₁ ≤ ofObserver D →
      ofObserver O₂ ≤ ofObserver D →
      ofObserver (Observer.product O₁ O₂) ≤ ofObserver D) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ofObserver_le_iff O₁ (Observer.product O₁ O₂)).2
      ⟨Observer.productRefinesFirst O₁ O₂⟩
  · exact (ofObserver_le_iff O₂ (Observer.product O₁ O₂)).2
      ⟨Observer.productRefinesSecond O₁ O₂⟩
  · intro D h₁ h₂
    apply (ofObserver_le_iff (Observer.product O₁ O₂) D).2
    obtain ⟨r₁⟩ := (ofObserver_le_iff O₁ D).1 h₁
    obtain ⟨r₂⟩ := (ofObserver_le_iff O₂ D).1 h₂
    exact ⟨Observer.Product.combineRefinements r₁ r₂⟩

/-- The common coarsening is the meet in the information order. -/
theorem commonCoarsening_is_meet
    (O₁ O₂ : Observer R) [Nonempty R.Code] :
    ofObserver (Observer.commonCoarsening O₁ O₂) ≤ ofObserver O₁ ∧
    ofObserver (Observer.commonCoarsening O₁ O₂) ≤ ofObserver O₂ ∧
    (∀ D : Observer R,
      ofObserver D ≤ ofObserver O₁ →
      ofObserver D ≤ ofObserver O₂ →
      ofObserver D ≤ ofObserver (Observer.commonCoarsening O₁ O₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ofObserver_le_iff (Observer.commonCoarsening O₁ O₂) O₁).2
      ⟨Observer.CommonCoarsening.firstRefines O₁ O₂⟩
  · exact (ofObserver_le_iff (Observer.commonCoarsening O₁ O₂) O₂).2
      ⟨Observer.CommonCoarsening.secondRefines O₁ O₂⟩
  · intro D h₁ h₂
    apply (ofObserver_le_iff D (Observer.commonCoarsening O₁ O₂)).2
    exact
      (Observer.CommonCoarsening.greatest_common_coarsening
        (O₁ := O₁) (O₂ := O₂)).2.2 D
        ((ofObserver_le_iff D O₁).1 h₁)
        ((ofObserver_le_iff D O₂).1 h₂)

end Class
end Observer
end VLMath
