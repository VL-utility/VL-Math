import Mathlib.Order.Defs.Lattice
import VLMath.Core.ObserverCoarsening

universe u v w

namespace VLMath

namespace Observer

variable {S : Structure.{u}}

/-- Mutual refinement identifies observers with the same information content. -/
def equivalenceSetoid (R : Representation.{u, v} S) :
    Setoid (Observer.{u, max v w, v} R) where
  r := Observer.equivalent
  iseqv := ⟨Observer.equivalent_refl, Observer.equivalent_symm, Observer.equivalent_trans⟩

/-- Observers modulo lossless changes of view coordinates. -/
abbrev Class (R : Representation.{u, v} S) :=
  Quotient (equivalenceSetoid (R := R))

namespace Class

variable {R : Representation.{u, v} S}

/--
Lift an observer whose view lives at the representation-code universe into
the fixed ambient observer universe used by the quotient. This is needed
because common coarsenings are quotient observers over representation codes.
-/
def liftObserver (O : Observer.{u, v, v} R) :
    Observer.{u, max v w, v} R where
  View := ULift.{max v w, v} O.View
  observe := fun code => ULift.up (O.observe code)

/-- The lifted observer refines back to its original view by ULift.down. -/
def liftObserverDownRefinement (O : Observer.{u, v, v} R) :
    Observer.Refinement (liftObserver O) O where
  mapView := ULift.down
  preserves := by
    intro code
    rfl

/-- The original observer refines to its lifted view by ULift.up. -/
def liftObserverUpRefinement (O : Observer.{u, v, v} R) :
    Observer.Refinement O (liftObserver O) where
  mapView := ULift.up
  preserves := by
    intro code
    rfl

/-- Lift a refinement whose coarse observer has the smaller code universe. -/
def liftRefinement
    {Fine : Observer.{u, max v w, v} R}
    {Coarse : Observer.{u, v, v} R}
    (refinement : Observer.Refinement Fine Coarse) :
    Observer.Refinement Fine (liftObserver Coarse) where
  mapView := fun view => ULift.up (refinement.mapView view)
  preserves := by
    intro code
    exact congrArg ULift.up (refinement.preserves code)

/-- The equivalence class of a concrete observer. -/
def ofObserver (O : Observer.{u, max v w, v} R) : Class R :=
  Quotient.mk (equivalenceSetoid R) O

/-- Refinement is invariant under replacing either observer by an equivalent representative. -/
theorem refines_congr
    {Coarse Coarse' Fine Fine' : Observer.{u, max v w, v} R}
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
theorem ofObserver_le_iff (O₁ O₂ : Observer.{u, max v w, v} R) :
    ofObserver O₁ ≤ ofObserver O₂ ↔
      Observer.Refinement.refines O₂ O₁ := by
  rfl

/-- The product observer is the join in the information order. -/
theorem product_is_join (O₁ O₂ : Observer.{u, max v w, v} R) :
    ofObserver O₁ ≤ ofObserver (Observer.product O₁ O₂) ∧
    ofObserver O₂ ≤ ofObserver (Observer.product O₁ O₂) ∧
    (∀ D : Observer.{u, max v w, v} R,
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
    obtain ⟨r₁⟩ := (ofObserver_le_iff D O₁).1 h₁
    obtain ⟨r₂⟩ := (ofObserver_le_iff D O₂).1 h₂
    exact ⟨Observer.Product.combineRefinements r₁ r₂⟩

/-- The lifted common coarsening is the meet in the information order. -/
noncomputable def commonCoarseningLifted
    (O₁ O₂ : Observer.{u, max v w, v} R) [Nonempty R.Code] :
    Observer.{u, max v w, v} R :=
  liftObserver (Observer.commonCoarsening O₁ O₂)

/-- Common coarsening respects equivalence of each component. -/
theorem commonCoarsening_equivalent
    {O₁ O₁' O₂ O₂' : Observer.{u, max v w, v} R} [Nonempty R.Code]
    (h₁ : Observer.equivalent O₁ O₁')
    (h₂ : Observer.equivalent O₂ O₂') :
    Observer.equivalent
      (Observer.commonCoarsening O₁ O₂)
      (Observer.commonCoarsening O₁' O₂') := by
  rcases h₁.1 with ⟨r₁₁'⟩
  rcases h₁.2 with ⟨r₁'₁⟩
  rcases h₂.1 with ⟨r₂₂'⟩
  rcases h₂.2 with ⟨r₂'₂⟩
  have h₁_to_coarse' :
      Observer.Refinement.refines O₁ (Observer.commonCoarsening O₁' O₂') :=
    Observer.refines_trans ⟨r₁₁'⟩
      ⟨Observer.CommonCoarsening.firstRefines O₁' O₂'⟩
  have h₂_to_coarse' :
      Observer.Refinement.refines O₂ (Observer.commonCoarsening O₁' O₂') :=
    Observer.refines_trans ⟨r₂₂'⟩
      ⟨Observer.CommonCoarsening.secondRefines O₁' O₂'⟩
  have h_coarse_to_coarse' :
      Observer.Refinement.refines
        (Observer.commonCoarsening O₁ O₂)
        (Observer.commonCoarsening O₁' O₂') := by
    rcases Observer.CommonCoarsening.greatest_common_coarsening
        (O₁ := O₁) (O₂ := O₂) with ⟨_, _, hGreatest⟩
    exact hGreatest _ h₁_to_coarse' h₂_to_coarse'
  have h₁'_to_coarse :
      Observer.Refinement.refines O₁' (Observer.commonCoarsening O₁ O₂) :=
    Observer.refines_trans ⟨r₁'₁⟩
      ⟨Observer.CommonCoarsening.firstRefines O₁ O₂⟩
  have h₂'_to_coarse :
      Observer.Refinement.refines O₂' (Observer.commonCoarsening O₁ O₂) :=
    Observer.refines_trans ⟨r₂'₂⟩
      ⟨Observer.CommonCoarsening.secondRefines O₁ O₂⟩
  have h_coarse'_to_coarse :
      Observer.Refinement.refines
        (Observer.commonCoarsening O₁' O₂')
        (Observer.commonCoarsening O₁ O₂) := by
    rcases Observer.CommonCoarsening.greatest_common_coarsening
        (O₁ := O₁') (O₂ := O₂') with ⟨_, _, hGreatest⟩
    exact hGreatest _ h₁'_to_coarse h₂'_to_coarse
  exact ⟨h_coarse_to_coarse', h_coarse'_to_coarse⟩


/-- The lifted common coarsening respects equivalence of its inputs. -/
theorem commonCoarseningLifted_equivalent
    {O₁ O₁' O₂ O₂' : Observer.{u, max v w, v} R} [Nonempty R.Code]
    (h₁ : Observer.equivalent O₁ O₁')
    (h₂ : Observer.equivalent O₂ O₂') :
    Observer.equivalent
      (commonCoarseningLifted O₁ O₂)
      (commonCoarseningLifted O₁' O₂') := by
  obtain ⟨forward, backward⟩ := commonCoarsening_equivalent h₁ h₂
  rcases forward with ⟨forward⟩
  rcases backward with ⟨backward⟩
  exact
    ⟨
      Observer.Refinement.compose
        (liftObserverDownRefinement (Observer.commonCoarsening O₁ O₂))
        (Observer.Refinement.compose forward
          (liftObserverUpRefinement (Observer.commonCoarsening O₁' O₂'))),
      Observer.Refinement.compose
        (liftObserverDownRefinement (Observer.commonCoarsening O₁' O₂'))
        (Observer.Refinement.compose backward
          (liftObserverUpRefinement (Observer.commonCoarsening O₁ O₂)))
    ⟩

/-- The lifted common coarsening is the meet in the information order. -/
theorem commonCoarsening_is_meet
    (O₁ O₂ : Observer.{u, max v w, v} R) [Nonempty R.Code] :
    ofObserver (commonCoarseningLifted O₁ O₂) ≤ ofObserver O₁ ∧
    ofObserver (commonCoarseningLifted O₁ O₂) ≤ ofObserver O₂ ∧
    (∀ D : Observer.{u, max v w, v} R,
      ofObserver D ≤ ofObserver O₁ →
      ofObserver D ≤ ofObserver O₂ →
      ofObserver D ≤ ofObserver (commonCoarseningLifted O₁ O₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ofObserver_le_iff (commonCoarseningLifted O₁ O₂) O₁).2
      ⟨liftRefinement (Observer.CommonCoarsening.firstRefines O₁ O₂)⟩
  · exact (ofObserver_le_iff (commonCoarseningLifted O₁ O₂) O₂).2
      ⟨liftRefinement (Observer.CommonCoarsening.secondRefines O₁ O₂)⟩
  · intro D h₁ h₂
    apply (ofObserver_le_iff D (commonCoarseningLifted O₁ O₂)).2
    obtain ⟨r₁⟩ := (ofObserver_le_iff O₁ D).1 h₁
    obtain ⟨r₂⟩ := (ofObserver_le_iff O₂ D).1 h₂
    exact
      ⟨Observer.Refinement.compose
        (liftObserverDownRefinement (Observer.commonCoarsening O₁ O₂))
        (Observer.CommonCoarsening.factorThrough r₁ r₂)⟩

/-- Product observers respect equivalence of each component. -/
theorem product_equivalent
    {O₁ O₁' O₂ O₂' : Observer.{u, max v w, v} R}
    (h₁ : Observer.equivalent O₁ O₁')
    (h₂ : Observer.equivalent O₂ O₂') :
    Observer.equivalent
      (Observer.product O₁ O₂)
      (Observer.product O₁' O₂') := by
  rcases h₁.1 with ⟨r₁₁'⟩
  rcases h₁.2 with ⟨r₁'₁⟩
  rcases h₂.1 with ⟨r₂₂'⟩
  rcases h₂.2 with ⟨r₂'₂⟩
  exact
    ⟨⟨Observer.Product.monotone r₁₁' r₂₂'⟩,
      ⟨Observer.Product.monotone r₁'₁ r₂'₂⟩⟩

/-- The join of two observer classes, represented by their product observer. -/
def sup (a b : Class R) : Class R :=
  Quotient.liftOn₂ a b
    (fun O₁ O₂ => ofObserver (Observer.product O₁ O₂))
    (by
      intro O₁ O₂ O₁' O₂' h₁ h₂
      apply Quotient.sound
      exact product_equivalent h₁ h₂)

/-- The meet of two observer classes, represented by their common coarsening. -/
noncomputable def inf [Nonempty R.Code] (a b : Class R) : Class R :=
  Quotient.liftOn₂ a b
    (fun O₁ O₂ => ofObserver (commonCoarseningLifted O₁ O₂))
    (by
      intro O₁ O₂ O₁' O₂' h₁ h₂
      apply Quotient.sound
      exact commonCoarseningLifted_equivalent h₁ h₂)

/-- Quotient observer classes form a join-semilattice. -/
instance : SemilatticeSup (Class R) where
  toPartialOrder := inferInstance
  sup := sup
  le_sup_left := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ O₁ =>
      induction b using Quotient.inductionOn with
      | _ O₂ => exact (product_is_join O₁ O₂).1
  le_sup_right := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ O₁ =>
      induction b using Quotient.inductionOn with
      | _ O₂ => exact (product_is_join O₁ O₂).2.1
  sup_le := by
    intro a b c hab hbc
    induction a using Quotient.inductionOn with
    | _ O₁ =>
      induction b using Quotient.inductionOn with
      | _ O₂ =>
        induction c using Quotient.inductionOn with
        | _ D => exact (product_is_join O₁ O₂).2.2 D hab hbc

/-- With inhabited representation codes, observer classes form a lattice. -/
noncomputable instance [Nonempty R.Code] : Lattice (Class R) :=
  { (inferInstance : SemilatticeSup (Class R)) with
    inf := inf
    inf_le_left := by
      intro a b
      induction a using Quotient.inductionOn with
      | _ O₁ =>
        induction b using Quotient.inductionOn with
        | _ O₂ => exact (commonCoarsening_is_meet O₁ O₂).1
    inf_le_right := by
      intro a b
      induction a using Quotient.inductionOn with
      | _ O₁ =>
        induction b using Quotient.inductionOn with
        | _ O₂ => exact (commonCoarsening_is_meet O₁ O₂).2.1
    le_inf := by
      intro a b c hab hac
      induction a using Quotient.inductionOn with
      | _ D =>
        induction b using Quotient.inductionOn with
        | _ O₁ =>
          induction c using Quotient.inductionOn with
          | _ O₂ => exact (commonCoarsening_is_meet O₁ O₂).2.2 D hab hac
  }

/-- The product class is the quotient-level supremum. -/
@[simp] theorem ofObserver_sup (O₁ O₂ : Observer.{u, max v w, v} R) :
    ofObserver O₁ ⊔ ofObserver O₂ =
      ofObserver (Observer.product O₁ O₂) := rfl

/-- The common-coarsening class is the quotient-level infimum. -/
@[simp] theorem ofObserver_inf
    (O₁ O₂ : Observer.{u, max v w, v} R) [Nonempty R.Code] :
    ofObserver O₁ ⊓ ofObserver O₂ =
      ofObserver (commonCoarseningLifted O₁ O₂) := rfl

end Class
end Observer
end VLMath
