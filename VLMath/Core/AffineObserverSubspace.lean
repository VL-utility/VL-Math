import Mathlib.LinearAlgebra.Dual.Lemmas
import VLMath.Core.AffineObserver

universe uK uV uLabel uObserver

namespace VLMath
namespace AffineObserverSystem

variable {K : Type uK} {V : Type uV}
variable {Label : Type uLabel} {Observer : Type uObserver}
variable [Field K] [AddCommGroup V] [Module K V]
variable (G : AffineObserverSystem K V Label Observer)

/--
A chosen linear subspace of source covectors is stable when every declared
source action pulls its rows back into the same subspace.
-/
def RowPullbackStable
    (W : Submodule K (V →ₗ[K] K)) : Prop :=
  ∀ action row, row ∈ W →
    G.covectorPullback action row ∈ W

/-- The feature code associated with an arbitrary retained row subspace. -/
abbrev RowCode
    (_G : AffineObserverSystem K V Label Observer)
    (W : Submodule K (V →ₗ[K] K)) :=
  W →ₗ[K] K

/--
Restrict the ambient covector pullback to a chosen invariant row subspace.
The stability proof is the only additional datum needed to make the
restriction a well-defined linear endomorphism.
-/
def rowPullbackOn
    (W : Submodule K (V →ₗ[K] K))
    (stable : G.RowPullbackStable W)
    (action : Label) : W →ₗ[K] W where
  toFun row :=
    ⟨G.covectorPullback action row.1,
      stable action row.1 row.2⟩
  map_add' := by
    intro row₁ row₂
    apply Subtype.ext
    exact map_add (G.covectorPullback action) row₁.1 row₂.1
  map_smul' := by
    intro scalar row
    apply Subtype.ext
    exact map_smul (G.covectorPullback action) scalar row.1

/-- The dual feature-code action induced by pullback on an invariant row space. -/
def rowCodeLinear
    (W : Submodule K (V →ₗ[K] K))
    (stable : G.RowPullbackStable W)
    (action : Label) : G.RowCode W →ₗ[K] G.RowCode W :=
  (G.rowPullbackOn W stable action).dualMap

/-- The affine offset obtained by evaluating retained rows on the source bias. -/
def rowCodeBias
    (W : Submodule K (V →ₗ[K] K))
    (action : Label) : G.RowCode W where
  toFun := fun row => row.1 (G.bias action)
  map_add' := by
    intro row₁ row₂
    rfl
  map_smul' := by
    intro scalar row
    rfl

/-- Project a source state into the dual code of a chosen row subspace. -/
def rowCodeProjection
    (W : Submodule K (V →ₗ[K] K))
    (state : V) : G.RowCode W where
  toFun := fun row => row.1 state
  map_add' := by
    intro row₁ row₂
    rfl
  map_smul' := by
    intro scalar row
    rfl

/-- The affine action induced on the feature code of an invariant row space. -/
def rowCodeAffineAction
    (W : Submodule K (V →ₗ[K] K))
    (stable : G.RowPullbackStable W)
    (action : Label) (code : G.RowCode W) : G.RowCode W :=
  G.rowCodeLinear W stable action code + G.rowCodeBias W action

/--
Every invariant row subspace has its own exact affine quotient transition:
projecting a source step is the same as applying the induced affine action
to the projected code.
-/
theorem rowCodeProjection_sourceStep
    (W : Submodule K (V →ₗ[K] K))
    (stable : G.RowPullbackStable W)
    (action : Label) (state : V) :
    G.rowCodeProjection W (G.sourceStep action state) =
      G.rowCodeAffineAction W stable action
        (G.rowCodeProjection W state) := by
  apply LinearMap.ext
  intro row
  simp [rowCodeProjection, rowCodeAffineAction, rowCodeLinear,
    rowCodeBias, rowPullbackOn, covectorPullback, sourceStep]

/-- The canonical linear inclusion between nested row subspaces. -/
def rowSubspaceInclusion
    (_G : AffineObserverSystem K V Label Observer)
    {W₁ W₂ : Submodule K (V →ₗ[K] K)}
    (h : W₁ ≤ W₂) : W₁ →ₗ[K] W₂ where
  toFun row := ⟨row.1, h row.2⟩
  map_add' := by
    intro row₁ row₂
    apply Subtype.ext
    rfl
  map_smul' := by
    intro scalar row
    apply Subtype.ext
    rfl

/--
Restriction of feature codes along a row-subspace inclusion. The larger
row space has more covectors; this map forgets the additional coordinates.
-/
def rowCodeRestriction
    {W₁ W₂ : Submodule K (V →ₗ[K] K)}
    (h : W₁ ≤ W₂) :
    G.RowCode W₂ →ₗ[K] G.RowCode W₁ :=
  (G.rowSubspaceInclusion h).dualMap

@[simp]
theorem rowCodeRestriction_apply
    {W₁ W₂ : Submodule K (V →ₗ[K] K)}
    (h : W₁ ≤ W₂) (code : G.RowCode W₂) (row : W₁) :
    G.rowCodeRestriction h code row = code ⟨row.1, h row.2⟩ := by
  exact LinearMap.dualMap_apply (G.rowSubspaceInclusion h) code row

/--
Every linear feature code on the smaller row space extends to a linear
functional on the larger row space. This is the dual-space extension
property: dualizing the injective subspace inclusion gives a surjective map.
The extension is generally not unique.
-/
theorem rowCodeRestriction_surjective
    {W₁ W₂ : Submodule K (V →ₗ[K] K)}
    (h : W₁ ≤ W₂) :
    Function.Surjective (G.rowCodeRestriction h) := by
  let inclusion : W₁ →ₗ[K] W₂ := G.rowSubspaceInclusion h
  change Function.Surjective inclusion.dualMap
  have hinj : Function.Injective inclusion := by
    intro left right hEqual
    have hvalue : (inclusion left).1 = (inclusion right).1 :=
      congrArg (fun row : W₂ => row.1) hEqual
    exact Subtype.ext hvalue
  exact
    @LinearMap.dualMap_surjective_of_injective K W₁ W₂
      inferInstance inferInstance inferInstance inferInstance inferInstance inclusion hinj

/--
Restriction is injective exactly when the two row spaces coincide.
Equivalently, a strict row-space inclusion always discards some feature-code
degrees of freedom, even though restriction remains surjective.
-/
theorem rowCodeRestriction_injective_iff_eq
    {W₁ W₂ : Submodule K (V →ₗ[K] K)}
    (h : W₁ ≤ W₂) :
    Function.Injective (G.rowCodeRestriction h) ↔ W₁ = W₂ := by
  let inclusion : W₁ →ₗ[K] W₂ := G.rowSubspaceInclusion h
  change Function.Injective inclusion.dualMap ↔ W₁ = W₂
  constructor
  · intro hinj
    have hdual : Function.Injective (LinearMap.dualMap inclusion) := by
      change Function.Injective inclusion.dualMap
      exact hinj
    have hsurj : Function.Surjective inclusion :=
      (@LinearMap.dualMap_injective_iff K W₁ W₂
        inferInstance inferInstance inferInstance inferInstance inferInstance inclusion).mp hdual
    apply le_antisymm h
    intro row hrow
    obtain ⟨smallRow, hsmallRow⟩ := hsurj ⟨row, hrow⟩
    have hvalue : smallRow.1 = row := by
      simpa [inclusion, rowSubspaceInclusion] using
        congrArg (fun value : W₂ => value.1) hsmallRow
    simpa [← hvalue] using smallRow.2
  · intro hEqual
    have hsurj : Function.Surjective inclusion := by
      intro row
      refine ⟨⟨row.1, ?_⟩, ?_⟩
      · rw [hEqual]
        exact row.2
      · apply Subtype.ext
        rfl
    exact LinearMap.dualMap_injective_of_surjective
      (f := inclusion) hsurj

/-- Every coarse feature code has at least one extension to the richer code. -/
theorem exists_rowCode_extension
    {W₁ W₂ : Submodule K (V →ₗ[K] K)}
    (h : W₁ ≤ W₂) (coarse : G.RowCode W₁) :
    ∃ fine : G.RowCode W₂,
      G.rowCodeRestriction h fine = coarse :=
  G.rowCodeRestriction_surjective h coarse

/-- Restricting a larger feature code recovers the smaller source projection. -/
theorem rowCodeRestriction_projection
    {W₁ W₂ : Submodule K (V →ₗ[K] K)}
    (h : W₁ ≤ W₂) (state : V) :
    G.rowCodeRestriction h (G.rowCodeProjection W₂ state) =
      G.rowCodeProjection W₁ state := by
  ext row
  rfl

/--
Kernel monotonicity: equality under a richer row space implies equality under
any contained row space. Thus inclusion of row spaces induces refinement of
the corresponding state-equivalence relations.
-/
theorem rowCodeProjection_eq_of_larger_eq
    {W₁ W₂ : Submodule K (V →ₗ[K] K)}
    (h : W₁ ≤ W₂) (left right : V)
    (hEqual : G.rowCodeProjection W₂ left =
      G.rowCodeProjection W₂ right) :
    G.rowCodeProjection W₁ left =
      G.rowCodeProjection W₁ right := by
  calc
    G.rowCodeProjection W₁ left =
        G.rowCodeRestriction h (G.rowCodeProjection W₂ left) :=
      (G.rowCodeRestriction_projection h left).symm
    _ = G.rowCodeRestriction h (G.rowCodeProjection W₂ right) := by
      rw [hEqual]
    _ = G.rowCodeProjection W₁ right :=
      G.rowCodeRestriction_projection h right

/-- Equality of feature codes is exactly agreement on every retained row. -/
theorem rowCodeProjection_eq_iff
    (W : Submodule K (V →ₗ[K] K)) (left right : V) :
    G.rowCodeProjection W left = G.rowCodeProjection W right ↔
      ∀ row : W, row.1 left = row.1 right := by
  constructor
  · intro h row
    exact congrArg (fun code : G.RowCode W => code row) h
  · intro h
    ext row
    exact h row

/-- The original future-observer projection is the generic row-space projection. -/
theorem rowCodeProjection_future
    (state : V) :
    G.rowCodeProjection G.futureRowSpace state = G.project state := by
  ext row
  rfl

/--
Restriction commutes with the induced linear action whenever both nested row
spaces are stable under every source pullback.
-/
theorem rowCodeRestriction_linear_commutes
    {W₁ W₂ : Submodule K (V →ₗ[K] K)}
    (h : W₁ ≤ W₂)
    (stable₁ : G.RowPullbackStable W₁)
    (stable₂ : G.RowPullbackStable W₂)
    (action : Label) (code : G.RowCode W₂) :
    G.rowCodeRestriction h (G.rowCodeLinear W₂ stable₂ action code) =
      G.rowCodeLinear W₁ stable₁ action
        (G.rowCodeRestriction h code) := by
  ext row
  simp [rowCodeRestriction, rowSubspaceInclusion, rowCodeLinear,
    rowPullbackOn, LinearMap.dualMap_apply]

/-- Restriction carries the larger affine bias to the smaller affine bias. -/
theorem rowCodeRestriction_bias
    {W₁ W₂ : Submodule K (V →ₗ[K] K)}
    (h : W₁ ≤ W₂) (action : Label) :
    G.rowCodeRestriction h (G.rowCodeBias W₂ action) =
      G.rowCodeBias W₁ action := by
  ext row
  rfl

/--
The complete affine dynamics commute with row-space restriction. This is
the coarsening law for invariant affine observer codes, including offsets.
-/
theorem rowCodeRestriction_affine_commutes
    {W₁ W₂ : Submodule K (V →ₗ[K] K)}
    (h : W₁ ≤ W₂)
    (stable₁ : G.RowPullbackStable W₁)
    (stable₂ : G.RowPullbackStable W₂)
    (action : Label) (code : G.RowCode W₂) :
    G.rowCodeRestriction h
        (G.rowCodeAffineAction W₂ stable₂ action code) =
      G.rowCodeAffineAction W₁ stable₁ action
        (G.rowCodeRestriction h code) := by
  calc
    G.rowCodeRestriction h
        (G.rowCodeAffineAction W₂ stable₂ action code) =
      G.rowCodeRestriction h (G.rowCodeLinear W₂ stable₂ action code) +
        G.rowCodeRestriction h (G.rowCodeBias W₂ action) := by
          exact map_add (G.rowCodeRestriction h)
            (G.rowCodeLinear W₂ stable₂ action code)
            (G.rowCodeBias W₂ action)
    _ = G.rowCodeLinear W₁ stable₁ action
          (G.rowCodeRestriction h code) +
        G.rowCodeBias W₁ action := by
          rw [G.rowCodeRestriction_linear_commutes h stable₁ stable₂ action code,
            G.rowCodeRestriction_bias h action]
    _ = G.rowCodeAffineAction W₁ stable₁ action
          (G.rowCodeRestriction h code) := rfl

end AffineObserverSystem
end VLMath

-- The restriction map is dual to the canonical inclusion of row spaces.
