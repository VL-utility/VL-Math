import VLMath.Core.FutureObserver
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Span.Basic

universe uK uV uLabel uObserver

namespace VLMath

/--
A finite-action affine system over a field. Each action has a linear part
and a translation, while each observer is a linear functional on the source
state space.
-/
structure AffineObserverSystem
    (K : Type uK) (V : Type uV)
    (Label : Type uLabel) (Observer : Type uObserver)
    [Field K] [AddCommGroup V] [Module K V] where
  linearPart : Label → V →ₗ[K] V
  bias : Label → V
  observe : Observer → V →ₗ[K] K

namespace AffineObserverSystem

variable {K : Type uK} {V : Type uV}
variable {Label : Type uLabel} {Observer : Type uObserver}
variable [Field K] [AddCommGroup V] [Module K V]
variable (G : AffineObserverSystem K V Label Observer)

/-- The source carrier, viewed as a VL-Math structure. -/
def sourceStructure
    (_system : AffineObserverSystem K V Label Observer) : Structure where
  Carrier := V

/-- Apply one declared affine source action. -/
def sourceStep (action : Label) (state : V) : V :=
  G.linearPart action state + G.bias action

/-- Execute a finite action word from left to right. -/
def wordState
    (system : AffineObserverSystem K V Label Observer)
    (word : List Label) (initial : V) : V :=
  RepresentationFamily.actionWordIterate
    (S := system.sourceStructure)
    (fun (action : Label) (current : V) =>
      system.sourceStep action current) word initial

/-- The original linear observers as a representation family. -/
def representationFamily :
    RepresentationFamily G.sourceStructure Observer where
  component index :=
    { Code := K
      encode := G.observe index }

/-- The all-finite-future observer family for the declared affine actions. -/
def futureFamily :
    RepresentationFamily G.sourceStructure (List Label × Observer) :=
  G.representationFamily.actionFutureFamily
    (fun action state => G.sourceStep action state)

/-- Equality under every future action word and every original observer. -/
def futureIndistinguishable (x y : V) : Prop :=
  (G.futureFamily).indistinguishable x y

/-- The dual pullback of a covector by one linear action. -/
def covectorPullback (action : Label) :
    (V →ₗ[K] K) →ₗ[K] (V →ₗ[K] K) :=
  (G.linearPart action).dualMap

@[simp]
theorem covectorPullback_apply
    (action : Label) (row : V →ₗ[K] K) (state : V) :
    G.covectorPullback action row state =
      row (G.linearPart action state) := by
  exact LinearMap.dualMap_apply (G.linearPart action) row state

/--
Pull an observer covector through a finite action word. For a word
a :: rest, the source executes a first, so the resulting covector is the
pullback of the rest-word covector through the linear part of a.
-/
def wordPullback
    (system : AffineObserverSystem K V Label Observer) :
    List Label → (V →ₗ[K] K) → (V →ₗ[K] K)
  | [], row => row
  | action :: rest, row =>
      (system.wordPullback rest row).comp (system.linearPart action)

/-- Pullback of a future observer is the observer associated with a prefixed word. -/
theorem covectorPullback_wordPullback
    (action : Label) (word : List Label) (index : Observer) :
    G.covectorPullback action (G.wordPullback word (G.observe index)) =
      G.wordPullback (action :: word) (G.observe index) := by
  change (G.linearPart action).dualMap _ = _
  rw [LinearMap.dualMap_apply']
  rfl

/-- The set of all observer rows pulled back through finite action words. -/
def futureRowSet : Set (V →ₗ[K] K) :=
  Set.range fun pair : List Label × Observer =>
    G.wordPullback pair.1 (G.observe pair.2)

/--
The least dual subspace containing the declared observers and closed under
all finite action pullbacks. This is the affine analogue of the dual
Krylov/observable row-space closure in NCR-006.
-/
def futureRowSpace : Submodule K (V →ₗ[K] K) :=
  Submodule.span K G.futureRowSet

/-- Every finite-future observer row belongs to the generated row space. -/
theorem futureRow_mem (word : List Label) (index : Observer) :
    G.wordPullback word (G.observe index) ∈ G.futureRowSpace := by
  exact Submodule.subset_span ⟨(word, index), rfl⟩

/-- One-step pullback sends every generated future row back into the same span. -/
theorem covectorPullback_mem_futureRowSpace
    (action : Label) {row : V →ₗ[K] K}
    (hrow : row ∈ G.futureRowSpace) :
    G.covectorPullback action row ∈ G.futureRowSpace := by
  induction hrow using Submodule.span_induction with
  | mem row hmem =>
      rcases hmem with ⟨⟨word, index⟩, hrowEq⟩
      subst row
      rw [G.covectorPullback_wordPullback action word index]
      exact G.futureRow_mem (action :: word) index
  | zero =>
      exact G.futureRowSpace.zero_mem
  | add row₁ row₂ _ _ h₁ h₂ =>
      simpa [covectorPullback] using G.futureRowSpace.add_mem h₁ h₂
  | smul scalar row _ hrow =>
      simpa [covectorPullback] using G.futureRowSpace.smul_mem scalar hrow

/--
Leastness of the generated future-observable row space. Any dual subspace
that contains every present observer and is closed under every declared
action pullback must contain every finite future pullback, hence contains
the entire generated row space.
-/
theorem futureRowSpace_le
    (candidate : Submodule K (V →ₗ[K] K))
    (containsObserver :
      ∀ index, G.observe index ∈ candidate)
    (pullbackClosed :
      ∀ action row, row ∈ candidate →
        G.covectorPullback action row ∈ candidate) :
    G.futureRowSpace ≤ candidate := by
  apply Submodule.span_le.mpr
  intro row hrow
  rcases hrow with ⟨⟨word, index⟩, rfl⟩
  change G.wordPullback word (G.observe index) ∈ candidate
  induction word with
  | nil =>
      simpa [wordPullback] using containsObserver index
  | cons action rest ih =>
      have hPrefix := G.covectorPullback_wordPullback action rest index
      calc
        G.wordPullback (action :: rest) (G.observe index) ∈ candidate :=
          hPrefix ▸ pullbackClosed action
            (G.wordPullback rest (G.observe index)) ih

/--
The pullback action restricted to the future-observable row space. Its
well-definedness is exactly the closure property of that row space.
-/
def rowPullback (action : Label) :
    G.futureRowSpace →ₗ[K] G.futureRowSpace where
  toFun row :=
    ⟨G.covectorPullback action row.1,
      G.covectorPullback_mem_futureRowSpace action row.2⟩
  map_add' := by
    intro row₁ row₂
    apply Subtype.ext
    exact map_add (G.covectorPullback action) row₁.1 row₂.1
  map_smul' := by
    intro scalar row
    apply Subtype.ext
    exact map_smul (G.covectorPullback action) scalar row.1

/--
The observer-native feature code. It is the dual of the future-observable
row space: a source state is encoded by evaluating every retained covector.
-/
abbrev FeatureCode := G.futureRowSpace →ₗ[K] K

/-- Evaluate all future-observable covectors at a source state. -/
def project (state : V) : G.FeatureCode where
  toFun := fun row => row.1 state
  map_add' := by
    intro row₁ row₂
    rfl
  map_smul' := by
    intro scalar row
    rfl

/--
The linear part induced on observer-native feature codes. It is the dual
map of the restricted covector pullback.
-/
def quotientLinear (action : Label) :
    G.FeatureCode →ₗ[K] G.FeatureCode :=
  (G.rowPullback action).dualMap

/-- The affine offset induced on feature codes by the source bias. -/
def quotientBias (action : Label) : G.FeatureCode where
  toFun := fun row => row.1 (G.bias action)
  map_add' := by
    intro row₁ row₂
    rfl
  map_smul' := by
    intro scalar row
    rfl

/-- The exact affine transition induced on the observer-native feature code. -/
def quotientAction (action : Label) (code : G.FeatureCode) :
    G.FeatureCode :=
  G.quotientLinear action code + G.quotientBias action

/--
Intertwining theorem: projecting after a source affine transition equals
executing the induced affine transition on the observer-native code.
-/
theorem project_sourceStep (action : Label) (state : V) :
    G.project (G.sourceStep action state) =
      G.quotientAction action (G.project state) := by
  apply LinearMap.ext
  intro row
  simp [project, quotientAction, quotientLinear, quotientBias,
    rowPullback, covectorPullback, sourceStep]

/-- Decode an original observer from the observer-native feature code. -/
def observerDecoder (index : Observer) : G.FeatureCode →ₗ[K] K where
  toFun := fun code =>
    code ⟨G.observe index, G.futureRow_mem [] index⟩
  map_add' := by
    intro code₁ code₂
    rfl
  map_smul' := by
    intro scalar code
    rfl

/-- Every original observer factors exactly through the feature code. -/
theorem observerDecoder_project (index : Observer) (state : V) :
    G.observerDecoder index (G.project state) =
      G.observe index state := rfl

/-- The affine transition preserves differences through its linear part. -/
theorem sourceStep_sub (action : Label) (x y : V) :
    G.sourceStep action x - G.sourceStep action y =
      G.linearPart action (x - y) := by
  simp [sourceStep, map_sub]

/--
The difference between two future observer outputs is evaluation of the
corresponding pulled-back covector on the original state difference.
Affine biases therefore disappear from the future-observability relation.
-/
theorem word_observation_sub
    (word : List Label) (index : Observer) (x y : V) :
    G.observe index (G.wordState word x) -
      G.observe index (G.wordState word y) =
        G.wordPullback word (G.observe index) (x - y) := by
  induction word generalizing x y with
  | nil =>
      change G.observe index x - G.observe index y =
        G.observe index (x - y)
      exact (G.observe index).map_sub x y
  | cons action rest ih =>
      change
        G.observe index (G.wordState rest (G.sourceStep action x)) -
          G.observe index (G.wordState rest (G.sourceStep action y)) =
        G.wordPullback rest (G.observe index)
          (G.linearPart action (x - y))
      rw [ih (G.sourceStep action x) (G.sourceStep action y)]
      rw [G.sourceStep_sub]

/-- The affine family future kernel is exactly future-output agreement. -/
theorem futureIndistinguishable_iff
    (x y : V) :
    G.futureIndistinguishable x y ↔
      ∀ word index,
        G.observe index (G.wordState word x) =
          G.observe index (G.wordState word y) := by
  constructor
  · intro h word index
    have h' := h (word, index)
    change
      G.observe index
        (RepresentationFamily.actionWordIterate
          (S := G.sourceStructure)
          (fun action current => G.sourceStep action current) word x) =
      G.observe index
        (RepresentationFamily.actionWordIterate
          (S := G.sourceStructure)
          (fun action current => G.sourceStep action current) word y) at h'
    exact h'
  · intro h pair
    have h' := h pair.1 pair.2
    change
      (G.observe pair.2)
        (RepresentationFamily.actionWordIterate
          (S := G.sourceStructure)
          (fun action current => G.sourceStep action current) pair.1 x) =
      (G.observe pair.2)
        (RepresentationFamily.actionWordIterate
          (S := G.sourceStructure)
          (fun action current => G.sourceStep action current) pair.1 y) at h'
    simpa [wordState] using h'

/--
The feature projection is exactly the all-finite-future observation
quotient: two source states have the same code iff no finite action word
and no original observer distinguishes them.
-/
theorem project_eq_iff_futureIndistinguishable
    (x y : V) :
    G.project x = G.project y ↔ G.futureIndistinguishable x y := by
  rw [G.futureIndistinguishable_iff]
  constructor
  · intro h word index
    let row := G.wordPullback word (G.observe index)
    have hrow : row ∈ G.futureRowSpace :=
      G.futureRow_mem word index
    have hEval :
        G.project x ⟨row, hrow⟩ = G.project y ⟨row, hrow⟩ :=
      congrArg (fun code : G.FeatureCode => code ⟨row, hrow⟩) h
    have hEval' : row x = row y := by
      simpa [project] using hEval
    have hRow : row (x - y) = 0 := by
      calc
        row (x - y) = row x - row y := map_sub row x y
        _ = 0 := sub_eq_zero.mpr hEval'
    have hDifference := G.word_observation_sub word index x y
    rw [hRow] at hDifference
    exact sub_eq_zero.mp hDifference
  · intro h
    apply LinearMap.ext
    intro code
    rcases code with ⟨row, hrow⟩
    change row x = row y
    induction hrow using Submodule.span_induction with
    | mem covector hmem =>
        rcases hmem with ⟨⟨word, index⟩, hrowEq⟩
        subst covector
        have hOutputs := h word index
        have hDifference := G.word_observation_sub word index x y
        have hRow : G.wordPullback word (G.observe index) (x - y) = 0 := by
          rw [← hDifference, sub_eq_zero.mpr hOutputs]
        have hMap :=
          (G.wordPullback word (G.observe index)).map_sub x y
        rw [hRow] at hMap
        exact sub_eq_zero.mp hMap.symm
    | zero =>
        simp
    | add covector₁ covector₂ _ _ h₁ h₂ =>
        simp [h₁, h₂]
    | smul scalar covector _ hrow =>
        simp [hrow]

/--
The dual of a finite-dimensional vector space is finite-dimensional. We
state this helper explicitly because the observer-native code is itself
the dual of a generated subspace.
-/
theorem dual_finiteDimensional
    (W : Type*) [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] :
    FiniteDimensional K (W →ₗ[K] K) := by
  classical
  let basis := Module.Basis.ofVectorSpace K W
  exact basis.dualBasis.finiteDimensional_of_finite

/-- Finite-dimensionality of the generated future-observable row space. -/
theorem futureRowSpace_finiteDimensional
    [FiniteDimensional K V] :
    FiniteDimensional K G.futureRowSpace := by
  letI : FiniteDimensional K (V →ₗ[K] K) :=
    dual_finiteDimensional (K := K) V
  infer_instance

/-- The observer-native feature code is finite-dimensional whenever V is. -/
theorem featureCode_finiteDimensional
    [FiniteDimensional K V] :
    FiniteDimensional K G.FeatureCode := by
  letI : FiniteDimensional K G.futureRowSpace :=
    G.futureRowSpace_finiteDimensional
  exact dual_finiteDimensional (K := K) G.futureRowSpace

end AffineObserverSystem
end VLMath
