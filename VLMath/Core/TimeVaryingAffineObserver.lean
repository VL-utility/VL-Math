import VLMath.Core.TimeVaryingFutureObserver
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

universe uK uV uIndex uTime

namespace VLMath

/--
A time-varying affine source with time-varying linear observers.

At each time t, the source advances by x ↦ A_t x + b_t, the next
observation frame is selected by next(t), and observer i is the covector
observe(t,i). The source carrier and scalar field remain fixed.
-/
structure TimeVaryingAffineObserverSystem
    (K : Type uK) (V : Type uV)
    (Index : Type uIndex) (Time : Type uTime)
    [Field K] [AddCommGroup V] [Module K V] where
  next : Time → Time
  linearPart : Time → V →ₗ[K] V
  bias : Time → V
  observe : Time → Index → V →ₗ[K] K

namespace TimeVaryingAffineObserverSystem

variable {K : Type uK} {V : Type uV}
variable {Index : Type uIndex} {Time : Type uTime}
variable [Field K] [AddCommGroup V] [Module K V]
variable (G : TimeVaryingAffineObserverSystem K V Index Time)

/-- Regard the fixed affine source carrier as a VL-Math structure. -/
def sourceStructure (G : TimeVaryingAffineObserverSystem K V Index Time) : Structure where
  Carrier := V

/-- The affine source transition active at time t. -/
def sourceStep (time : Time) (state : V) : V :=
  G.linearPart time state + G.bias time

/-- The representation family active at each time. -/
def representationEvolution :
    RepresentationFamilyEvolution.{uV, uK, uIndex, uTime}
      G.sourceStructure Index Time where
  family := fun time =>
    { component := fun index =>
        { Code := K
          encode := G.observe time index } }
  next := G.next
  step := G.sourceStep

/-- Time at the n-th future observation horizon. -/
def futureTime (G : TimeVaryingAffineObserverSystem K V Index Time)
    (horizon : Nat) (time : Time) : Time :=
  G.representationEvolution.futureTime horizon time

/-- Source state after n scheduled affine transitions. -/
def futureState (G : TimeVaryingAffineObserverSystem K V Index Time) :
    Nat → Time → V → V
  | 0, _time, state => state
  | horizon + 1, time, state =>
      G.futureState horizon (G.next time) (G.sourceStep time state)

/-- The linear part of the n-step scheduled source trajectory. -/
def futureLinearPart (G : TimeVaryingAffineObserverSystem K V Index Time) :
    Nat → Time → V →ₗ[K] V
  | 0, _time => LinearMap.id
  | horizon + 1, time =>
      (G.futureLinearPart horizon (G.next time)).comp
        (G.linearPart time)

/-- The accumulated affine translation after n scheduled steps. -/
def futureBias (G : TimeVaryingAffineObserverSystem K V Index Time) :
    Nat → Time → V
  | 0, _time => 0
  | horizon + 1, time =>
      G.futureLinearPart horizon (G.next time) (G.bias time) +
        G.futureBias horizon (G.next time)

/-- The future pullback of observer i at horizon n is a source covector. -/
def futureRow (horizon : Nat) (time : Time) (index : Index) :
    V →ₗ[K] K :=
  (G.observe (G.futureTime horizon time) index).comp
    (G.futureLinearPart horizon time)

/-- The set of all finite-future observation rows at time t. -/
def futureRowSet (time : Time) : Set (V →ₗ[K] K) :=
  Set.range fun horizonAndIndex : Nat × Index =>
    G.futureRow horizonAndIndex.1 time horizonAndIndex.2

/--
The time-indexed future-observable row space. It is the span of the linear
parts of all observations along the scheduled affine trajectory.
-/
def futureRowSpace (time : Time) :
    Submodule K (V →ₗ[K] K) :=
  Submodule.span K (G.futureRowSet time)

/-- Every finite-future observer row belongs to its generated row space. -/
theorem futureRow_mem (horizon : Nat) (time : Time) (index : Index) :
    G.futureRow horizon time index ∈ G.futureRowSpace time :=
  Submodule.subset_span ⟨(horizon, index), rfl⟩

/-- The future time schedule commutes with shifting the starting frame. -/
theorem futureTime_shift (horizon : Nat) (time : Time) :
    G.futureTime horizon (G.next time) =
      G.futureTime (horizon + 1) time := by
  rfl

/-- The future linear map shifts by precomposition with the current step. -/
theorem futureLinearPart_shift (horizon : Nat) (time : Time) :
    (G.futureLinearPart horizon (G.next time)).comp (G.linearPart time) =
      G.futureLinearPart (horizon + 1) time := by
  rfl

/-- The affine difference law removes the time-local translation. -/
theorem sourceStep_sub (time : Time) (x y : V) :
    G.sourceStep time x - G.sourceStep time y =
      G.linearPart time (x - y) := by
  simp [sourceStep, map_sub]

/--
The difference of two n-step trajectories is obtained by applying the
scheduled n-step linear part to the original difference.
-/
theorem futureState_sub (horizon : Nat) (time : Time) (x y : V) :
    G.futureState horizon time x - G.futureState horizon time y =
      G.futureLinearPart horizon time (x - y) := by
  induction horizon generalizing time x y with
  | zero =>
      simp [futureState, futureLinearPart]
  | succ horizon ih =>
      change
        G.futureState horizon (G.next time) (G.sourceStep time x) -
          G.futureState horizon (G.next time) (G.sourceStep time y) =
        G.futureLinearPart horizon (G.next time)
          (G.linearPart time (x - y))
      rw [ih, G.sourceStep_sub]

/--
The full affine trajectory decomposes into its linear part and accumulated
translation. This is useful for reconstructing future observer outputs from
the quotient code.
-/
theorem futureState_affine (horizon : Nat) (time : Time) (state : V) :
    G.futureState horizon time state =
      G.futureLinearPart horizon time state + G.futureBias horizon time := by
  induction horizon generalizing time state with
  | zero =>
      simp [futureState, futureLinearPart, futureBias]
  | succ horizon ih =>
      simp only [futureState, futureLinearPart, futureBias]
      rw [ih]
      simp [sourceStep, map_add, add_assoc]

/--
The difference between two scheduled future observations is evaluation of the
corresponding pulled-back row on the original state difference. Affine
translations therefore disappear from the kernel calculation.
-/
theorem futureObservation_sub
    (horizon : Nat) (time : Time) (index : Index) (x y : V) :
    G.observe (G.futureTime horizon time) index
        (G.futureState horizon time x) -
      G.observe (G.futureTime horizon time) index
        (G.futureState horizon time y) =
      G.futureRow horizon time index (x - y) := by
  calc
    _ = G.observe (G.futureTime horizon time) index
          (G.futureState horizon time x - G.futureState horizon time y) := by
      exact ((G.observe (G.futureTime horizon time) index).map_sub _ _).symm
    _ = G.observe (G.futureTime horizon time) index
          (G.futureLinearPart horizon time (x - y)) := by
      rw [G.futureState_sub]
    _ = G.futureRow horizon time index (x - y) := rfl

def covectorPullback (time : Time) :
    (V →ₗ[K] K) →ₗ[K] (V →ₗ[K] K) :=
  (G.linearPart time).dualMap

@[simp]
theorem covectorPullback_apply
    (time : Time) (row : V →ₗ[K] K) (state : V) :
    G.covectorPullback time row state =
      row (G.linearPart time state) := by
  exact LinearMap.dualMap_apply (G.linearPart time) row state

/--
Pullback from the next frame's future row at horizon n is exactly the
current frame's future row at horizon n+1.
-/
theorem covectorPullback_futureRow
    (time : Time) (horizon : Nat) (index : Index) :
    G.covectorPullback time
        (G.futureRow horizon (G.next time) index) =
      G.futureRow (horizon + 1) time index := by
  apply LinearMap.ext
  intro state
  rw [G.covectorPullback_apply]
  change
    G.observe (G.futureTime horizon (G.next time)) index
        (G.futureLinearPart horizon (G.next time)
          (G.linearPart time state)) =
      G.observe (G.futureTime (horizon + 1) time) index
        (G.futureLinearPart (horizon + 1) time state)
  rw [← LinearMap.comp_apply]
  rw [G.futureTime_shift, G.futureLinearPart_shift]

/--
The next-frame future row space pulls back into the current-frame future
row space. This is the key time-varying affine observability recursion.
-/
theorem covectorPullback_mem_futureRowSpace
    (time : Time) {row : V →ₗ[K] K}
    (hrow : row ∈ G.futureRowSpace (G.next time)) :
    G.covectorPullback time row ∈ G.futureRowSpace time := by
  induction hrow using Submodule.span_induction with
  | mem row hmem =>
      rcases hmem with ⟨⟨horizon, index⟩, hrowEq⟩
      subst row
      rw [G.covectorPullback_futureRow]
      exact G.futureRow_mem (horizon + 1) time index
  | zero =>
      exact (G.covectorPullback time).map_zero ▸
        (G.futureRowSpace time).zero_mem
  | add row₁ row₂ _ _ h₁ h₂ =>
      simpa [covectorPullback] using
        (G.futureRowSpace time).add_mem h₁ h₂
  | smul scalar row _ hrow =>
      simpa [covectorPullback] using
        (G.futureRowSpace time).smul_mem scalar hrow

/--
The restricted dual pullback maps the next frame's generated row space into
the current frame's row space.
-/
def rowPullbackOn (time : Time) :
    G.futureRowSpace (G.next time) →ₗ[K] G.futureRowSpace time where
  toFun row :=
    ⟨G.covectorPullback time row.1,
      G.covectorPullback_mem_futureRowSpace time row.2⟩
  map_add' := by
    intro row₁ row₂
    apply Subtype.ext
    exact map_add (G.covectorPullback time) row₁.1 row₂.1
  map_smul' := by
    intro scalar row
    apply Subtype.ext
    exact map_smul (G.covectorPullback time) scalar row.1

/-- The observer-native feature code at time t is the dual of its row space. -/
abbrev FeatureCode (time : Time) :=
  G.futureRowSpace time →ₗ[K] K

/-- Evaluate every future-observable row at a source state. -/
def project (time : Time) (state : V) : G.FeatureCode time where
  toFun := fun row => row.1 state
  map_add' := by
    intro row₁ row₂
    rfl
  map_smul' := by
    intro scalar row
    rfl

/--
The linear quotient transition is the dual of the restricted covector
pullback. Its direction is from the current feature code to the next one.
-/
def quotientLinear (time : Time) :
    G.FeatureCode time →ₗ[K] G.FeatureCode (G.next time) :=
  (G.rowPullbackOn time).dualMap

/-- The affine offset on the next feature code is evaluation at the source bias. -/
def quotientBias (time : Time) : G.FeatureCode (G.next time) where
  toFun := fun row => row.1 (G.bias time)
  map_add' := by
    intro row₁ row₂
    rfl
  map_smul' := by
    intro scalar row
    rfl

/-- The exact time-varying affine map induced on observer-native feature codes. -/
def quotientAction (time : Time) (code : G.FeatureCode time) :
    G.FeatureCode (G.next time) :=
  G.quotientLinear time code + G.quotientBias time

/--
The affine quotient transition commutes exactly with source execution:
projecting after the time-t source step equals the induced affine map between
the current and next future-observer feature codes.
-/
theorem project_sourceStep (time : Time) (state : V) :
    G.project (G.next time) (G.sourceStep time state) =
      G.quotientAction time (G.project time state) := by
  apply LinearMap.ext
  intro row
  simp [project, quotientAction, quotientLinear, quotientBias,
    rowPullbackOn, covectorPullback, sourceStep,
    LinearMap.dualMap_apply]

/-- The abstract evolving future kernel of the associated representation family. -/
def futureIndistinguishable (time : Time) (x y : V) : Prop :=
  (G.representationEvolution.futureFamily time).indistinguishable x y

/-- The local time recursion agrees with the generic evolution schedule. -/
theorem futureTime_eq_evolution (horizon : Nat) (time : Time) :
    G.futureTime horizon time =
      G.representationEvolution.futureTime horizon time := by
  rfl

/-- The local affine trajectory agrees with the generic representation evolution. -/
theorem futureState_eq_evolution
    (horizon : Nat) (time : Time) (state : V) :
    G.futureState horizon time state =
      G.representationEvolution.futureState horizon time state := by
  induction horizon generalizing time state with
  | zero => rfl
  | succ horizon ih =>
      change
        G.futureState horizon (G.next time) (G.sourceStep time state) =
          G.representationEvolution.futureState horizon (G.next time)
            (G.sourceStep time state)
      exact ih (G.next time) (G.sourceStep time state)

/--
The abstract future kernel is exactly equality of every scheduled future
observer output. This is the representation-family bridge used below.
-/
theorem futureIndistinguishable_iff
    (time : Time) (x y : V) :
    G.futureIndistinguishable time x y ↔
      ∀ horizon index,
        G.observe (G.futureTime horizon time) index
            (G.futureState horizon time x) =
          G.observe (G.futureTime horizon time) index
            (G.futureState horizon time y) := by
  simpa [futureIndistinguishable, representationEvolution,
    G.futureTime_eq_evolution, G.futureState_eq_evolution] using
    (RepresentationFamilyEvolution.futureIndistinguishable_iff
      (E := G.representationEvolution) time x y)

/--
Future indistinguishability is equivalent to annihilation of the original
state difference by every covector in the time-indexed future row space.
Affine translations disappear from the difference, while the time-varying
linear pullbacks determine exactly which distinctions remain observable.
-/
theorem futureIndistinguishable_iff_rows_annihilate
    (time : Time) (x y : V) :
    G.futureIndistinguishable time x y ↔
      ∀ row : G.futureRowSpace time, row.1 (x - y) = 0 := by
  rw [G.futureIndistinguishable_iff]
  constructor
  · intro h row
    rcases row with ⟨covector, hrow⟩
    change covector (x - y) = 0
    induction hrow using Submodule.span_induction with
    | mem covector hmem =>
        rcases hmem with ⟨⟨horizon, index⟩, hrowEq⟩
        subst covector
        have hOutput := h horizon index
        have hDifference :=
          G.futureObservation_sub horizon time index x y
        rw [sub_eq_zero.mpr hOutput] at hDifference
        exact hDifference.symm
    | zero =>
        simp
    | add row₁ row₂ _ _ h₁ h₂ =>
        simp [map_add, h₁, h₂]
    | smul scalar row _ hrow =>
        simp [map_smul, hrow]
  · intro h horizon index
    have hRow :
        G.futureRow horizon time index (x - y) = 0 :=
      h ⟨G.futureRow horizon time index,
        G.futureRow_mem horizon time index⟩
    have hDifference :=
      G.futureObservation_sub horizon time index x y
    calc
      G.observe (G.futureTime horizon time) index
          (G.futureState horizon time x) =
        G.observe (G.futureTime horizon time) index
          (G.futureState horizon time y) := by
            apply sub_eq_zero.mp
            calc
              G.observe (G.futureTime horizon time) index
                  (G.futureState horizon time x) -
                G.observe (G.futureTime horizon time) index
                  (G.futureState horizon time y) =
                G.futureRow horizon time index (x - y) := hDifference
              _ = 0 := hRow

/--
The feature projection is exactly the evolving future-observation quotient:
two source states have equal codes iff every scheduled future observer
produces equal outputs.
-/
theorem project_eq_iff_futureIndistinguishable
    (time : Time) (x y : V) :
    G.project time x = G.project time y ↔
      G.futureIndistinguishable time x y := by
  rw [G.futureIndistinguishable_iff_rows_annihilate]
  constructor
  · intro h row
    have hEval : row.1 x = row.1 y :=
      congrArg (fun code : G.FeatureCode time => code row) h
    rw [map_sub, hEval, sub_self]
  · intro h
    apply LinearMap.ext
    intro row
    have hZero := h row
    have hSub := row.1.map_sub x y
    rw [hZero] at hSub
    exact sub_eq_zero.mp hSub.symm

/--
Every finite-future observer output factors through the feature code as a
linear code evaluation plus a known affine offset accumulated along the
scheduled source trajectory.
-/
theorem futureObservation_factors
    (horizon : Nat) (time : Time) (index : Index) (state : V) :
    G.observe (G.futureTime horizon time) index
        (G.futureState horizon time state) =
      G.project time state
          ⟨G.futureRow horizon time index,
            G.futureRow_mem horizon time index⟩ +
        G.observe (G.futureTime horizon time) index
          (G.futureBias horizon time) := by
  rw [G.futureState_affine]
  simp [project, futureRow, LinearMap.comp_apply, map_add]

/--
The dual of a finite-dimensional vector space is finite-dimensional.
-/
theorem dual_finiteDimensional
    (W : Type*) [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] :
    FiniteDimensional K (W →ₗ[K] K) := by
  classical
  let basis := Module.Basis.ofVectorSpace K W
  exact basis.dualBasis.finiteDimensional_of_finite

/-- The generated future-observable row space is finite-dimensional when V is. -/
theorem futureRowSpace_finiteDimensional
    [FiniteDimensional K V] (time : Time) :
    FiniteDimensional K (G.futureRowSpace time) := by
  letI : FiniteDimensional K (V →ₗ[K] K) :=
    dual_finiteDimensional (K := K) V
  infer_instance

/--
If the source vector space is finite-dimensional, every time-indexed
future-observer feature code is finite-dimensional as well.
-/
theorem featureCode_finiteDimensional
    [FiniteDimensional K V] (time : Time) :
    FiniteDimensional K (G.FeatureCode time) := by
  letI : FiniteDimensional K (G.futureRowSpace time) :=
    G.futureRowSpace_finiteDimensional time
  exact dual_finiteDimensional (K := K) (G.futureRowSpace time)

end TimeVaryingAffineObserverSystem

end VLMath
