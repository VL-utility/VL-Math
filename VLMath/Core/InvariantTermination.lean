import VLMath.Core.InvariantOrder
import Mathlib.Order.WellFounded
import Mathlib.Data.Nat.Find

universe u v w wIndex

namespace VLMath

namespace InvariantSpec

variable {S : Structure.{u}} {Value : Type v}
variable (I : InvariantSpec S Value)

/--
A transition strictly decreases an invariant on every state where the
processor is enabled. The predicate is explicit so halted states need not
have a meaningful outgoing transition.
-/
def StrictlyDecreasesWhen
    [LT Value]
    (enabled : S.Carrier → Prop)
    (step : S.Carrier → S.Carrier) : Prop :=
  ∀ source, enabled source →
    I.value (step source) < I.value source

/--
Well-founded strict descent guarantees that every execution trace eventually
reaches a disabled state.

The trace need only follow the declared transition while enabled. The rank
may range over any type whose strict relation is well-founded; no numeric
bound or finite source-state assumption is required.
-/
theorem exists_disabled_index_of_strictDescent
    [LT Value]
    (wellFoundedRank : WellFounded (fun after before : Value => after < before))
    (enabled : S.Carrier → Prop)
    (step : S.Carrier → S.Carrier)
    (hDecrease : I.StrictlyDecreasesWhen enabled step)
    (trace : Nat → S.Carrier)
    (hTrace : ∀ n, enabled (trace n) →
      trace (n + 1) = step (trace n)) :
    ∃ n, ¬ enabled (trace n) := by
  classical
  by_contra hNeverHalted
  have hEnabled : ∀ n, enabled (trace n) := by
    intro n
    by_contra hDisabled
    exact hNeverHalted ⟨n, hDisabled⟩
  have hDescending :
      ∀ n, I.value (trace (n + 1)) < I.value (trace n) := by
    intro n
    rw [hTrace n (hEnabled n)]
    exact hDecrease (trace n) (hEnabled n)
  exact
    (wellFounded_iff_isEmpty_descending_chain.mp wellFoundedRank).false
      ⟨fun n => I.value (trace n), hDescending⟩

/--
Strict well-founded descent has a first disabled index. Every earlier trace
state is enabled, which allows safety and resource contracts to be propagated
exactly along the valid prefix.
-/
theorem exists_first_disabled_index_of_strictDescent
    [LT Value]
    (wellFoundedRank : WellFounded (fun after before : Value => after < before))
    (enabled : S.Carrier → Prop)
    (step : S.Carrier → S.Carrier)
    (hDecrease : I.StrictlyDecreasesWhen enabled step)
    (trace : Nat → S.Carrier)
    (hTrace : ∀ n, enabled (trace n) →
      trace (n + 1) = step (trace n)) :
    ∃ stop, ¬ enabled (trace stop) ∧
      ∀ m < stop, enabled (trace m) := by
  classical
  obtain ⟨someStop, hSomeStop⟩ :=
    I.exists_disabled_index_of_strictDescent
      wellFoundedRank enabled step hDecrease trace hTrace
  let stops : Nat → Prop := fun n => ¬ enabled (trace n)
  have hStops : ∃ n, stops n := ⟨someStop, hSomeStop⟩
  let stop := Nat.find hStops
  have hStop : ¬ enabled (trace stop) := Nat.find_spec hStops
  have hEarlierEnabled : ∀ m < stop, enabled (trace m) := by
    intro m hlt
    have hNotStopped : ¬ stops m := Nat.find_min hStops hlt
    exact Classical.byContradiction hNotStopped
  exact ⟨stop, hStop, hEarlierEnabled⟩

/--
The first disabled state is reached without increasing any coordinate of a
declared Pareto cost invariant.

This combines well-founded rank descent with componentwise resource
monotonicity. The resource proof applies only along the enabled prefix, so
the processor's post-halt behavior is intentionally irrelevant.
-/
theorem exists_first_disabled_with_paretoBound
    [LT Value]
    {Index : Type wIndex} {Cost : Type w} [Preorder Cost]
    (wellFoundedRank : WellFounded (fun after before : Value => after < before))
    (Costs : InvariantSpec S (Index → Cost))
    (enabled : S.Carrier → Prop)
    (step : S.Carrier → S.Carrier)
    (hDecrease : I.StrictlyDecreasesWhen enabled step)
    (hPareto : ∀ source, enabled source →
      ∀ index, Costs.value (step source) index ≤ Costs.value source index)
    (trace : Nat → S.Carrier)
    (hTrace : ∀ n, enabled (trace n) →
      trace (n + 1) = step (trace n)) :
    ∃ stop, ¬ enabled (trace stop) ∧
      ∀ index, Costs.value (trace stop) index ≤ Costs.value (trace 0) index := by
  classical
  obtain ⟨stop, hStop, hEarlierEnabled⟩ :=
    I.exists_first_disabled_index_of_strictDescent
      wellFoundedRank enabled step hDecrease trace hTrace
  have hCostPrefix :
      ∀ m, m ≤ stop →
        ∀ index, Costs.value (trace m) index ≤ Costs.value (trace 0) index := by
    intro m
    induction m with
    | zero =>
        intro _ index
        exact le_rfl
    | succ m ih =>
        intro hBound index
        have hEnabled : enabled (trace m) :=
          hEarlierEnabled m (Nat.lt_of_succ_le hBound)
        calc
          Costs.value (trace (m + 1)) index =
              Costs.value (step (trace m)) index := by
                rw [hTrace m hEnabled]
          _ ≤ Costs.value (trace m) index :=
            hPareto (trace m) hEnabled index
          _ ≤ Costs.value (trace 0) index :=
            ih (Nat.le_of_succ_le hBound) index
  exact ⟨stop, hStop, hCostPrefix stop le_rfl⟩


end InvariantSpec
end VLMath
