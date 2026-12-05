import VLMath.Core.InvariantOrder
import Mathlib.Order.WellFounded

universe u v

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
A total transition cannot strictly decrease a well-founded rank everywhere
on a nonempty carrier. This useful sanity check prevents accidentally
declaring a halted transition system to be total.
-/
theorem not_strictlyDecreasing_total
    [LT Value]
    (wellFoundedRank : WellFounded (fun after before : Value => after < before))
    [Nonempty S.Carrier]
    (step : S.Carrier → S.Carrier)
    (hDecrease : ∀ source,
      I.value (step source) < I.value source) :
    False := by
  obtain ⟨source⟩ := ‹Nonempty S.Carrier›
  obtain ⟨n, hDisabled⟩ :=
    I.exists_disabled_index_of_strictDescent
      wellFoundedRank
      (fun _ => True)
      step
      (by intro state _; exact hDecrease state)
      (fun _ => source)
      (by intro; rfl)
  exact hDisabled True.intro

end InvariantSpec
end VLMath
