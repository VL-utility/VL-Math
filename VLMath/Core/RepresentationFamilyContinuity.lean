import VLMath.Core.RepresentationFamilyEvolution
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Equiv.Defs

universe u v wIndex wTime

namespace VLMath

namespace RepresentationFamilyEvolution

variable {S : Structure.{u}} {Index : Type wIndex} {Time : Type wTime}
variable (E : RepresentationFamilyEvolution.{u, v, wIndex, wTime} S Index Time)

/--
A time-indexed evolution reflects indistinguishability at time t when any
pair of successor states identified by the next representation family was
already identified by the current family.
-/
def kernelReflecting (time : Time) : Prop :=
  ∀ x y,
    (E.family (E.next time)).indistinguishable
      (E.step time x) (E.step time y) →
    (E.family time).indistinguishable x y

/--
The source transition transports the current representation-family kernel
exactly onto the next kernel.

This is stronger than kernel compatibility: it requires both preservation
and reflection of indistinguishability. It is the quotient-level condition
for the transition to lose no distinctions and invent no distinctions.
-/
def kernelEquivalentAlongStep (time : Time) : Prop :=
  ∀ x y,
    (E.family time).indistinguishable x y ↔
      (E.family (E.next time)).indistinguishable
        (E.step time x) (E.step time y)

/-- Exact kernel transport is equivalent to preservation plus reflection. -/
theorem kernelEquivalentAlongStep_iff
    (time : Time) :
    E.kernelEquivalentAlongStep time ↔
      E.kernelCompatible time ∧ E.kernelReflecting time := by
  constructor
  · intro exactKernel
    constructor
    · intro x y hxy
      exact (exactKernel x y).mp hxy
    · intro x y hxy
      exact (exactKernel x y).mpr hxy
  · rintro ⟨preserves, reflects⟩ x y
    exact ⟨preserves x y, reflects x y⟩

/--
The quotient transition is injective exactly when the source transition
reflects the next-time representation kernel.

Thus injectivity of the abstract state transition is not assumed at the code
level: the exact requirement is that no two current quotient classes collapse
into one next-time class.
-/
theorem quotientStep_injective_iff_kernelReflecting
    (time : Time)
    (compatible : E.kernelCompatible time) :
    Function.Injective (E.quotientStep time compatible) ↔
      E.kernelReflecting time := by
  constructor
  · intro injective x y hNext
    have hMapped :
        E.quotientStep time compatible
            (Quotient.mk (E.family time).setoid x) =
          E.quotientStep time compatible
            (Quotient.mk (E.family time).setoid y) := by
      rw [ E.quotientStep_mk time compatible x
         , E.quotientStep_mk time compatible y ]
      exact Quotient.sound hNext
    have hSource := injective hMapped
    exact Quotient.exact hSource
  · intro reflects left right hEqual
    induction left using Quotient.inductionOn with
    | _ x =>
      induction right using Quotient.inductionOn with
      | _ y =>
        apply Quotient.sound
        apply reflects
        rw [ E.quotientStep_mk time compatible x
           , E.quotientStep_mk time compatible y ] at hEqual
        exact Quotient.exact hEqual

/--
If the source transition is surjective, its induced quotient transition is
surjective. Source surjectivity is sufficient, though not necessary, because
distinct source states may already belong to the same quotient class.
-/
theorem quotientStep_surjective_of_step_surjective
    (time : Time)
    (compatible : E.kernelCompatible time)
    (stepSurjective : Function.Surjective (E.step time)) :
    Function.Surjective (E.quotientStep time compatible) := by
  intro target
  induction target using Quotient.inductionOn with
  | _ targetSource =>
    obtain ⟨source, hStep⟩ := stepSurjective targetSource
    refine ⟨Quotient.mk (E.family time).setoid source, ?_⟩
    rw [E.quotientStep_mk time compatible source, hStep]

/--
Exact kernel transport plus source-transition surjectivity makes the induced
transition between information quotients bijective.
-/
theorem quotientStep_bijective_of_kernelEquivalentAlongStep
    (time : Time)
    (kernelEquivalent : E.kernelEquivalentAlongStep time)
    (stepSurjective : Function.Surjective (E.step time)) :
    Function.Bijective
      (E.quotientStep time (fun x y h => (kernelEquivalent x y).mp h)) := by
  let compatible : E.kernelCompatible time :=
    fun x y h => (kernelEquivalent x y).mp h
  change Function.Bijective (E.quotientStep time compatible)
  constructor
  · apply (E.quotientStep_injective_iff_kernelReflecting
      time compatible).2
    intro x y h
    exact (kernelEquivalent x y).mpr h
  · exact E.quotientStep_surjective_of_step_surjective
      time compatible stepSurjective

/--
The quotient-level structural transport equivalence induced by exact kernel
transport and a surjective source transition.
-/
noncomputable def quotientEquivOfKernelEquivalentAlongStep
    (time : Time)
    (kernelEquivalent : E.kernelEquivalentAlongStep time)
    (stepSurjective : Function.Surjective (E.step time)) :
    (E.family time).sourceQuotient ≃
      (E.family (E.next time)).sourceQuotient :=
  Equiv.ofBijective
    (E.quotientStep time (fun x y h => (kernelEquivalent x y).mp h))
    (E.quotientStep_bijective_of_kernelEquivalentAlongStep
      time kernelEquivalent stepSurjective)

/-- The quotient equivalence agrees with the source transition on representatives. -/
theorem quotientEquivOfKernelEquivalentAlongStep_mk
    (time : Time)
    (kernelEquivalent : E.kernelEquivalentAlongStep time)
    (stepSurjective : Function.Surjective (E.step time))
    (source : S.Carrier) :
    E.quotientEquivOfKernelEquivalentAlongStep
        time kernelEquivalent stepSurjective
        (Quotient.mk (E.family time).setoid source) =
      Quotient.mk (E.family (E.next time)).setoid (E.step time source) :=
  E.quotientStep_mk time
    (fun x y h => (kernelEquivalent x y).mp h) source

end RepresentationFamilyEvolution
end VLMath
