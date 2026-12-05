import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index

universe u v w

namespace VLMath

namespace InvariantOrbit

variable {G : Type u} [Monoid G]
variable {Source : Type v} [MulAction G Source]
variable {Target : Type w} [MulAction G Target]

/--
Two group elements are equivalent when they produce the same point from a
chosen source. This is the kernel relation of the orbit map
`g ↦ g • source`.
-/
def sourceOrbitKernel (source : Source) : Setoid G where
  r := fun left right => left • source = right • source
  iseqv := {
    refl := by
      intro element
      rfl
    symm := by
      intro left right h
      exact h.symm
    trans := by
      intro left middle right hLeft hRight
      exact hLeft.trans hRight
  }

/-- The set of points in the target orbit of a chosen target. -/
abbrev TargetOrbit (target : Target) : Type w :=
  Set.range fun element : G => element • target

/-- The target-orbit point associated with a group element. -/
def targetOrbitPoint (target : Target) (element : G) : TargetOrbit target :=
  ⟨element • target, ⟨element, rfl⟩⟩

/--
The source orbit kernel is compatible with a target exactly when every
coincidence in the source orbit is also a coincidence in the target orbit.
This is the precise condition for an orbit assignment to be well-defined.
-/
def KernelCompatible (source : Source) (target : Target) : Prop :=
  ∀ left right : G,
    left • source = right • source →
      left • target = right • target

/--
For group actions, kernel compatibility is equivalent to inclusion of
stabilizers: every symmetry fixing the source must also fix the target.
-/
def StabilizerIncluded [Group G] (source : Source) (target : Target) : Prop :=
  ∀ symmetry : G,
    symmetry • source = source →
      symmetry • target = target

/--
A kernel-compatible assignment descends to a function from source-orbit
classes into the target orbit. The codomain is restricted to the target
orbit, so no arbitrary values are assigned to unreachable target states.
-/
def descendOrbit
    (source : Source) (target : Target)
    (compatible : KernelCompatible source target) :
    Quotient (sourceOrbitKernel source) → TargetOrbit target :=
  Quotient.lift (targetOrbitPoint target) (by
    intro left right h
    apply Subtype.ext
    exact compatible left right h)

/-- The descended orbit map agrees with its defining assignment on representatives. -/
@[simp] theorem descendOrbit_mk
    (source : Source) (target : Target)
    (compatible : KernelCompatible source target)
    (element : G) :
    descendOrbit source target compatible
      (Quotient.mk (sourceOrbitKernel source) element) =
        targetOrbitPoint target element := by
  simp [descendOrbit]

/--
A function carrying each source-orbit representative to the corresponding
target-orbit point exists if and only if source-kernel coincidences are
respected by the target action.
-/
theorem exists_orbitFactor_iff_kernelCompatible
    (source : Source) (target : Target) :
    (∃ factor : Quotient (sourceOrbitKernel source) → TargetOrbit target,
      ∀ element : G,
        factor (Quotient.mk (sourceOrbitKernel source) element) =
          targetOrbitPoint target element) ↔
      KernelCompatible source target := by
  constructor
  · rintro ⟨factor, hFactor⟩ left right hSource
    have hClass :
        Quotient.mk (sourceOrbitKernel source) left =
          Quotient.mk (sourceOrbitKernel source) right :=
      Quotient.sound hSource
    calc
      left • target =
          (factor (Quotient.mk (sourceOrbitKernel source) left)).1 :=
        (congrArg Subtype.val (hFactor left)).symm
      _ = (factor (Quotient.mk (sourceOrbitKernel source) right)).1 :=
        congrArg Subtype.val (congrArg factor hClass)
      _ = right • target :=
        congrArg Subtype.val (hFactor right)
  · intro compatible
    refine ⟨descendOrbit source target compatible, ?_⟩
    intro element
    simp [descendOrbit]

/--
For group actions, the orbit-factor condition is equivalently the familiar
stabilizer-inclusion condition `Stab(source) ≤ Stab(target)`.
-/
theorem kernelCompatible_iff_stabilizerIncluded
    [Group G] (source : Source) (target : Target) :
    KernelCompatible source target ↔
      StabilizerIncluded source target := by
  constructor
  · intro compatible symmetry hFix
    exact compatible symmetry 1 (by simpa using hFix)
  · intro hStabilizer left right hSameSource
    have hFixSource : (right⁻¹ * left) • source = source := by
      calc
        (right⁻¹ * left) • source =
            right⁻¹ • (left • source) := by rw [mul_smul]
        _ = right⁻¹ • (right • source) := by rw [hSameSource]
        _ = source := by simp
    have hFixTarget := hStabilizer (right⁻¹ * left) hFixSource
    have hCancel : right * (right⁻¹ * left) = left := by
      calc
        right * (right⁻¹ * left) =
            (right * right⁻¹) * left := by rw [mul_assoc]
        _ = 1 * left := by simp
        _ = left := by simp
    calc
      left • target =
          (right * (right⁻¹ * left)) • target := by rw [hCancel]
      _ = right • ((right⁻¹ * left) • target) := by rw [mul_smul]
      _ = right • target := by rw [hFixTarget]


/--
For a finite orbit, stabilizer inclusion forces the target orbit cardinality
to divide the source orbit cardinality. This is the cardinal form of the
cyclic orbit-period rule used by NCI-001.
-/
theorem targetOrbit_ncard_dvd_sourceOrbit_ncard
    [Group G] (source : Source) (target : Target)
    (hStabilizer : StabilizerIncluded source target) :
    (MulAction.orbit G target).ncard ∣ (MulAction.orbit G source).ncard := by
  have hLe :
      MulAction.stabilizer G source ≤ MulAction.stabilizer G target := by
    intro symmetry hMem
    exact MulAction.mem_stabilizer_iff.mpr
      (hStabilizer symmetry (MulAction.mem_stabilizer_iff.mp hMem))
  rw [← MulAction.index_stabilizer G target,
    ← MulAction.index_stabilizer G source]
  exact Subgroup.index_dvd_of_le hLe

end InvariantOrbit
end VLMath
