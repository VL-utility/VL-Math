import Mathlib.GroupTheory.Index

universe u v w

namespace VLMath

namespace InvariantOrbit

section General

variable {G : Type u} [Monoid G]
variable {Source : Type v} [MulAction G Source]
variable {Target : Type w} [MulAction G Target]

/--
Two acting elements are equivalent when they produce the same point from a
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

/-- The target-orbit point associated with an acting element. -/
def targetOrbitPoint (target : Target) (element : G) : TargetOrbit (G := G) target :=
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
For an acting monoid, this point-fixing condition is meaningful without
requiring inverses. For group actions it is the usual inclusion of stabilizers.
-/
def StabilizerIncluded (source : Source) (target : Target) : Prop :=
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
    (compatible : KernelCompatible (G := G) source target) :
    Quotient (sourceOrbitKernel (G := G) source) → TargetOrbit (G := G) target :=
  Quotient.lift (targetOrbitPoint (G := G) target) (by
    intro left right h
    apply Subtype.ext
    exact compatible left right h)

/-- The descended orbit map agrees with its defining assignment on representatives. -/
@[simp] theorem descendOrbit_mk
    (source : Source) (target : Target)
    (compatible : KernelCompatible (G := G) source target)
    (element : G) :
    descendOrbit (G := G) source target compatible
      (Quotient.mk (sourceOrbitKernel (G := G) source) element) =
        targetOrbitPoint (G := G) target element := by
  simp [descendOrbit]

/--
A function carrying each source-orbit representative to the corresponding
target-orbit point exists if and only if source-kernel coincidences are
respected by the target action.
-/
theorem exists_orbitFactor_iff_kernelCompatible
    (source : Source) (target : Target) :
    (∃ factor : Quotient (sourceOrbitKernel (G := G) source) →
        TargetOrbit (G := G) target,
      ∀ element : G,
        factor (Quotient.mk (sourceOrbitKernel (G := G) source) element) =
          targetOrbitPoint (G := G) target element) ↔
      KernelCompatible (G := G) source target := by
  constructor
  · rintro ⟨factor, hFactor⟩ left right hSource
    have hClass :
        Quotient.mk (sourceOrbitKernel (G := G) source) left =
          Quotient.mk (sourceOrbitKernel (G := G) source) right :=
      Quotient.sound hSource
    calc
      left • target =
          (factor (Quotient.mk (sourceOrbitKernel (G := G) source) left)).1 :=
        (congrArg Subtype.val (hFactor left)).symm
      _ = (factor (Quotient.mk (sourceOrbitKernel (G := G) source) right)).1 :=
        congrArg Subtype.val (congrArg factor hClass)
      _ = right • target :=
        congrArg Subtype.val (hFactor right)
  · intro compatible
    refine ⟨descendOrbit (G := G) source target compatible, ?_⟩
    intro element
    simp [descendOrbit]


/--
The orbit-factor map is unique: once its values are prescribed on the
representatives of the source action, quotient descent admits no alternative
extension.
-/
theorem orbitFactor_unique
    (source : Source) (target : Target)
    (factor otherFactor :
      Quotient (sourceOrbitKernel (G := G) source) →
        TargetOrbit (G := G) target)
    (hFactor : ∀ element : G,
      factor (Quotient.mk (sourceOrbitKernel (G := G) source) element) =
        targetOrbitPoint (G := G) target element)
    (hOtherFactor : ∀ element : G,
      otherFactor (Quotient.mk (sourceOrbitKernel (G := G) source) element) =
        targetOrbitPoint (G := G) target element) :
    factor = otherFactor := by
  funext quotient
  refine Quotient.inductionOn quotient ?_
  intro element
  rw [hFactor element, hOtherFactor element]


end General

section Group

variable {G : Type u} [Group G]
variable {Source : Type v} [MulAction G Source]
variable {Target : Type w} [MulAction G Target]

/--
For group actions, kernel compatibility is equivalent to inclusion of
stabilizers: every symmetry fixing the source must also fix the target.
-/
theorem kernelCompatible_iff_stabilizerIncluded
    (source : Source) (target : Target) :
    KernelCompatible (G := G) source target ↔
      StabilizerIncluded (G := G) source target := by
  constructor
  · intro compatible symmetry hFix
    simpa using compatible symmetry 1 (by simpa using hFix)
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
For group actions, stabilizer inclusion forces the target orbit cardinality
to divide the source orbit cardinality. This is the cardinal form of the
cyclic orbit-period rule used by NCI-001.
-/
theorem targetOrbit_ncard_dvd_sourceOrbit_ncard
    (source : Source) (target : Target)
    (hStabilizer : StabilizerIncluded (G := G) source target) :
    (MulAction.orbit G target).ncard ∣ (MulAction.orbit G source).ncard := by
  have hLe :
      MulAction.stabilizer G source ≤ MulAction.stabilizer G target := by
    intro symmetry hMem
    exact MulAction.mem_stabilizer_iff.mpr
      (hStabilizer symmetry (MulAction.mem_stabilizer_iff.mp hMem))
  rw [← MulAction.index_stabilizer G target,
    ← MulAction.index_stabilizer G source]
  exact Subgroup.index_dvd_of_le hLe

end Group

end InvariantOrbit
end VLMath
