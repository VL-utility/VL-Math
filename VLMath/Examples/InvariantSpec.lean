import VLMath.Core.InvariantSpec

namespace VLMath

/-- The natural numbers as a minimal source structure. -/
abbrev natStructure : Structure where
  Carrier := Nat

/-- An intentionally lossy representation: every natural number has one code. -/
def erasedNatRepresentation : Representation natStructure where
  Code := Unit
  encode := fun _ => ()

/-- The exact natural-number value, which the erased representation cannot recover. -/
def exactNatInvariant : InvariantSpec natStructure Nat where
  value := id

/--
The exact natural-number invariant cannot factor through a representation
that identifies all natural numbers.
-/
theorem exactNat_not_factorsThrough_erasedRepresentation :
    ¬ exactNatInvariant.FactorsThrough erasedNatRepresentation := by
  intro hFactors
  have hFibers :=
    (exactNatInvariant.factorsThrough_iff_constantOnFibers
      erasedNatRepresentation).1 hFactors
  have hZeroOne : (0 : Nat) = 1 := by
    have h := hFibers (0 : Nat) (1 : Nat) rfl
    exact h
  exact Nat.zero_ne_one hZeroOne

/-- A constant-valued quantity is exactly preserved by every state transition. -/
def constantNatInvariant : InvariantSpec natStructure Nat where
  value := fun _ => 7

theorem constantNatInvariant_preservedBy_succ :
    constantNatInvariant.PreservedBy Nat.succ := by
  intro source
  rfl

/-- The generic finite-iterate theorem applies without a finite-state assumption. -/
theorem constantNatInvariant_preserved_by_all_succ_iterates
    (steps source : Nat) :
    constantNatInvariant.value
        (iterateState Nat.succ steps source) =
      constantNatInvariant.value source :=
  constantNatInvariant.iterate_preserves Nat.succ
    constantNatInvariant_preservedBy_succ steps source

end VLMath
