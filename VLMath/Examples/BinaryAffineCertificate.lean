import VLMath.Core.BinaryAffineCertificate

namespace VLMath.Examples.BinaryAffineCertificate

open VLMath.BinaryAffineCertificate

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A single row observing the first coordinate of a two-bit source. -/
def firstRow : Fin 2 → F2 :=
  fun coordinate => if coordinate = 0 then 1 else 0

/-- Identity transition, no bias, and the first-coordinate observer. -/
def identitySource : Source 2 Unit Unit where
  transition := fun _ => 1
  bias := fun _ => 0
  observerRows := fun _ => firstRow

/--
A one-coordinate certificate for the identity source. Its right inverse is
the first source coordinate; the induced operator and observer decoder are
both the one-dimensional identity.
-/
def identityPacket : Packet 2 Unit Unit identitySource where
  rank := 1
  basisRows := fun _ => firstRow
  rightInverse := fun row _ => firstRow row
  quotientMatrices := fun _ => 1
  quotientBias := fun _ _ => 0
  observerDecoder := fun _ _ => 1
  futureWitnesses := fun _ => [([], (), 1)]

/-- The exact certificate is accepted by the executable checker. -/
theorem identityPacket_accepted :
    verify identitySource identityPacket = true := by
  decide

/-- A certificate with a corrupt induced operator is rejected. -/
def corruptOperatorPacket : Packet 2 Unit Unit identitySource :=
  { identityPacket with quotientMatrices := fun _ => 0 }

theorem corruptOperatorPacket_rejected :
    verify identitySource corruptOperatorPacket = false := by
  decide

/-- A certificate with a corrupt original-observer decoder is rejected. -/
def corruptDecoderPacket : Packet 2 Unit Unit identitySource :=
  { identityPacket with observerDecoder := fun _ _ => 0 }

theorem corruptDecoderPacket_rejected :
    verify identitySource corruptDecoderPacket = false := by
  decide

/--
The accepted packet also satisfies the source/quotient transition theorem.
This exercises the checker-to-correctness bridge on a concrete packet.
-/
theorem identityPacket_transition (state : Fin 2 → F2) :
    project identityPacket (sourceStep identitySource () state) =
      quotientStep identityPacket () (project identityPacket state) :=
  project_sourceStep identitySource identityPacket
    (verify_sound identitySource identityPacket identityPacket_accepted) () state


/-- The second coordinate is initially hidden from the sole observer. -/
def secondRow : Fin 2 → F2 :=
  fun coordinate => if coordinate = 1 then 1 else 0

/--
A two-bit shear: the first output bit is x₀ + x₁, while the second remains x₁.
The present observer still reads only x₀.
-/
def revealSource : Source 2 Unit Unit where
  transition := fun _ i j =>
    if i = 0 then 1 else if j = 1 then 1 else 0
  bias := fun _ => 0
  observerRows := fun _ => firstRow

/--
The future closure has rank two: the present row is e₀, and one pullback
produces e₀ + e₁, so e₁ is needed as a second basis direction.
-/
def revealPacket : Packet 2 Unit Unit revealSource where
  rank := 2
  basisRows := fun i => if i = 0 then firstRow else secondRow
  rightInverse := fun row column => if row = column then 1 else 0
  quotientMatrices := fun _ i j =>
    if i = 0 then 1 else if j = 1 then 1 else 0
  quotientBias := fun _ _ => 0
  observerDecoder := fun _ i => if i = 0 then 1 else 0
  futureWitnesses := fun i =>
    if i = 0 then [([], (), 1)]
    else [([()], (), 1), ([], (), 1)]

/-- The compiler/checker accepts the exact two-coordinate future quotient. -/
theorem revealPacket_accepted :
    verify revealSource revealPacket = true := by
  decide

/--
For this shear source, the packet coordinates agree exactly when every
finite execution produces the same observer outputs.
-/
theorem revealPacket_exact_future_outputs
    (left right : Fin 2 → F2) :
    project revealPacket left = project revealPacket right ↔
      ∀ word : List Unit, ∀ observer : Unit,
        observe revealSource observer (wordState revealSource word left) =
          observe revealSource observer (wordState revealSource word right) := by
  exact
    (project_eq_iff_futureIndistinguishable revealSource revealPacket
      (verify_sound revealSource revealPacket revealPacket_accepted) left right).trans
      (futureIndistinguishable_iff_futureObserverOutputs revealSource left right)

/-- The one-step output exposes a hidden second bit even when x₀ initially agrees. -/
theorem revealSource_oneStep_exposes_hidden_bit
    (left right : Fin 2 → F2)
    (hfirst : left 0 = right 0)
    (hsecond : left 1 ≠ right 1) :
    observe revealSource () (wordState revealSource [()] left) ≠
      observe revealSource () (wordState revealSource [()] right) := by
  have hsource (state : Fin 2 → F2) :
      sourceStep revealSource () state =
        (fun i => if i = 0 then state 0 + state 1 else state 1) := by
    funext i
    fin_cases i <;> simp [sourceStep, revealSource, Fin.sum_univ_succ]
  have hobserve (state : Fin 2 → F2) :
      observe revealSource () state = state 0 := by
    simp [observe, revealSource, firstRow, dot, Fin.sum_univ_succ]
  have hleft :
      observe revealSource () (wordState revealSource [()] left) =
        left 0 + left 1 := by
    change observe revealSource () (sourceStep revealSource () left) = _
    rw [hobserve]
    simpa using congrFun (hsource left) 0
  have hright :
      observe revealSource () (wordState revealSource [()] right) =
        right 0 + right 1 := by
    change observe revealSource () (sourceStep revealSource () right) = _
    rw [hobserve]
    simpa using congrFun (hsource right) 0
  rw [hleft, hright]
  intro h
  have hsecondEq : left 1 = right 1 := by
    calc
      left 1 = (left 0 + left 1) - left 0 := by
        rw [add_sub_cancel_left]
      _ = (right 0 + right 1) - left 0 := by
        rw [h]
      _ = right 1 := by
        rw [← hfirst, add_sub_cancel_left]
  exact hsecond hsecondEq

end VLMath.Examples.BinaryAffineCertificate
