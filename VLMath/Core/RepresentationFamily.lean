import VLMath.Core.Representation

universe u v wIndex w

namespace VLMath

/--
An indexed family of representations of one source structure.

Every component observes the same source carrier, but may use a different
code type and retain a different set of distinctions. This models a
multi-part representation without assuming that any individual component
is complete or faithful.
-/
structure RepresentationFamily
    (S : Structure.{u}) (Index : Type wIndex) where
  component : Index → Representation.{u, v} S

namespace RepresentationFamily

variable {S : Structure.{u}} {Index : Type wIndex}
variable (F : RepresentationFamily.{u, v, wIndex} S Index)

/--
The joint representation bundles every component code into one dependent
function. Its code universe accounts for both the component code universe
and the index universe.
-/
def product : Representation.{u, max v wIndex} S where
  Code := ∀ index, (F.component index).Code
  encode := fun source index => (F.component index).encode source

/-- Two source objects are indistinguishable to the whole family precisely
when every component assigns them the same code. -/
def indistinguishable (x y : S.Carrier) : Prop :=
  ∀ index, (F.component index).encode x = (F.component index).encode y

/--
The family is jointly faithful when agreement under every component forces
equality of the represented source objects.
-/
def jointlyFaithful : Prop :=
  ∀ x y, F.indistinguishable x y → x = y

/--
Two product codes are equal exactly when all of their component codes are
equal. This is the coordinate-level identity law for model-set codes.
-/
theorem product_encode_eq_iff_componentwise
    (x y : S.Carrier) :
    (F.product.encode x = F.product.encode y) ↔
      F.indistinguishable x y := by
  constructor
  · intro hProduct index
    exact congrFun hProduct index
  · intro hComponents
    funext index
    exact hComponents index

/--
The product representation is faithful exactly when the family is jointly
faithful. No individual component needs to be faithful.
-/
theorem product_faithful_iff_jointly_faithful :
    F.product.faithful ↔ F.jointlyFaithful := by
  constructor
  · intro hFaithful x y hComponents
    apply hFaithful
    exact (F.product_encode_eq_iff_componentwise x y).2 hComponents
  · intro hJoint x y hProduct
    apply hJoint
    exact (F.product_encode_eq_iff_componentwise x y).1 hProduct

/--
The product is faithful exactly when every distinct pair of source objects
is separated by at least one component.

This is the useful shard-set criterion: no two distinct models may agree in
every shard representation.
-/
theorem product_faithful_iff_pairwise_distinguished :
    F.product.faithful ↔
      ∀ x y, x ≠ y → ∃ index,
        (F.component index).encode x ≠ (F.component index).encode y := by
  rw [F.product_faithful_iff_jointly_faithful]
  constructor
  · intro hJoint x y hNe
    have hNotIndistinguishable : ¬ F.indistinguishable x y := by
      intro hSame
      exact hNe (hJoint x y hSame)
    classical
    by_cases hWitness :
        ∃ index, (F.component index).encode x ≠ (F.component index).encode y
    · exact hWitness
    · have hSame : F.indistinguishable x y := by
        intro index
        by_cases hEqual : (F.component index).encode x =
            (F.component index).encode y
        · exact hEqual
        · exact False.elim (hWitness ⟨index, hEqual⟩)
      exact False.elim (hNotIndistinguishable hSame)
  · intro hSeparated x y hSame
    by_cases hEqual : x = y
    · exact hEqual
    · obtain ⟨index, hDifferent⟩ := hSeparated x y hEqual
      exact False.elim (hDifferent (hSame index))

/--
A single faithful component is sufficient to make the complete product
faithful. This is sufficient, not necessary: complementary lossy components
can jointly preserve all distinctions.
-/
theorem product_faithful_of_component
    (index : Index)
    (hComponent : (F.component index).faithful) :
    F.product.faithful := by
  intro x y hProduct
  apply hComponent
  exact congrFun hProduct index

/--
If every component is faithful and the index type is inhabited, then the
product is faithful. The nonempty-index assumption is necessary because an
empty product code carries no component observations.
-/
theorem product_faithful_of_all_components
    [Nonempty Index]
    (hComponents : ∀ index, (F.component index).faithful) :
    F.product.faithful := by
  classical
  let index : Index := Classical.choice (inferInstance : Nonempty Index)
  exact F.product_faithful_of_component index (hComponents index)


/--
The kernel of a representation family: two source objects are equivalent
when no component distinguishes them.
-/
def setoid : Setoid S.Carrier where
  r := F.indistinguishable
  iseqv :=
    ⟨
      (by
        intro x index
        rfl),
      (by
        intro x y h index
        exact (h index).symm),
      (by
        intro x y z hxy hyz index
        exact (hxy index).trans (hyz index))
    ⟩

/-- The source quotient identifies exactly the distinctions lost by the family. -/
abbrev sourceQuotient : Type u :=
  Quotient F.setoid

/--
The joint product code descends to the quotient because equivalent source
objects have identical component codes.
-/
def quotientEncode : F.sourceQuotient → F.product.Code :=
  Quotient.lift F.product.encode (by
    intro x y h
    exact (F.product_encode_eq_iff_componentwise x y).2 h)

/--
The descended product code is injective: after quotienting out exactly the
family's indistinguishability relation, no additional collisions remain.
-/
theorem quotientEncode_injective :
    Function.Injective F.quotientEncode := by
  intro left right hEqual
  induction left using Quotient.inductionOn with
  | _ leftSource =>
    induction right using Quotient.inductionOn with
    | _ rightSource =>
      change F.product.encode leftSource = F.product.encode rightSource at hEqual
      apply Quotient.sound
      exact (F.product_encode_eq_iff_componentwise leftSource rightSource).1 hEqual

/-- The quotient carrier as an ordinary VLMath source structure. -/
def quotientStructure : Structure.{u} where
  Carrier := F.sourceQuotient

/--
The quotient has a faithful representation into the family product. This
representation captures exactly the information retained jointly by F.
-/
def quotientRepresentation : Representation F.quotientStructure where
  Code := F.product.Code
  encode := F.quotientEncode

/-- The representation of the family quotient is always faithful. -/
theorem quotientRepresentation_faithful :
    F.quotientRepresentation.faithful :=
  F.quotientEncode_injective

/--
A source map that is constant on the family kernel factors through the
canonical source quotient.
-/
def factorThrough
    {Target : Type w}
    (map : S.Carrier → Target)
    (preserves : ∀ x y, F.indistinguishable x y → map x = map y) :
    F.sourceQuotient → Target :=
  fun quotientCode =>
    quotientCode.liftOn map (by
      intro x y h
      exact preserves x y h)

/-- The canonical quotient factorization computes to the original map on representatives. -/
theorem factorThrough_mk
    {Target : Type w}
    (map : S.Carrier → Target)
    (preserves : ∀ x y, F.indistinguishable x y → map x = map y)
    (source : S.Carrier) :
    F.factorThrough map preserves (Quotient.mk F.setoid source) = map source := by
  rfl

/--
The quotient factorization is unique: every map out of the quotient whose
composite with the quotient constructor is the original map is the canonical
factorThrough map.
-/
theorem factorThrough_unique
    {Target : Type w}
    (map : S.Carrier → Target)
    (preserves : ∀ x y, F.indistinguishable x y → map x = map y)
    (candidate : F.sourceQuotient → Target)
    (candidate_preserves :
      ∀ x, candidate (Quotient.mk F.setoid x) = map x) :
    candidate = F.factorThrough map preserves := by
  funext quotientCode
  induction quotientCode using Quotient.inductionOn with
  | _ source =>
    rw [F.factorThrough_mk map preserves source]
    exact candidate_preserves source

/-- Quotient equality is exactly joint indistinguishability. -/
theorem quotient_mk_eq_iff_indistinguishable
    (x y : S.Carrier) :
    Quotient.mk F.setoid x = Quotient.mk F.setoid y ↔
      F.indistinguishable x y := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

end RepresentationFamily
end VLMath
