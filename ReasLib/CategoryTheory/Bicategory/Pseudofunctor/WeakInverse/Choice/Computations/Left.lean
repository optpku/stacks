module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.WeakInverse.Choice.Comparison.Left

/-!
# Source-side computations for a chosen pseudoinverse

This file exposes the components and modification data of the source-side
comparison equivalence.
-/

@[expose] public section

universe wB vB uB wC vC uC

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable (F : B ⥤ᵖ C) [F.IsBiequivalence]

namespace ChosenInverse

/-- The forward morphism of the source-side component equivalence is
`leftApp`. -/
@[simp]
theorem leftAppEquivalence.hom (X : B) :
    (leftAppEquivalence F X).hom = leftApp F X := rfl

/-- The inverse morphism of the source-side component equivalence is
`leftInvApp`. -/
@[simp]
theorem leftAppEquivalence.inv (X : B) :
    (leftAppEquivalence F X).inv = leftInvApp F X := rfl

/-- The unit of the source-side component equivalence is the canonical
adjointification of `leftUnitIso`. -/
@[simp]
theorem leftAppEquivalence.unit (X : B) :
    (leftAppEquivalence F X).unit =
      Bicategory.Equivalence.adjointifyUnit
        (leftUnitIso F X) (leftCounitIso F X) := rfl

/-- The counit of the source-side component equivalence is
`leftCounitIso`. -/
@[simp]
theorem leftAppEquivalence.counit (X : B) :
    (leftAppEquivalence F X).counit = leftCounitIso F X := rfl

/-- The component of the source-side strong comparison is the selected local
preimage of the chosen object-equivalence morphism. -/
@[simp]
theorem leftStrongTrans.app (X : B) :
    (leftStrongTrans F).app X = leftApp F X := rfl

/-- The naturality isomorphism of the source-side strong comparison is the
explicit locally lifted isomorphism. -/
@[simp]
theorem leftStrongTrans.naturality {X Y : B} (f : X ⟶ Y) :
    (leftStrongTrans F).naturality f = leftNaturalityIso F f := rfl

/-- The forward strong transformation of the source-side pseudofunctor
equivalence is the explicit source-side comparison. -/
@[simp]
theorem leftEquivalence.hom :
    (leftEquivalence F).hom = leftStrongTrans F := rfl

/-- The naturality isomorphism of the inverse source-side comparison is the
canonical mate of the forward naturality isomorphism. -/
@[simp]
theorem leftEquivalence.inv.naturality {X Y : B} (f : X ⟶ Y) :
    (leftEquivalence F).inv.naturality f =
      StrongTrans.PointwiseEquivalence.inverse.naturalityIso
        (leftPointwise F) f := rfl

/-- The forward component of the source-side pseudofunctor equivalence is
`leftApp`. -/
@[simp]
theorem leftEquivalence.hom.app (X : B) :
    (leftEquivalence F).hom.app X = leftApp F X := rfl

/-- The inverse component of the source-side pseudofunctor equivalence is
`leftInvApp`. -/
@[simp]
theorem leftEquivalence.inv.app (X : B) :
    (leftEquivalence F).inv.app X = leftInvApp F X := rfl

/-- The forward unit modification of the source-side equivalence evaluates to
the unit of `leftAppEquivalence`. -/
@[simp]
theorem leftEquivalence.unit.hom.app (X : B) :
    (leftEquivalence F).unit.hom.as.app X =
      (leftAppEquivalence F X).unit.hom := by
  let e := leftAppEquivalence F X
  change e.unit.hom ≫ 𝟙 e.hom ▷ e.inv = e.unit.hom
  simp only [id_whiskerRight, Category.comp_id]

/-- The inverse unit modification of the source-side equivalence evaluates to
the inverse unit of `leftAppEquivalence`. -/
@[simp]
theorem leftEquivalence.unit.inv.app (X : B) :
    (leftEquivalence F).unit.inv.as.app X =
      (leftAppEquivalence F X).unit.inv := by
  let e := leftAppEquivalence F X
  change 𝟙 e.hom ▷ e.inv ≫ e.unit.inv = e.unit.inv
  simp only [id_whiskerRight, Category.id_comp]

/-- The forward counit modification of the source-side equivalence evaluates
to the counit of `leftAppEquivalence`. -/
@[simp]
theorem leftEquivalence.counit.hom.app (X : B) :
    (leftEquivalence F).counit.hom.as.app X =
      (leftAppEquivalence F X).counit.hom := by
  let e := leftAppEquivalence F X
  change e.inv ◁ 𝟙 e.hom ≫ e.counit.hom = e.counit.hom
  simp only [whiskerLeft_id, Category.id_comp]

/-- The inverse counit modification of the source-side equivalence evaluates
to the inverse counit of `leftAppEquivalence`. -/
@[simp]
theorem leftEquivalence.counit.inv.app (X : B) :
    (leftEquivalence F).counit.inv.as.app X =
      (leftAppEquivalence F X).counit.inv := by
  let e := leftAppEquivalence F X
  change e.counit.inv ≫ e.inv ◁ 𝟙 e.hom = e.counit.inv
  simp only [whiskerLeft_id, Category.comp_id]

end ChosenInverse

end CategoryTheory.Pseudofunctor
