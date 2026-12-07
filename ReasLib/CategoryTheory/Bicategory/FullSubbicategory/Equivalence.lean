module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Definition
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences in full subbicategories

The declarations here are object-property-facing specializations of the
neutral induced-bicategory equivalence API.  They retain the established
`ObjectProperty.FullSubbicategory` names for direct downstream use.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u

namespace ObjectProperty

variable {D : Type u} [Bicategory.{w, v} D]

namespace FullSubbicategory

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {P : ObjectProperty D}

/-- Equality of equivalences is determined by their morphisms and comparison isomorphisms. -/
private theorem equivalence_ext {A B : D} {e e' : A ≌ B}
    (hhom : e.hom = e'.hom) (hinv : e.inv = e'.inv)
    (hunit : HEq e.unit e'.unit) (hcounit : HEq e.counit e'.counit) : e = e' := by
  cases e
  cases e'
  cases hhom
  cases hinv
  cases eq_of_heq hunit
  cases eq_of_heq hcounit
  rfl

section

variable {X Y : P.FullSubbicategory}

/-- Equivalences in a full subbicategory are canonically ambient equivalences between the
underlying objects. -/
@[stacks 0040 "full-subbicategory equivalences and ambient equivalences"]
def ambientEquiv (X Y : P.FullSubbicategory) :
    (X ≌ Y) ≃ (X.1 ≌ Y.1) :=
  Bicategory.InducedBicategory.equivalenceEquiv X Y

/-- Forget a full-subbicategory equivalence to its ambient equivalence. -/
@[stacks 0040 "ambient equivalence underlying a full-subbicategory equivalence"]
def ambientEquivalence (e : X ≌ Y) : X.1 ≌ Y.1 :=
  ambientEquiv X Y e

/-- Lift an ambient equivalence between selected objects to the full subbicategory. -/
@[stacks 0040 "full-subbicategory equivalence from an ambient equivalence"]
def equivalenceOfAmbient (e : X.1 ≌ Y.1) : X ≌ Y :=
  (ambientEquiv X Y).symm e

/-- The ambient forward morphism of a forgotten full-subbicategory equivalence is its
canonical inclusion image. -/
@[simp]
theorem ambientEquivalence.hom (e : X ≌ Y) :
    (ambientEquivalence e).hom = (ι P).map e.hom := rfl

/-- The ambient inverse morphism of a forgotten full-subbicategory equivalence is its
canonical inclusion image. -/
@[simp]
theorem ambientEquivalence.inv (e : X ≌ Y) :
    (ambientEquivalence e).inv = (ι P).map e.inv := rfl

/-- Forgetting a lifted ambient equivalence recovers the original equivalence. -/
@[simp]
theorem ambientEquivalence.ofAmbient (e : X.1 ≌ Y.1) :
    ambientEquivalence (equivalenceOfAmbient e) = e := by
  refine equivalence_ext rfl rfl ?_ ?_
  · apply heq_of_eq
    apply Iso.ext
    change 𝟙 _ ≫ e.unit.hom ≫ 𝟙 _ = e.unit.hom
    simp only [Category.id_comp, Category.comp_id]
  · apply heq_of_eq
    apply Iso.ext
    change 𝟙 _ ≫ e.counit.hom ≫ 𝟙 _ = e.counit.hom
    simp only [Category.id_comp, Category.comp_id]

/-- Lifting the ambient equivalence underlying a full-subbicategory equivalence recovers the
original equivalence. -/
@[simp]
theorem equivalenceOfAmbient.ambientEquivalence (e : X ≌ Y) :
    equivalenceOfAmbient (ambientEquivalence e) = e := by
  refine equivalence_ext rfl rfl ?_ ?_
  · apply heq_of_eq
    apply Iso.ext
    apply Bicategory.InducedBicategory.hom₂_ext
    change 𝟙 _ ≫ e.unit.hom.hom ≫ 𝟙 _ = e.unit.hom.hom
    simp only [Category.id_comp, Category.comp_id]
  · apply heq_of_eq
    apply Iso.ext
    apply Bicategory.InducedBicategory.hom₂_ext
    change 𝟙 _ ≫ e.counit.hom.hom ≫ 𝟙 _ = e.counit.hom.hom
    simp only [Category.id_comp, Category.comp_id]

/-- The ambient forward morphism of a lifted equivalence is the supplied morphism. -/
@[simp]
theorem equivalenceOfAmbient.hom.toAmbient (e : X.1 ≌ Y.1) :
    (CategoryTheory.ObjectProperty.FullSubbicategory.ambientEquivalence
      (equivalenceOfAmbient e)).hom = e.hom := rfl

/-- The ambient inverse morphism of a lifted equivalence is the supplied inverse. -/
@[simp]
theorem equivalenceOfAmbient.inv.toAmbient (e : X.1 ≌ Y.1) :
    (CategoryTheory.ObjectProperty.FullSubbicategory.ambientEquivalence
      (equivalenceOfAmbient e)).inv = e.inv := rfl

/-- The ambient forward unit cell of a lifted equivalence is the supplied unit cell. -/
@[simp]
theorem equivalenceOfAmbient.unit.hom.toAmbient (e : X.1 ≌ Y.1) :
    (CategoryTheory.ObjectProperty.FullSubbicategory.ambientEquivalence
      (equivalenceOfAmbient e)).unit.hom = e.unit.hom := by
  change 𝟙 _ ≫ e.unit.hom ≫ 𝟙 _ = e.unit.hom
  simp only [Category.id_comp, Category.comp_id]

/-- The ambient inverse unit cell of a lifted equivalence is the supplied inverse unit
cell. -/
@[simp]
theorem equivalenceOfAmbient.unit.inv.toAmbient (e : X.1 ≌ Y.1) :
    (CategoryTheory.ObjectProperty.FullSubbicategory.ambientEquivalence
      (equivalenceOfAmbient e)).unit.inv = e.unit.inv := by
  change (𝟙 _ ≫ e.unit.inv) ≫ 𝟙 _ = e.unit.inv
  simp only [Category.id_comp, Category.comp_id]

/-- The ambient forward counit cell of a lifted equivalence is the supplied counit cell. -/
@[simp]
theorem equivalenceOfAmbient.counit.hom.toAmbient (e : X.1 ≌ Y.1) :
    (CategoryTheory.ObjectProperty.FullSubbicategory.ambientEquivalence
      (equivalenceOfAmbient e)).counit.hom = e.counit.hom := by
  change 𝟙 _ ≫ e.counit.hom ≫ 𝟙 _ = e.counit.hom
  simp only [Category.id_comp, Category.comp_id]

/-- The ambient inverse counit cell of a lifted equivalence is the supplied inverse counit
cell. -/
@[simp]
theorem equivalenceOfAmbient.counit.inv.toAmbient (e : X.1 ≌ Y.1) :
    (CategoryTheory.ObjectProperty.FullSubbicategory.ambientEquivalence
      (equivalenceOfAmbient e)).counit.inv = e.counit.inv := by
  change (𝟙 _ ≫ e.counit.inv) ≫ 𝟙 _ = e.counit.inv
  simp only [Category.id_comp, Category.comp_id]

/-- Lifting the ambient identity equivalence gives the full-subbicategory identity equivalence. -/
@[simp]
theorem equivalenceOfAmbient.id (X : P.FullSubbicategory) :
    equivalenceOfAmbient (Bicategory.Equivalence.id X.1) = Bicategory.Equivalence.id X := rfl

/-- Lifting an ambient equivalence commutes with reversing it. -/
@[simp]
theorem equivalenceOfAmbient.symm {X Y : P.FullSubbicategory} (e : X.1 ≌ Y.1) :
    equivalenceOfAmbient e.symm = (equivalenceOfAmbient e).symm := rfl

/-- Lifting ambient equivalences commutes with their composition. -/
@[simp]
theorem equivalenceOfAmbient.trans {X Y Z : P.FullSubbicategory}
    (e : X.1 ≌ Y.1) (e' : Y.1 ≌ Z.1) :
    equivalenceOfAmbient (e.trans e') =
      (equivalenceOfAmbient e).trans (equivalenceOfAmbient e') := rfl

/-- Forgetting the full-subbicategory identity equivalence gives the ambient identity equivalence. -/
@[simp]
theorem ambientEquivalence.id (X : P.FullSubbicategory) :
    ambientEquivalence (Bicategory.Equivalence.id X) = Bicategory.Equivalence.id X.1 := by
  simpa only [ambientEquivalence.ofAmbient] using
    congrArg (fun e : X ≌ X ↦ ambientEquivalence e) (equivalenceOfAmbient.id X).symm

/-- Forgetting a reversed full-subbicategory equivalence commutes with reversal. -/
@[simp]
theorem ambientEquivalence.symm {X Y : P.FullSubbicategory} (e : X ≌ Y) :
    ambientEquivalence e.symm = (ambientEquivalence e).symm := by
  simpa only [equivalenceOfAmbient.ambientEquivalence, ambientEquivalence.ofAmbient] using
    congrArg (fun e : Y ≌ X ↦ ambientEquivalence e)
      (equivalenceOfAmbient.symm (ambientEquivalence e)).symm

/-- Forgetting full-subbicategory equivalences commutes with their composition. -/
@[simp]
theorem ambientEquivalence.trans {X Y Z : P.FullSubbicategory}
    (e : X ≌ Y) (e' : Y ≌ Z) :
    ambientEquivalence (e.trans e') =
      (ambientEquivalence e).trans (ambientEquivalence e') := by
  simpa only [equivalenceOfAmbient.ambientEquivalence, ambientEquivalence.ofAmbient] using
    congrArg (fun e : X ≌ Z ↦ ambientEquivalence e)
      (equivalenceOfAmbient.trans (ambientEquivalence e) (ambientEquivalence e')).symm

/- Data and axiom audit (mathlib 4.32): `ambientEquiv` specializes the neutral
`InducedBicategory.equivalenceEquiv`; its two named maps introduce no new choice. The ambient
forward and inverse morphisms and all unit/counit cells are retained by
`equivalenceOfAmbient`. The wrapper equalities above are proved directly; any inherited
`sorryAx` comes from inverse-law and coherence proofs in the neutral API. -/

end

end FullSubbicategory

end ObjectProperty

end CategoryTheory
