module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Equivalence.StrictPseudofunctor
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans

/-!
# Pointwise equivalences of pseudofunctors

Objectwise evaluation of bicategorical equivalences in a pseudofunctor bicategory.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Bicategory.Equivalence

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {F G H : Pseudofunctor B D}

/-- Evaluate an equivalence in a pseudofunctor bicategory at an object of the source
bicategory.

This is the equivalence-level counterpart of `Pseudofunctor.evaluationAt.map` and
`Pseudofunctor.StrongTrans.isoApp`. It is obtained by applying the strict evaluation
pseudofunctor to the supplied bicategorical equivalence. -/
@[stacks 0040 "evaluate a pseudofunctor equivalence at an object"]
def app (e : F ≌ G) (a : B) : F.obj a ≌ G.obj a :=
  (Pseudofunctor.evaluationAt D a).mapEquivalence e

/-- The forward morphism of a pointwise diagram equivalence is the corresponding component of
the forward strong transformation. -/
@[simp]
theorem app.hom (e : F ≌ G) (a : B) :
    (e.app a).hom = e.hom.app a := rfl

/-- The inverse morphism of a pointwise diagram equivalence is the corresponding component of
the inverse strong transformation. -/
@[simp]
theorem app.inv (e : F ≌ G) (a : B) :
    (e.app a).inv = e.inv.app a := rfl

/-- The unit of a pointwise diagram equivalence is the component of the diagram-equivalence
unit. -/
@[simp]
theorem app.unit (e : F ≌ G) (a : B) :
    (e.app a).unit =
      Pseudofunctor.StrongTrans.isoApp e.unit a := by
  apply Iso.ext
  change 𝟙 _ ≫ e.unit.hom.as.app a ≫ 𝟙 _ = e.unit.hom.as.app a
  simp only [Category.id_comp, Category.comp_id]

/-- The counit of a pointwise diagram equivalence is the component of the diagram-equivalence
counit. -/
@[simp]
theorem app.counit (e : F ≌ G) (a : B) :
    (e.app a).counit =
      Pseudofunctor.StrongTrans.isoApp e.counit a := by
  apply Iso.ext
  change 𝟙 _ ≫ e.counit.hom.as.app a ≫ 𝟙 _ = e.counit.hom.as.app a
  simp only [Category.id_comp, Category.comp_id]

/-- The forward unit cell of a pointwise diagram equivalence is the corresponding component of
the forward unit modification. -/
@[simp]
theorem app.unit.hom (e : F ≌ G) (a : B) :
    (e.app a).unit.hom = e.unit.hom.as.app a := by
  change 𝟙 _ ≫ e.unit.hom.as.app a ≫ 𝟙 _ = e.unit.hom.as.app a
  simp only [Category.id_comp, Category.comp_id]

/-- The inverse unit cell of a pointwise diagram equivalence is the corresponding component of
the inverse unit modification. -/
@[simp]
theorem app.unit.inv (e : F ≌ G) (a : B) :
    (e.app a).unit.inv = e.unit.inv.as.app a := by
  change (𝟙 _ ≫ e.unit.inv.as.app a) ≫ 𝟙 _ = e.unit.inv.as.app a
  simp only [Category.id_comp, Category.comp_id]

/-- The forward counit cell of a pointwise diagram equivalence is the corresponding component
of the forward counit modification. -/
@[simp]
theorem app.counit.hom (e : F ≌ G) (a : B) :
    (e.app a).counit.hom = e.counit.hom.as.app a := by
  change 𝟙 _ ≫ e.counit.hom.as.app a ≫ 𝟙 _ = e.counit.hom.as.app a
  simp only [Category.id_comp, Category.comp_id]

/-- The inverse counit cell of a pointwise diagram equivalence is the corresponding component
of the inverse counit modification. -/
@[simp]
theorem app.counit.inv (e : F ≌ G) (a : B) :
    (e.app a).counit.inv = e.counit.inv.as.app a := by
  change (𝟙 _ ≫ e.counit.inv.as.app a) ≫ 𝟙 _ = e.counit.inv.as.app a
  simp only [Category.id_comp, Category.comp_id]

/-- The adjunction underlying a pointwise diagram equivalence is evaluation of the adjunction
underlying the diagram equivalence. -/
@[simp]
theorem app.toAdjunction (e : F ≌ G) (a : B) :
    (e.app a).toAdjunction =
      (Pseudofunctor.evaluationAt D a).mapAdjunction
        e.toAdjunction := rfl

/-- Pointwise evaluation preserves identity bicategorical equivalences. -/
@[simp]
theorem app.id (F : Pseudofunctor B D) (a : B) :
    (Bicategory.Equivalence.id F).app a =
      Bicategory.Equivalence.id (F.obj a) := by
  dsimp only [app, StrictPseudofunctor.mapEquivalence,
    Pseudofunctor.mapEquivalence, Bicategory.Equivalence.id]
  congr 1
  · apply Iso.ext
    change 𝟙 _ ≫ (ρ_ (𝟙 (F.obj a))).inv ≫ 𝟙 _ = (ρ_ (𝟙 (F.obj a))).inv
    simp only [Category.id_comp, Category.comp_id]
  · apply Iso.ext
    change 𝟙 _ ≫ (ρ_ (𝟙 (F.obj a))).hom ≫ 𝟙 _ = (ρ_ (𝟙 (F.obj a))).hom
    simp only [Category.id_comp, Category.comp_id]

/-- Pointwise evaluation commutes with reversal of bicategorical equivalences. -/
@[simp]
theorem app.symm (e : F ≌ G) (a : B) :
    e.symm.app a = (e.app a).symm := by
  dsimp only [app, StrictPseudofunctor.mapEquivalence,
    Pseudofunctor.mapEquivalence, Bicategory.Equivalence.symm]
  congr 1
  · apply Iso.ext
    change 𝟙 _ ≫ e.counit.inv.as.app a ≫ 𝟙 _ =
      (𝟙 _ ≫ e.counit.inv.as.app a) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  · apply Iso.ext
    change 𝟙 _ ≫ e.unit.inv.as.app a ≫ 𝟙 _ =
      (𝟙 _ ≫ e.unit.inv.as.app a) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]

/-- Pointwise evaluation commutes with composition of bicategorical equivalences. -/
@[simp]
theorem app.trans (e : F ≌ G) (e' : G ≌ H) (a : B) :
    (e.trans e').app a = (e.app a).trans (e'.app a) := by
  dsimp only [app, StrictPseudofunctor.mapEquivalence,
    Pseudofunctor.mapEquivalence, Bicategory.Equivalence.trans]
  congr 1
  · apply Iso.ext
    change 𝟙 _ ≫ (trans.unitIso e e').hom.as.app a ≫ 𝟙 _ =
      (trans.unitIso (e.app a) (e'.app a)).hom
    simp only [Category.id_comp, Category.comp_id]
    dsimp only [trans.unitIso]
    rw [app.unit, app.unit]
    rfl
  · apply Iso.ext
    change 𝟙 _ ≫ (trans.counitIso e e').hom.as.app a ≫ 𝟙 _ =
      (trans.counitIso (e.app a) (e'.app a)).hom
    simp only [Category.id_comp, Category.comp_id]
    dsimp only [trans.counitIso]
    rw [app.counit, app.counit]
    rfl

/- Data audit (mathlib 4.32): `Bicategory.Equivalence.app` uses the explicit
`StrictPseudofunctor.mapEquivalence` owner. Its forward and inverse morphisms are the two strong
transformation components, and both directions of its unit and counit are the corresponding
modification components. Any `sorryAx` is confined to triangle and compatibility proofs. -/

end Bicategory.Equivalence

end CategoryTheory
