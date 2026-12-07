module

public import ReasLib.CategoryTheory.Inertia.Functoriality.Strict.Action
public import ReasLib.CategoryTheory.Inertia.Functoriality.Comparison.Identity
public import ReasLib.CategoryTheory.Inertia.Functoriality.Comparison.Composition

/-!
# Strict inertia comparison computations

This leaf exposes strict identity and composition laws and the componentwise comparison bridges.
-/

@[expose] public section

open CategoryTheory
open Bicategory
open scoped Bicategory

universe u v

namespace CategoryTheory
namespace Inertia

/-- The strict inertia pseudofunctor preserves identity `1`-morphisms on the nose. -/
@[simp]
theorem strictPseudofunctor.map_id (C : Cat.{v, u}) :
    (strictPseudofunctor).map (𝟙 C) =
      𝟙 ((strictPseudofunctor).obj C) := by
  exact StrictlyUnitaryPseudofunctor.map_id
    strictPseudofunctor.toStrictlyUnitaryPseudofunctor C

/-- The strict inertia pseudofunctor preserves horizontal composition on the nose. -/
@[simp]
theorem strictPseudofunctor.map_comp
    {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) :
    (strictPseudofunctor).map (F ≫ G) =
      (strictPseudofunctor).map F ≫ (strictPseudofunctor).map G := by
  exact StrictPseudofunctor.map_comp strictPseudofunctor F G

/-- The identity comparison of the strict inertia pseudofunctor is the explicit componentwise
identity comparison. -/
@[simp]
theorem strictPseudofunctor.mapId (C : Cat.{v, u}) :
    (strictPseudofunctor).mapId C =
      Cat.Hom.isoMk (mapIdIso (C := C)) := by rfl

/-- The forward component of the strict identity comparison is the explicit inertia component. -/
@[simp]
theorem strictPseudofunctor.mapId.hom.app (C : Cat.{v, u}) (X : Inertia C) :
    (Cat.Hom.toNatIso ((strictPseudofunctor).mapId C)).hom.app X =
      (mapIdIso.app X).hom := by
  rw [strictPseudofunctor.mapId]
  simpa using mapIdIso.hom.app X

/-- The inverse component of the strict identity comparison is the explicit inertia component. -/
@[simp]
theorem strictPseudofunctor.mapId.inv.app (C : Cat.{v, u}) (X : Inertia C) :
    (Cat.Hom.toNatIso ((strictPseudofunctor).mapId C)).inv.app X =
      (mapIdIso.app X).inv := by
  rw [strictPseudofunctor.mapId]
  simpa using mapIdIso.inv.app X

/-- The forward identity-comparison component has identity underlying arrow. -/
@[simp]
theorem strictPseudofunctor.mapId.hom.app.underlying (C : Cat.{v, u}) (X : Inertia C) :
    Inertia.hom ((Cat.Hom.toNatIso ((strictPseudofunctor).mapId C)).hom.app X) =
      𝟙 X.obj := by
  rw [strictPseudofunctor.mapId.hom.app]
  exact mapIdIso.app.hom.underlying X

/-- The inverse identity-comparison component has identity underlying arrow. -/
@[simp]
theorem strictPseudofunctor.mapId.inv.app.underlying (C : Cat.{v, u}) (X : Inertia C) :
    Inertia.hom ((Cat.Hom.toNatIso ((strictPseudofunctor).mapId C)).inv.app X) =
      𝟙 X.obj := by
  rw [strictPseudofunctor.mapId.inv.app]
  exact mapIdIso.app.inv.underlying X

/-- The composition comparison of the strict inertia pseudofunctor is the explicit componentwise
composition comparison. -/
@[simp]
theorem strictPseudofunctor.mapComp
    {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) :
    (strictPseudofunctor).mapComp F G =
      Cat.Hom.isoMk (mapCompIso F.toFunctor G.toFunctor) := by rfl

/-- The forward component of the strict composition comparison is the explicit inertia component. -/
@[simp]
theorem strictPseudofunctor.mapComp.hom.app
    {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) (X : Inertia C) :
    (Cat.Hom.toNatIso ((strictPseudofunctor).mapComp F G)).hom.app X =
      (mapCompIso.app F.toFunctor G.toFunctor X).hom := by
  rw [strictPseudofunctor.mapComp]
  simpa using mapCompIso.hom.app F.toFunctor G.toFunctor X

/-- The inverse component of the strict composition comparison is the explicit inertia component. -/
@[simp]
theorem strictPseudofunctor.mapComp.inv.app
    {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) (X : Inertia C) :
    (Cat.Hom.toNatIso ((strictPseudofunctor).mapComp F G)).inv.app X =
      (mapCompIso.app F.toFunctor G.toFunctor X).inv := by
  rw [strictPseudofunctor.mapComp]
  simpa using mapCompIso.inv.app F.toFunctor G.toFunctor X

/-- The forward composition-comparison component has identity underlying arrow. -/
@[simp]
theorem strictPseudofunctor.mapComp.hom.app.underlying
    {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) (X : Inertia C) :
    Inertia.hom ((Cat.Hom.toNatIso ((strictPseudofunctor).mapComp F G)).hom.app X) =
      𝟙 (((Inertia.map F.toFunctor ⋙ Inertia.map G.toFunctor).obj X).obj) := by
  rw [strictPseudofunctor.mapComp.hom.app]
  exact mapCompIso.app.hom.underlying F.toFunctor G.toFunctor X

/-- The inverse composition-comparison component has identity underlying arrow. -/
@[simp]
theorem strictPseudofunctor.mapComp.inv.app.underlying
    {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E) (X : Inertia C) :
    Inertia.hom ((Cat.Hom.toNatIso ((strictPseudofunctor).mapComp F G)).inv.app X) =
      𝟙 (((Inertia.map F.toFunctor ⋙ Inertia.map G.toFunctor).obj X).obj) := by
  rw [strictPseudofunctor.mapComp.inv.app]
  exact mapCompIso.app.inv.underlying F.toFunctor G.toFunctor X

end Inertia
end CategoryTheory
