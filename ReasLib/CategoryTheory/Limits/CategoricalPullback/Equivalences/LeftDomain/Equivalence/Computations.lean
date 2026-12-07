module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.LeftDomain.Equivalence.Construction

/-!
# Computations for left-domain equivalence transport

This leaf contains projections and component formulas for the equivalence owner. The coherence
cells and deterministic quasi-inverse data remain in `Construction`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

namespace CategoryTheory
namespace Limits.CategoricalPullback

section CategoricalPullbackEquivalencesImplementation

section CatPullbackMore

variable {A₀ B₀ D₀ : Type*} [Category A₀] [Category B₀] [Category D₀]

/-- The inverse retained by `DomainChange.Left.quasiInverse` is explicit inverse left-domain change. -/
@[simp] theorem DomainChange.Left.quasiInverse.inverse
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    (DomainChange.Left.quasiInverse E F G).inverse = DomainChange.Left.inverse E F G := rfl

/-- The forward functor projection of left-domain congruence. -/
@[simp] theorem DomainChange.Left.equivalence.functor
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    (DomainChange.Left.equivalence E F G).functor = DomainChange.Left.map E.functor F G := rfl

/-- The inverse functor projection of left-domain congruence. -/
@[simp] theorem DomainChange.Left.equivalence.inverse
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    (DomainChange.Left.equivalence E F G).inverse = DomainChange.Left.inverse E F G := rfl

/-- The counit projection of left-domain congruence. -/
@[simp] theorem DomainChange.Left.equivalence.counitIso
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    (DomainChange.Left.equivalence E F G).counitIso =
      (DomainChange.Left.transformQuasiInverse E F G).mapCounitIso := rfl

/-- The unit projection of left-domain congruence. -/
theorem DomainChange.Left.equivalence.unitIso
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    (DomainChange.Left.equivalence E F G).unitIso =
      Equivalence.adjointifyη (DomainChange.Left.transformQuasiInverse E F G).mapUnitIso
        (DomainChange.Left.transformQuasiInverse E F G).mapCounitIso := rfl

/-- Unit hom left component computation. -/
@[simp] theorem DomainChange.Left.equivalence.unitIso.hom.app.fst
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : (E.functor ⋙ F) ⊡ G) :
    ((DomainChange.Left.equivalence E F G).unitIso.hom.app x).fst = E.unitIso.hom.app x.fst := by
  have h := congrArg (fun f ↦ f.fst)
    ((DomainChange.Left.equivalence E F G).functor_unitIso_comp x)
  change E.functor.map (((DomainChange.Left.equivalence E F G).unitIso.hom.app x).fst) ≫
      (𝟙 _ ≫ E.counitIso.hom.app (E.functor.obj x.fst) ≫ 𝟙 _) = 𝟙 _ at h
  simp only [Category.id_comp, Category.comp_id, Functor.id_obj] at h
  apply E.functor.map_injective
  apply (cancel_mono (E.counitIso.hom.app (E.functor.obj x.fst))).1
  exact h.trans (E.functor_unitIso_comp x.fst).symm

/-- Unit hom right component computation. -/
@[simp] theorem DomainChange.Left.equivalence.unitIso.hom.app.snd
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : (E.functor ⋙ F) ⊡ G) :
    ((DomainChange.Left.equivalence E F G).unitIso.hom.app x).snd = 𝟙 x.snd := by
  have h := congrArg (fun f ↦ f.snd)
    ((DomainChange.Left.equivalence E F G).functor_unitIso_comp x)
  change ((DomainChange.Left.equivalence E F G).unitIso.hom.app x).snd ≫
      (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _ at h
  simpa using h

/-- Unit inverse left component computation. -/
@[simp] theorem DomainChange.Left.equivalence.unitIso.inv.app.fst
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : (E.functor ⋙ F) ⊡ G) :
    ((DomainChange.Left.equivalence E F G).unitIso.inv.app x).fst = E.unitIso.inv.app x.fst := by
  have hx :
      ((DomainChange.Left.map E.functor F G ⋙ DomainChange.Left.inverse E F G).obj x).fst =
        E.inverse.obj (E.functor.obj x.fst) := by
    simp [DomainChange.Left.map, DomainChange.Left.inverse, DomainChange.Left.transform,
      DomainChange.Left.inverseTransform, CatCospanTransform.ofIso,
      CategoricalPullback.map.obj.fst] <;> rfl
  have h := congrArg (fun f ↦ f.fst)
    ((DomainChange.Left.equivalence E F G).unitIso.inv_hom_id_app x)
  change ((DomainChange.Left.equivalence E F G).unitIso.inv.app x).fst ≫
      ((DomainChange.Left.equivalence E F G).unitIso.hom.app x).fst = 𝟙 _ at h
  simp only [DomainChange.Left.equivalence.unitIso.hom.app.fst] at h
  simp [DomainChange.Left.map, DomainChange.Left.inverse, DomainChange.Left.transform,
    DomainChange.Left.inverseTransform, CatCospanTransform.ofIso,
    CategoricalPullback.map.obj.fst] at h
  refine (cancel_mono (E.unitIso.hom.app x.fst)).1 (h.trans ?_)
  exact (E.unitIso.inv_hom_id_app x.fst).symm

/-- Unit inverse right component computation. -/
@[simp] theorem DomainChange.Left.equivalence.unitIso.inv.app.snd
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : (E.functor ⋙ F) ⊡ G) :
    ((DomainChange.Left.equivalence E F G).unitIso.inv.app x).snd = 𝟙 x.snd := by
  have hx :
      ((DomainChange.Left.map E.functor F G ⋙ DomainChange.Left.inverse E F G).obj x).snd = x.snd := by
    simp [DomainChange.Left.map, DomainChange.Left.inverse, DomainChange.Left.transform,
      DomainChange.Left.inverseTransform, CatCospanTransform.ofIso,
      CategoricalPullback.map.obj.snd] <;> rfl
  have h := congrArg (fun f ↦ f.snd)
    ((DomainChange.Left.equivalence E F G).unitIso.inv_hom_id_app x)
  change ((DomainChange.Left.equivalence E F G).unitIso.inv.app x).snd ≫
      ((DomainChange.Left.equivalence E F G).unitIso.hom.app x).snd = 𝟙 _ at h
  simp only [DomainChange.Left.equivalence.unitIso.hom.app.snd] at h
  simp [DomainChange.Left.map, DomainChange.Left.inverse, DomainChange.Left.transform,
    DomainChange.Left.inverseTransform, CatCospanTransform.ofIso,
    CategoricalPullback.map.obj.snd, Functor.comp_obj, Functor.id_obj] at h
  change ((DomainChange.Left.equivalence E F G).unitIso.inv.app x).snd ≫
      𝟙 x.snd = 𝟙 x.snd at h
  simpa using h

/-- Counit hom left component computation. -/
@[simp] theorem DomainChange.Left.equivalence.counitIso.hom.app.fst
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ G) :
    ((DomainChange.Left.equivalence E F G).counitIso.hom.app x).fst = E.counitIso.hom.app x.fst := by
  rw [DomainChange.Left.equivalence.counitIso,
    CatCospanTransform.QuasiInverse.mapCounitIso.hom.app.fst]
  change (𝟙 _ ≫ E.counitIso.hom.app x.fst ≫ 𝟙 _) = _
  simp

/-- Counit hom right component computation. -/
@[simp] theorem DomainChange.Left.equivalence.counitIso.hom.app.snd
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ G) :
    ((DomainChange.Left.equivalence E F G).counitIso.hom.app x).snd = 𝟙 x.snd := by
  rw [DomainChange.Left.equivalence.counitIso,
    CatCospanTransform.QuasiInverse.mapCounitIso.hom.app.snd]
  change (𝟙 _ ≫ 𝟙 x.snd ≫ 𝟙 _) = _
  simp

/-- Counit inverse left component computation. -/
@[simp] theorem DomainChange.Left.equivalence.counitIso.inv.app.fst
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ G) :
    ((DomainChange.Left.equivalence E F G).counitIso.inv.app x).fst = E.counitIso.inv.app x.fst := by
  rw [DomainChange.Left.equivalence.counitIso,
    CatCospanTransform.QuasiInverse.mapCounitIso.inv.app.fst]
  change (𝟙 _ ≫ E.counitIso.inv.app x.fst ≫ 𝟙 _) = _
  simp

/-- Counit inverse right component computation. -/
@[simp] theorem DomainChange.Left.equivalence.counitIso.inv.app.snd
    {A₀' : Type*} [Category A₀'] (E : A₀' ≌ A₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ G) :
    ((DomainChange.Left.equivalence E F G).counitIso.inv.app x).snd = 𝟙 x.snd := by
  rw [DomainChange.Left.equivalence.counitIso,
    CatCospanTransform.QuasiInverse.mapCounitIso.inv.app.snd]
  change (𝟙 x.snd ≫ 𝟙 x.snd ≫ 𝟙 _) = _
  simp

end CatPullbackMore

end CategoricalPullbackEquivalencesImplementation
end Limits.CategoricalPullback
end CategoryTheory
