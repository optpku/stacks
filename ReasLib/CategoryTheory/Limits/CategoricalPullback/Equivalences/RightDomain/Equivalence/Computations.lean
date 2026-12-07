module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.RightDomain.Equivalence.Construction

/-!
# Computations for right-domain equivalence transport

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

/-- The inverse retained by `DomainChange.Right.quasiInverse` is explicit inverse right-domain change. -/
@[simp] theorem DomainChange.Right.quasiInverse.inverse
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    (DomainChange.Right.quasiInverse E F G).inverse = DomainChange.Right.inverse E F G := rfl

/-- The forward functor projection of right-domain congruence. -/
@[simp] theorem DomainChange.Right.equivalence.functor
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    (DomainChange.Right.equivalence E F G).functor = DomainChange.Right.map E.functor F G := rfl

/-- The inverse functor projection of right-domain congruence. -/
@[simp] theorem DomainChange.Right.equivalence.inverse
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    (DomainChange.Right.equivalence E F G).inverse = DomainChange.Right.inverse E F G := rfl

/-- The counit projection of right-domain congruence. -/
@[simp] theorem DomainChange.Right.equivalence.counitIso
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    (DomainChange.Right.equivalence E F G).counitIso =
      (DomainChange.Right.transformQuasiInverse E F G).mapCounitIso := rfl

/-- The unit projection of right-domain congruence. -/
theorem DomainChange.Right.equivalence.unitIso
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀) :
    (DomainChange.Right.equivalence E F G).unitIso =
      Equivalence.adjointifyη (DomainChange.Right.transformQuasiInverse E F G).mapUnitIso
        (DomainChange.Right.transformQuasiInverse E F G).mapCounitIso := rfl

/-- Unit hom left component computation. -/
@[simp] theorem DomainChange.Right.equivalence.unitIso.hom.app.fst
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ (E.functor ⋙ G)) :
    ((DomainChange.Right.equivalence E F G).unitIso.hom.app x).fst = 𝟙 x.fst := by
  have h := congrArg (fun f ↦ f.fst)
    ((DomainChange.Right.equivalence E F G).functor_unitIso_comp x)
  change ((DomainChange.Right.equivalence E F G).unitIso.hom.app x).fst ≫
      (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _ at h
  simpa using h
/-- Unit hom right component computation. -/
@[simp] theorem DomainChange.Right.equivalence.unitIso.hom.app.snd
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ (E.functor ⋙ G)) :
    ((DomainChange.Right.equivalence E F G).unitIso.hom.app x).snd = E.unitIso.hom.app x.snd := by
  have h := congrArg (fun f ↦ f.snd)
    ((DomainChange.Right.equivalence E F G).functor_unitIso_comp x)
  change E.functor.map
      ((DomainChange.Right.equivalence E F G).unitIso.hom.app x).snd ≫
      (𝟙 _ ≫ E.counitIso.hom.app (E.functor.obj x.snd) ≫ 𝟙 _) = 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  apply E.functor.map_injective
  apply (cancel_mono (E.counitIso.hom.app (E.functor.obj x.snd))).mp
  exact h.trans (E.functor_unitIso_comp x.snd).symm
/-- Unit inverse left component computation. -/
@[simp] theorem DomainChange.Right.equivalence.unitIso.inv.app.fst
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ (E.functor ⋙ G)) :
    ((DomainChange.Right.equivalence E F G).unitIso.inv.app x).fst = 𝟙 x.fst := by
  have h := congrArg (fun f ↦ f.fst)
    ((DomainChange.Right.equivalence E F G).unitIso.app x).hom_inv_id
  change ((DomainChange.Right.equivalence E F G).unitIso.hom.app x).fst ≫
      ((DomainChange.Right.equivalence E F G).unitIso.inv.app x).fst = 𝟙 _ at h
  rw [DomainChange.Right.equivalence.unitIso.hom.app.fst] at h
  exact (Category.id_comp _).symm.trans h
/-- Unit inverse right component computation. -/
@[simp] theorem DomainChange.Right.equivalence.unitIso.inv.app.snd
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ (E.functor ⋙ G)) :
    ((DomainChange.Right.equivalence E F G).unitIso.inv.app x).snd = E.unitIso.inv.app x.snd := by
  have h := congrArg (fun f ↦ f.snd)
    ((DomainChange.Right.equivalence E F G).unitIso.app x).hom_inv_id
  change ((DomainChange.Right.equivalence E F G).unitIso.hom.app x).snd ≫
      ((DomainChange.Right.equivalence E F G).unitIso.inv.app x).snd = 𝟙 _ at h
  rw [DomainChange.Right.equivalence.unitIso.hom.app.snd] at h
  apply (cancel_epi (E.unitIso.hom.app x.snd)).mp
  exact h.trans (E.unitIso.app x.snd).hom_inv_id.symm
/-- Counit hom left component computation. -/
@[simp] theorem DomainChange.Right.equivalence.counitIso.hom.app.fst
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ G) :
    ((DomainChange.Right.equivalence E F G).counitIso.hom.app x).fst = 𝟙 x.fst := by
  rw [DomainChange.Right.equivalence.counitIso,
    CatCospanTransform.QuasiInverse.mapCounitIso.hom.app.fst]
  change (𝟙 _ ≫ 𝟙 x.fst ≫ 𝟙 _) = _
  simp only [Category.comp_id]
/-- Counit hom right component computation. -/
@[simp] theorem DomainChange.Right.equivalence.counitIso.hom.app.snd
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ G) :
    ((DomainChange.Right.equivalence E F G).counitIso.hom.app x).snd = E.counitIso.hom.app x.snd := by
  rw [DomainChange.Right.equivalence.counitIso,
    CatCospanTransform.QuasiInverse.mapCounitIso.hom.app.snd]
  change (𝟙 _ ≫ E.counitIso.hom.app x.snd ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]
/-- Counit inverse left component computation. -/
@[simp] theorem DomainChange.Right.equivalence.counitIso.inv.app.fst
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ G) :
    ((DomainChange.Right.equivalence E F G).counitIso.inv.app x).fst = 𝟙 x.fst := by
  rw [DomainChange.Right.equivalence.counitIso,
    CatCospanTransform.QuasiInverse.mapCounitIso.inv.app.fst]
  change (𝟙 _ ≫ 𝟙 x.fst ≫ 𝟙 _) = _
  simp only [Category.comp_id]
/-- Counit inverse right component computation. -/
@[simp] theorem DomainChange.Right.equivalence.counitIso.inv.app.snd
    {B₀' : Type*} [Category B₀'] (E : B₀' ≌ B₀) (F : A₀ ⥤ D₀) (G : B₀ ⥤ D₀)
    (x : F ⊡ G) :
    ((DomainChange.Right.equivalence E F G).counitIso.inv.app x).snd = E.counitIso.inv.app x.snd := by
  rw [DomainChange.Right.equivalence.counitIso,
    CatCospanTransform.QuasiInverse.mapCounitIso.inv.app.snd]
  change (𝟙 _ ≫ E.counitIso.inv.app x.snd ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

end CatPullbackMore

end CategoricalPullbackEquivalencesImplementation
end Limits.CategoricalPullback
end CategoryTheory
