module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Cofibered.InGroupoids

/-!
# Grothendieck and discrete realizations of covariant functors

A groupoid-valued functor `C ⥤ Grpd` realizes as a category cofibered in groupoids via the
Grothendieck construction. A set-valued functor `C ⥤ Type` realizes as a category cofibered in
sets via the category of elements, and this embedding is fully faithful.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Opposite
open scoped Bicategory BasedFunctor

variable {C : Type u} [Category.{v} C]

/-- The Grothendieck projection associated to a groupoid-valued functor. -/
abbrev Functor.groupoidCopresheafProjection (F : C ⥤ Grpd.{vS, w}) :
    Grothendieck (F ⋙ Grpd.forgetToCat) ⥤ C :=
  Grothendieck.forget (F ⋙ Grpd.forgetToCat)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every arrow of the groupoid-valued Grothendieck construction is strongly cocartesian.
The factor is obtained by inverting the image of its fiber arrow. -/
private theorem Functor.groupoidCopresheafProjection.stronglyCartesian_op
    (F : C ⥤ Grpd.{vS, w})
    {X Y : Grothendieck (F ⋙ Grpd.forgetToCat)} (φ : X ⟶ Y) :
    (Functor.groupoidCopresheafProjection F).op.IsStronglyCartesian φ.base.op φ.op := by
  refine { toIsHomLift := IsHomLift.map _, universal_property' := ?_ }
  intro Z g β hβ
  have hb : β.unop.base = φ.base ≫ g.unop := by
    letI := hβ
    exact congrArg Quiver.Hom.unop
      (IsHomLift.eq_of_isHomLift (Functor.groupoidCopresheafProjection F).op
        (g ≫ φ.base.op) β).symm
  letI : Groupoid ((F ⋙ Grpd.forgetToCat).obj Z.unop.base) :=
    inferInstanceAs (Groupoid (Grpd.forgetToCat.obj (F.obj Z.unop.base)))
  let χ : Y ⟶ Z.unop := {
    base := g.unop
    fiber := Groupoid.inv ((F.map g.unop).map φ.fiber) ≫
      eqToHom (by
        rw [hb]
        exact congrArg (fun h : F.obj X.base ⥤ F.obj Z.unop.base => h.obj X.fiber)
          (F.map_comp φ.base g.unop).symm) ≫ β.unop.fiber }
  refine ⟨χ.op, ⟨by
    change (Functor.groupoidCopresheafProjection F).op.IsHomLift g.unop.op χ.op
    exact _root_.CategoryTheory.IsHomLift.map (Functor.groupoidCopresheafProjection F).op χ.op, ?_⟩, ?_⟩
  · apply Quiver.Hom.unop_inj
    exact Grothendieck.ext _ _ hb.symm (by
      simp [χ, Grothendieck.comp_fiber, Grpd.forgetToCat])
  · intro ψ hψ
    letI := hψ.1
    have hg : g = ψ.unop.base.op := by
      simpa using (IsHomLift.eq_of_isHomLift
        (Functor.groupoidCopresheafProjection F).op g ψ)
    subst g
    obtain rfl : β = ψ ≫ φ.op := hψ.2.symm
    apply Quiver.Hom.unop_inj
    apply Grothendieck.ext ψ.unop χ (by rfl)
    simp [χ, Grothendieck.comp_fiber, Grpd.forgetToCat]

/-- The Grothendieck projection of a groupoid-valued functor is cofibered in groupoids. -/
instance Functor.groupoidCopresheafProjection.op_inGroupoids (F : C ⥤ Grpd.{vS, w}) :
    Functor.IsFibered.InGroupoids (Functor.groupoidCopresheafProjection F).op := by
  refine {
    toIsFibered := Functor.IsFibered.of_exists_isStronglyCartesian ?_
    all_isCartesian := ?_ }
  · intro a R f
    let b : Grothendieck (F ⋙ Grpd.forgetToCat) :=
      ⟨R.unop, ((F ⋙ Grpd.forgetToCat).map f.unop).toFunctor.obj a.unop.fiber⟩
    let φ : a.unop ⟶ b := ⟨f.unop, 𝟙 _⟩
    exact ⟨op b, φ.op,
      Functor.groupoidCopresheafProjection.stronglyCartesian_op F φ⟩
  · intro a b φ
    letI := Functor.groupoidCopresheafProjection.stronglyCartesian_op F φ.unop
    change (Functor.groupoidCopresheafProjection F).op.IsCartesian φ.unop.base.op φ.unop.op
    exact Functor.IsStronglyCartesian.isCartesian_of_isStronglyCartesian
      (Functor.groupoidCopresheafProjection F).op _ φ.unop.op

/-- The category cofibered in groupoids associated to a functor `C ⥤ Grpd`. -/
def Functor.ofGroupoidValued (F : C ⥤ Grpd.{vS, w}) :
    CofiberedCategoryOver.Groupoids.{u, v, max u w, max v vS} C :=
  CofiberedCategoryOver.Groupoids.ofFunctor (Functor.groupoidCopresheafProjection F)

/-- The projection of `ofGroupoidValued F` is the Grothendieck forgetful functor. -/
@[simp]
theorem Functor.ofGroupoidValued.p (F : C ⥤ Grpd.{vS, w}) :
    (Functor.ofGroupoidValued F).p = Grothendieck.forget (F ⋙ Grpd.forgetToCat) := rfl

/-- An object of the Grothendieck construction is a pair `(U, x)` with `x` in `F(U)`. -/
def Functor.ofGroupoidValued.mkObj (F : C ⥤ Grpd.{vS, w}) (U : C) (x : F.obj U) :
    Grothendieck (F ⋙ Grpd.forgetToCat) :=
  ⟨U, x⟩

/-- The Grothendieck object `(U, x)` lies over `U`. -/
@[simp]
theorem Functor.ofGroupoidValued.mkObj_base (F : C ⥤ Grpd.{vS, w}) (U : C) (x : F.obj U) :
    (Functor.groupoidCopresheafProjection F).obj (Functor.ofGroupoidValued.mkObj F U x) = U := rfl

/-- A morphism `(U, x) ⟶ (V, y)` in the Grothendieck construction is a pair `(f, a)` with
`f : U ⟶ V` and `a : F(f)(x) ⟶ y` in `F(V)`. -/
def Functor.ofGroupoidValued.mkHom (F : C ⥤ Grpd.{vS, w})
    {U V : C} {x : F.obj U} {y : F.obj V}
    (f : U ⟶ V) (a : ((F ⋙ Grpd.forgetToCat).map f).toFunctor.obj x ⟶ y) :
    Functor.ofGroupoidValued.mkObj F U x ⟶ Functor.ofGroupoidValued.mkObj F V y where
  base := f
  fiber := a

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The covariant category-of-elements projection is a discrete fibration after passing to
opposites, i.e. a category cofibered in sets. -/
instance CategoryOfElements.π.op.isDiscreteFibration (F : C ⥤ Type w) :
    Functor.IsDiscreteFibration (CategoryOfElements.π F).op := by
  constructor
  · intro R a f
    let b : F.Elements := ⟨R.unop, F.map f.unop a.unop.2⟩
    let φ : a.unop ⟶ b := ⟨f.unop, rfl⟩
    exact ⟨⟨op b, φ.op, _root_.CategoryTheory.IsHomLift.map (CategoryOfElements.π F).op φ.op⟩⟩
  · intro R a f
    refine ⟨?_⟩
    intro l m
    have canonical (l : Functor.HomLift (CategoryOfElements.π F).op f) :
        l.domain = op (⟨R.unop, F.map f.unop a.unop.2⟩ : F.Elements) := by
      rcases l with ⟨d, φ, hφ⟩
      letI := hφ
      have hd := IsHomLift.domain_eq (CategoryOfElements.π F).op f φ
      obtain ⟨⟨V, y⟩⟩ := d
      change op V = R at hd
      subst R
      have he : φ.unop.val = f.unop := by
        exact congrArg Quiver.Hom.unop
          (IsHomLift.eq_of_isHomLift (CategoryOfElements.π F).op f φ).symm
      apply congrArg op
      refine Functor.Elements.ext ⟨V, y⟩ ⟨V, F.map f.unop a.unop.2⟩ rfl ?_
      simpa [he] using (φ.unop.property).symm
    have hd : l.domain = m.domain := (canonical l).trans (canonical m).symm
    rcases l with ⟨d, φ, hφ⟩
    rcases m with ⟨e, ψ, hψ⟩
    dsimp at hd
    subst e
    have hφψ : φ = ψ := by
      apply Quiver.Hom.unop_inj
      apply (CategoryOfElements.π F).map_injective
      have h₁ := @IsHomLift.fac' _ _ _ _ (CategoryOfElements.π F).op _ _ _ _ f φ hφ
      have h₂ := @IsHomLift.fac' _ _ _ _ (CategoryOfElements.π F).op _ _ _ _ f ψ hψ
      exact congrArg Quiver.Hom.unop (h₁.trans h₂.symm)
    cases hφψ
    rfl

/-- The category cofibered in groupoids associated to a functor `C ⥤ Type`. -/
def Functor.ofTypeValued (F : C ⥤ Type w) :
    CofiberedCategoryOver.Groupoids.{u, v, max u w, v} C :=
  CofiberedCategoryOver.Groupoids.ofFunctor (CategoryOfElements.π F)

/-- The projection of `ofTypeValued F` is the category-of-elements projection. -/
@[simp]
theorem Functor.ofTypeValued.p (F : C ⥤ Type w) :
    (Functor.ofTypeValued F).p = CategoryOfElements.π F := rfl

/-- The total category of `ofTypeValued F` is the category of elements of `F`. -/
@[simp]
theorem Functor.ofTypeValued.total (F : C ⥤ Type w) :
    (Functor.ofTypeValued F).total = F.Elements := rfl

/-- A natural transformation of set-valued functors induces a morphism of the associated
categories cofibered in groupoids. -/
def Functor.ofTypeValuedMap {F G : C ⥤ Type w} (α : F ⟶ G) :
    Functor.ofTypeValued F ⟶ Functor.ofTypeValued G :=
  CofiberedCategoryOver.Groupoids.ofBasedFunctor
    (BasedFunctor.ofFunctor (CategoryOfElements.map α) (CategoryOfElements.map_π α))

/-- The total functor of `ofTypeValuedMap α` is the category-of-elements map of `α`. -/
@[simp]
theorem Functor.ofTypeValuedMap.toFunctor {F G : C ⥤ Type w} (α : F ⟶ G) :
    CofiberedCategoryOver.Groupoids.toFunctor (Functor.ofTypeValuedMap α) =
      CategoryOfElements.map α := rfl

/-- The image of `(U, x)` under a morphism of associated cofibered categories still lies over `U`. -/
theorem Functor.ofTypeValued.mappedBase {F G : C ⥤ Type w}
    (φ : Functor.ofTypeValued F ⟶ Functor.ofTypeValued G)
    {U : C} (x : F.obj U) :
    ((CofiberedCategoryOver.Groupoids.toFunctor φ).obj ⟨U, x⟩).1 = U :=
  congrFun (congrArg Functor.obj
    (CofiberedCategoryOver.Groupoids.toBasedFunctor φ).w) ⟨U, x⟩

/-- Recover a natural transformation from a morphism of associated cofibered categories. -/
def Functor.ofTypeValued.preimage {F G : C ⥤ Type w}
    (φ : Functor.ofTypeValued F ⟶ Functor.ofTypeValued G) : F ⟶ G where
  app U := TypeCat.ofHom fun (x : F.obj U) =>
    let fx := (CofiberedCategoryOver.Groupoids.toFunctor φ).obj ⟨U, x⟩
    (ConcreteCategory.hom (G.map (eqToHom (Functor.ofTypeValued.mappedBase φ x)))) fx.2
  naturality {U V} f := by
    ext x
    let H := CofiberedCategoryOver.Groupoids.toFunctor φ
    let a : F.Elements := ⟨U, x⟩
    let b : F.Elements := ⟨V, F.map f x⟩
    let k : a ⟶ b := ⟨f, rfl⟩
    have hw := Functor.congr_hom
      (CofiberedCategoryOver.Groupoids.toBasedFunctor φ).w k
    change (H.map k).val = eqToHom (Functor.ofTypeValued.mappedBase φ x) ≫ f ≫
      eqToHom (Functor.ofTypeValued.mappedBase φ (F.map f x)).symm at hw
    have he : eqToHom (Functor.ofTypeValued.mappedBase φ x) ≫ f =
        (H.map k).val ≫ eqToHom (Functor.ofTypeValued.mappedBase φ (F.map f x)) := by
      rw [hw]
      simp
    have hk := (H.map k).property
    symm
    change G.map f (G.map (eqToHom (Functor.ofTypeValued.mappedBase φ x))
      (H.obj a).2) = G.map (eqToHom (Functor.ofTypeValued.mappedBase φ (F.map f x)))
      (H.obj b).2
    rw [← hk]
    simp only [← Functor.map_comp_apply]
    exact congrArg (fun t : (H.obj a).1 ⟶ V => G.map t (H.obj a).2) he

/-- The realization of the identity natural transformation is the identity cofibered morphism. -/
theorem Functor.ofTypeValuedMap.id (F : C ⥤ Type w) :
    Functor.ofTypeValuedMap (𝟙 F) = 𝟙 (Functor.ofTypeValued F) := rfl

/-- Realization of set-valued natural transformations preserves composition. -/
theorem Functor.ofTypeValuedMap.comp {F G H : C ⥤ Type w} (α : F ⟶ G) (β : G ⟶ H) :
    Functor.ofTypeValuedMap (α ≫ β) =
      Functor.ofTypeValuedMap α ≫ Functor.ofTypeValuedMap β := rfl

/-- The discrete embedding of `C ⥤ Type` into categories cofibered in groupoids over `C`. -/
def Functor.ofTypeValuedFunctor :
    (C ⥤ Type w) ⥤ CofiberedCategoryOver.Groupoids.{u, v, max u w, v} C where
  obj := Functor.ofTypeValued
  map := Functor.ofTypeValuedMap
  map_id := Functor.ofTypeValuedMap.id
  map_comp := Functor.ofTypeValuedMap.comp

/-- Applying `ofTypeValuedMap` and then `preimage` recovers the original natural transformation. -/
theorem Functor.ofTypeValued.preimage_map {F G : C ⥤ Type w} (α : F ⟶ G) :
    Functor.ofTypeValued.preimage (Functor.ofTypeValuedMap α) = α := by
  ext U x
  change (G.map (eqToHom _)) ((α.app U) x) = (α.app U) x
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Applying `preimage` and then `ofTypeValuedMap` recovers the original cofibered morphism. -/
theorem Functor.ofTypeValued.map_preimage {F G : C ⥤ Type w}
    (φ : Functor.ofTypeValued F ⟶ Functor.ofTypeValued G) :
    Functor.ofTypeValuedMap (Functor.ofTypeValued.preimage φ) = φ := by
  apply Bicategory.InducedBicategory.hom_ext
  have based_ext {P Q : (Functor.ofTypeValued F).toBasedCategory ⥤ᵇ
      (Functor.ofTypeValued G).toBasedCategory}
      (h : P.toFunctor = Q.toFunctor) : P = Q := by
    rcases P with ⟨P, hP⟩
    rcases Q with ⟨Q, hQ⟩
    cases h
    rfl
  apply based_ext
  have hobj (a : F.Elements) :
      (CategoryOfElements.map (Functor.ofTypeValued.preimage φ)).obj a =
      (CofiberedCategoryOver.Groupoids.toFunctor φ).obj a := by
    refine Functor.Elements.ext _ _ (Functor.ofTypeValued.mappedBase φ a.2).symm ?_
    change G.map (eqToHom (Functor.ofTypeValued.mappedBase φ a.2).symm)
      (G.map (eqToHom (Functor.ofTypeValued.mappedBase φ a.2)) _) = _
    simp only [← Functor.map_comp_apply, eqToHom_trans, eqToHom_refl,
      Functor.map_id_apply]
    cases a
    rfl
  refine Functor.ext hobj (fun (a b : F.Elements) (f : a ⟶ b) => ?_)
  apply (CategoryOfElements.π G).map_injective
  have hw := Functor.congr_hom
    (CofiberedCategoryOver.Groupoids.toBasedFunctor φ).w f
  change ((CofiberedCategoryOver.Groupoids.toFunctor φ).map f).val =
    eqToHom (Functor.ofTypeValued.mappedBase φ a.2) ≫ f.val ≫
      eqToHom (Functor.ofTypeValued.mappedBase φ b.2).symm at hw
  change f.val = (CategoryOfElements.π G).map
    (eqToHom (hobj a) ≫ (CofiberedCategoryOver.Groupoids.toFunctor φ).map f ≫
      eqToHom (hobj b).symm)
  rw [(CategoryOfElements.π G).map_comp, (CategoryOfElements.π G).map_comp,
    eqToHom_map, eqToHom_map]
  change f.val = eqToHom (congrArg (fun x : G.Elements => x.1) (hobj a)) ≫
    ((CofiberedCategoryOver.Groupoids.toFunctor φ).map f).val ≫
      eqToHom (congrArg (fun x : G.Elements => x.1) (hobj b).symm)
  rw [hw]
  simp

/-- The discrete embedding is fully faithful on hom-sets. -/
theorem Functor.ofTypeValuedMap.bijective {F G : C ⥤ Type w} :
    Function.Bijective
      (Functor.ofTypeValuedMap : (F ⟶ G) →
        (Functor.ofTypeValued F ⟶ Functor.ofTypeValued G)) := by
  constructor
  · intro α β h
    calc
      α = Functor.ofTypeValued.preimage (Functor.ofTypeValuedMap α) :=
        (Functor.ofTypeValued.preimage_map α).symm
      _ = Functor.ofTypeValued.preimage (Functor.ofTypeValuedMap β) := congrArg _ h
      _ = β := Functor.ofTypeValued.preimage_map β
  · intro φ
    exact ⟨Functor.ofTypeValued.preimage φ,
      Functor.ofTypeValued.map_preimage φ⟩

end CategoryTheory
