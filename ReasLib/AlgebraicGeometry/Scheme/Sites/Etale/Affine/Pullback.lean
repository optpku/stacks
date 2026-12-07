module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback

/-!
# Affine étale pullback

This file constructs affine étale base change along affine morphisms and its
comparison with ordinary étale pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.AffineEtale

variable {S T : Scheme.{u}}

/-- The affine étale object obtained by base change along an affine morphism. -/
noncomputable def pullbackObj (f : T ⟶ S) [IsAffineHom f] (U : S.AffineEtale) :
    T.AffineEtale :=
  let h_affine : IsAffine (CategoryTheory.Limits.pullback U.hom f) :=
    @isAffine_of_isAffineHom _ _ (CategoryTheory.Limits.pullback.fst U.hom f)
      (MorphismProperty.pullback_fst _ _ (show IsAffineHom f from inferInstance))
      (isAffine_Spec _)
  let h_iso : Etale (@Scheme.isoSpec _ h_affine).inv :=
    MorphismProperty.of_isIso @Etale _
  let h_snd : Etale (CategoryTheory.Limits.pullback.snd U.hom f) :=
    MorphismProperty.pullback_snd _ _ U.prop
  let h_map : Etale
      ((@Scheme.isoSpec _ h_affine).inv ≫ CategoryTheory.Limits.pullback.snd U.hom f) :=
    MorphismProperty.comp_mem @Etale _ _ h_iso h_snd
  @AffineEtale.mk _ _
    ((@Scheme.isoSpec _ h_affine).inv ≫ CategoryTheory.Limits.pullback.snd U.hom f) h_map

/-- The morphism of spectra underlying affine étale base change. -/
noncomputable def pullbackMapScheme (f : T ⟶ S) [IsAffineHom f]
    {U V : S.AffineEtale} (g : U ⟶ V) :
    Spec Γ(CategoryTheory.Limits.pullback U.hom f, ⊤) ⟶
      Spec Γ(CategoryTheory.Limits.pullback V.hom f, ⊤) :=
  let hU : IsAffine (CategoryTheory.Limits.pullback U.hom f) :=
    @isAffine_of_isAffineHom _ _ (CategoryTheory.Limits.pullback.fst U.hom f)
      (MorphismProperty.pullback_fst _ _ (show IsAffineHom f from inferInstance))
      (isAffine_Spec _)
  let hV : IsAffine (CategoryTheory.Limits.pullback V.hom f) :=
    @isAffine_of_isAffineHom _ _ (CategoryTheory.Limits.pullback.fst V.hom f)
      (MorphismProperty.pullback_fst _ _ (show IsAffineHom f from inferInstance))
      (isAffine_Spec _)
  (@Scheme.isoSpec _ hU).inv ≫
    CategoryTheory.Limits.pullback.map U.hom f V.hom f (Scheme.Spec.map g.left) (𝟙 T) (𝟙 S)
      ((Category.comp_id U.hom).trans g.w.symm)
      ((Category.comp_id f).trans (Category.id_comp f).symm) ≫
    (@Scheme.isoSpec _ hV).hom

/-- `Spec.map` in its ring-morphism notation also cancels the functor's
specified fully faithful preimage. -/
@[simp]
theorem specMap_functorPreimage {R S : CommRingCatᵒᵖ}
    (g : Scheme.Spec.obj R ⟶ Scheme.Spec.obj S) :
    Spec.map (Scheme.Spec.preimage g).unop = g :=
  Scheme.Spec.map_preimage g

set_option backward.isDefEq.respectTransparency false in
/-- The spectrum morphism of `pullbackMapScheme` commutes with the structure morphisms to `T`. -/
theorem pullbackMapScheme_over (f : T ⟶ S) [IsAffineHom f]
    {U V : S.AffineEtale} (g : U ⟶ V) :
    Scheme.Spec.map (Scheme.Spec.preimage (pullbackMapScheme f g)) ≫
        (pullbackObj f V).hom =
      (pullbackObj f U).hom := by
  simp [pullbackMapScheme, pullbackObj, Category.assoc]

/-- The morphism obtained by affine étale base change. -/
noncomputable def pullbackMap (f : T ⟶ S) [IsAffineHom f]
    {U V : S.AffineEtale} (g : U ⟶ V) :
    pullbackObj f U ⟶ pullbackObj f V :=
  MorphismProperty.CostructuredArrow.homMk
    (Scheme.Spec.preimage (pullbackMapScheme f g)) trivial
    (pullbackMapScheme_over f g)

set_option backward.isDefEq.respectTransparency false in
/-- Affine étale base change preserves identity morphisms. -/
theorem pullbackMap_id (f : T ⟶ S) [IsAffineHom f] (U : S.AffineEtale) :
    pullbackMap f (𝟙 U) = 𝟙 (pullbackObj f U) := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  change Scheme.Spec.preimage (pullbackMapScheme f (𝟙 U)) = 𝟙 _
  apply Scheme.Spec.map_injective
  rw [Scheme.Spec.map_preimage, Scheme.Spec.map_id]
  unfold pullbackMapScheme
  simp only [show (𝟙 U : U ⟶ U).left = 𝟙 U.left from rfl, Scheme.Spec.map_id]
  simp
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Affine étale base change preserves composition. -/
theorem pullbackMap_comp (f : T ⟶ S) [IsAffineHom f]
    {U V W : S.AffineEtale} (g : U ⟶ V) (h : V ⟶ W) :
    pullbackMap f (g ≫ h) = pullbackMap f g ≫ pullbackMap f h := by
  apply MorphismProperty.CostructuredArrow.Hom.ext
  change Scheme.Spec.preimage (pullbackMapScheme f (g ≫ h)) =
    Scheme.Spec.preimage (pullbackMapScheme f g) ≫
      Scheme.Spec.preimage (pullbackMapScheme f h)
  rw [← Functor.preimage_comp]
  congr 1
  unfold pullbackMapScheme
  simp only [show (g ≫ h).left = g.left ≫ h.left from rfl, Scheme.Spec.map_comp,
    Category.assoc, Iso.hom_inv_id_assoc,
    CategoryTheory.Limits.pullback.map_comp_assoc, Category.id_comp]

/-- Base change along an affine morphism on affine étale sites. -/
noncomputable def pullback (f : T ⟶ S) [IsAffineHom f] :
    S.AffineEtale ⥤ T.AffineEtale where
  obj := pullbackObj f
  map := pullbackMap f
  map_id := pullbackMap_id f
  map_comp := pullbackMap_comp f

/-- Equal base morphisms induce canonically isomorphic affine étale pullbacks.
This only transports along an equality of scheme morphisms. -/
noncomputable def pullbackCongr {f g : T ⟶ S} [IsAffineHom f] [IsAffineHom g]
    (h : f = g) : pullback f ≅ pullback g := by
  subst g
  exact Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- The comparison at an affine étale object between ordinary and affine étale pullback. -/
noncomputable def pullbackSpecIsoApp (f : T ⟶ S) [IsAffineHom f]
    (U : S.AffineEtale) :
    (AffineEtale.Spec S ⋙ smallEtalePullback f).obj U ≅
      (pullback f ⋙ AffineEtale.Spec T).obj U :=
  let h_affine : IsAffine (CategoryTheory.Limits.pullback U.hom f) :=
    @isAffine_of_isAffineHom _ _ (CategoryTheory.Limits.pullback.fst U.hom f)
      (MorphismProperty.pullback_fst _ _ (show IsAffineHom f from inferInstance))
      (isAffine_Spec _)
  MorphismProperty.Over.isoMk
    (@Scheme.isoSpec _ h_affine) (by
      change (@Scheme.isoSpec _ h_affine).hom ≫
        ((@Scheme.isoSpec _ h_affine).inv ≫ _) = _
      simp only [Iso.hom_inv_id_assoc]
      rfl)

/-- The forward comparison is the canonical map to the spectrum of global
sections of the chosen pullback. -/
theorem pullbackSpecIsoApp_hom_left (f : T ⟶ S) [IsAffineHom f]
    (U : S.AffineEtale) :
    let h_affine : IsAffine (CategoryTheory.Limits.pullback U.hom f) :=
      @isAffine_of_isAffineHom _ _ (CategoryTheory.Limits.pullback.fst U.hom f)
        (MorphismProperty.pullback_fst _ _ (show IsAffineHom f from inferInstance))
        (isAffine_Spec _)
    (pullbackSpecIsoApp f U).hom.left = (@Scheme.isoSpec _ h_affine).hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The natural comparison between ordinary and affine étale pullback. -/
noncomputable def pullbackSpecIso (f : T ⟶ S) [IsAffineHom f] :
    AffineEtale.Spec S ⋙ smallEtalePullback f ≅
      pullback f ⋙ AffineEtale.Spec T :=
  NatIso.ofComponents (pullbackSpecIsoApp f) (by
    intro U V g
    apply MorphismProperty.Over.Hom.ext
    change ((smallEtalePullback f).map ((AffineEtale.Spec S).map g)).left ≫
        (pullbackSpecIsoApp f V).hom.left =
      (pullbackSpecIsoApp f U).hom.left ≫
        Scheme.Spec.map (Scheme.Spec.preimage (pullbackMapScheme f g))
    rw [Functor.map_preimage, pullbackSpecIsoApp_hom_left, pullbackSpecIsoApp_hom_left]
    dsimp [pullbackMapScheme]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The identity comparison on the ordinary étale site, with the pullback
projection as its forward map. -/
noncomputable def ordinaryPullbackId (S : Scheme.{u}) :
    smallEtalePullback (𝟙 S) ≅ 𝟭 S.Etale :=
  NatIso.ofComponents (fun U =>
    MorphismProperty.Over.isoMk {
      hom := CategoryTheory.Limits.pullback.fst U.hom (𝟙 S)
      inv := CategoryTheory.Limits.pullback.lift (𝟙 U.left) U.hom (by simp)
      hom_inv_id := by
        apply CategoryTheory.Limits.pullback.hom_ext
        · simp
        · simpa [Category.assoc] using
            (CategoryTheory.Limits.pullback.condition (f := U.hom) (g := 𝟙 S))
      inv_hom_id := by simp }
      (by simpa using
        (CategoryTheory.Limits.pullback.condition (f := U.hom) (g := 𝟙 S))))
    (by
      intro U V h
      apply MorphismProperty.Over.Hom.ext
      change CategoryTheory.Limits.pullback.lift
          (CategoryTheory.Limits.pullback.fst U.hom (𝟙 S) ≫ h.left)
          (CategoryTheory.Limits.pullback.snd U.hom (𝟙 S)) _ ≫
          CategoryTheory.Limits.pullback.fst V.hom (𝟙 S) =
        CategoryTheory.Limits.pullback.fst U.hom (𝟙 S) ≫ h.left
      exact CategoryTheory.Limits.pullback.lift_fst _ _ _)

/-- Affine étale pullback along the identity is canonically the identity.
The fully faithful `Spec` inverse lifts the specified projection comparison;
it does not choose an arbitrary equivalence of categories. -/
noncomputable def pullbackId (S : Scheme.{u}) : pullback (𝟙 S) ≅ 𝟭 S.AffineEtale :=
  ((Functor.whiskeringRight S.AffineEtale S.AffineEtale S.Etale).obj
    (AffineEtale.Spec S)).preimageIso
      ((pullbackSpecIso (𝟙 S)).symm ≪≫
        Functor.isoWhiskerLeft (AffineEtale.Spec S) (ordinaryPullbackId S) ≪≫
        Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)

/-- The canonical composition comparison for actual affine étale pullback.
It is induced by the universal property of the iterated scheme pullback. -/
noncomputable def pullbackComp {R : Scheme.{u}} (f : T ⟶ S) (g : R ⟶ T)
    [IsAffineHom f] [IsAffineHom g] :
    pullback f ⋙ pullback g ≅ pullback (g ≫ f) :=
  ((Functor.whiskeringRight S.AffineEtale R.AffineEtale R.Etale).obj
    (AffineEtale.Spec R)).preimageIso
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (pullback f) (pullbackSpecIso g).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (pullbackSpecIso f).symm (smallEtalePullback g) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (AffineEtale.Spec S)
          (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).symm ≪≫
        pullbackSpecIso (g ≫ f))

/-- The projection from affine base change to the original affine scheme. -/
noncomputable def pullbackFst (f : T ⟶ S) [IsAffineHom f] (U : S.AffineEtale) :
    Scheme.Spec.obj ((pullback f).obj U).left ⟶ Scheme.Spec.obj U.left :=
  (pullbackSpecIsoApp f U).inv.left ≫ CategoryTheory.Limits.pullback.fst U.hom f
set_option backward.isDefEq.respectTransparency false in
/-- Maps over the base into an affine pullback are determined by the first projection. -/
theorem pullbackFst_ext (f : T ⟶ S) [IsAffineHom f] {W : T.AffineEtale} {U : S.AffineEtale}
    (a b : W ⟶ (pullback f).obj U)
    (h : Scheme.Spec.map a.left ≫ pullbackFst f U = Scheme.Spec.map b.left ≫ pullbackFst f U) : a = b := by
  apply (AffineEtale.Spec T).map_injective
  apply MorphismProperty.Over.Hom.ext
  apply (cancel_mono (pullbackSpecIsoApp f U).inv.left).mp
  apply CategoryTheory.Limits.pullback.hom_ext
  · exact h
  · change Scheme.Spec.map a.left ≫ (pullbackSpecIsoApp f U).inv.left ≫
        CategoryTheory.Limits.pullback.snd U.hom f = _
    change Scheme.Spec.map a.left ≫ (pullbackObj f U).hom =
      Scheme.Spec.map b.left ≫ (pullbackObj f U).hom
    exact a.w.trans b.w.symm
set_option backward.isDefEq.respectTransparency false in
/-- The first projection is natural in the affine étale object. -/
@[reassoc]
theorem pullback_map_fst (f : T ⟶ S) [IsAffineHom f] {U V : S.AffineEtale} (g : U ⟶ V) :
    Scheme.Spec.map ((pullback f).map g).left ≫ pullbackFst f V =
      pullbackFst f U ≫ Scheme.Spec.map g.left := by
  have hn := congrArg (fun k => k.left) ((pullbackSpecIso f).inv.naturality g)
  change Scheme.Spec.map ((pullback f).map g).left ≫
      (pullbackSpecIsoApp f V).inv.left =
    (pullbackSpecIsoApp f U).inv.left ≫
      ((smallEtalePullback f).map ((AffineEtale.Spec S).map g)).left at hn
  dsimp only [pullbackFst]
  rw [← Category.assoc, hn, Category.assoc]
  change (pullbackSpecIsoApp f U).inv.left ≫
      CategoryTheory.Limits.pullback.lift
        (CategoryTheory.Limits.pullback.fst U.hom f ≫ Scheme.Spec.map g.left)
        (CategoryTheory.Limits.pullback.snd U.hom f) _ ≫
        CategoryTheory.Limits.pullback.fst V.hom f = _
  rw [CategoryTheory.Limits.pullback.lift_fst]
  exact (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem specMap_whiskeringRight_preimage_app {C : Type*} [Category C]
    {F G : C ⥤ T.AffineEtale} (α : F ⋙ AffineEtale.Spec T ⟶ G ⋙ AffineEtale.Spec T)
    (X : C) :
    Scheme.Spec.map (((Functor.whiskeringRight C T.AffineEtale T.Etale).obj
      (AffineEtale.Spec T)).preimage α |>.app X).left = (α.app X).left := by
  exact congrArg (fun f => f.left)
    (NatTrans.congr_app (((Functor.whiskeringRight C T.AffineEtale T.Etale).obj
      (AffineEtale.Spec T)).map_preimage α) X)
set_option backward.isDefEq.respectTransparency false in
/-- The unit comparison is the first projection. -/
theorem pullbackId_hom_left (S : Scheme.{u}) (U : S.AffineEtale) :
    Scheme.Spec.map ((pullbackId S).hom.app U).left = pullbackFst (𝟙 S) U := by
  unfold pullbackId
  change Scheme.Spec.map ((((Functor.whiskeringRight S.AffineEtale S.AffineEtale
    S.Etale).obj (AffineEtale.Spec S)).preimage _).app U).left = _
  rw [specMap_whiskeringRight_preimage_app]
  change (pullbackSpecIsoApp (𝟙 S) U).inv.left ≫
      CategoryTheory.Limits.pullback.fst U.hom (𝟙 S) ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.comp_id]
  rfl
private theorem etale_comp_left (R : Scheme.{u}) {A B C : R.Etale}
    (a : A ⟶ B) (b : B ⟶ C) : (a ≫ b).left = a.left ≫ b.left := rfl
set_option backward.isDefEq.respectTransparency false in
/-- The composition comparison identifies the two iterated first projections. -/
@[reassoc]
theorem pullbackComp_hom_fst {R : Scheme.{u}} (f : T ⟶ S) (g : R ⟶ T)
    [IsAffineHom f] [IsAffineHom g] (U : S.AffineEtale) :
    Scheme.Spec.map ((pullbackComp f g).hom.app U).left ≫ pullbackFst (g ≫ f) U =
      pullbackFst g ((pullback f).obj U) ≫ pullbackFst f U := by
  unfold pullbackComp
  change Scheme.Spec.map ((((Functor.whiskeringRight S.AffineEtale R.AffineEtale
    R.Etale).obj (AffineEtale.Spec R)).preimage _).app U).left ≫ _ = _
  rw [specMap_whiskeringRight_preimage_app]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp]
  simp only [etale_comp_left R, Category.assoc]
  change (pullbackSpecIsoApp g ((pullback f).obj U)).inv.left ≫
      ((smallEtalePullback g).map (pullbackSpecIsoApp f U).inv).left ≫
      ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f).inv.app
        ((AffineEtale.Spec S).obj U)).left ≫
      (pullbackSpecIsoApp (g ≫ f) U).hom.left ≫
      (pullbackSpecIsoApp (g ≫ f) U).inv.left ≫
        CategoryTheory.Limits.pullback.fst U.hom (g ≫ f) = _
  have hs : (pullbackSpecIsoApp (g ≫ f) U).hom.left ≫
      (pullbackSpecIsoApp (g ≫ f) U).inv.left = 𝟙 _ :=
    congrArg (fun a => a.left) (pullbackSpecIsoApp (g ≫ f) U).hom_inv_id
  rw [← Category.assoc (pullbackSpecIsoApp (g ≫ f) U).hom.left, hs, Category.id_comp]
  let e := MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) g f
  let A := (AffineEtale.Spec S).obj U
  have hi : (e.inv.app A).left ≫ (e.hom.app A).left = 𝟙 _ :=
    congrArg (fun a => a.left) (e.app A).inv_hom_id
  have hh := MorphismProperty.Over.pullbackComp_left_fst_fst
    (P := @Etale) (Q := ⊤) g f A
  change (e.hom.app A).left ≫
      CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.snd U.hom f) g ≫
        CategoryTheory.Limits.pullback.fst U.hom f =
      CategoryTheory.Limits.pullback.fst U.hom (g ≫ f) at hh
  have he : (e.inv.app A).left ≫ CategoryTheory.Limits.pullback.fst U.hom (g ≫ f) =
      CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.snd U.hom f) g ≫
        CategoryTheory.Limits.pullback.fst U.hom f := by
    rw [← hh, ← Category.assoc (e.inv.app A).left, hi, Category.id_comp]
  rw [he]
  have hm : ((smallEtalePullback g).map (pullbackSpecIsoApp f U).inv).left ≫
      CategoryTheory.Limits.pullback.fst (CategoryTheory.Limits.pullback.snd U.hom f) g =
    CategoryTheory.Limits.pullback.fst (pullbackObj f U).hom g ≫
      (pullbackSpecIsoApp f U).inv.left :=
    CategoryTheory.Limits.pullback.lift_fst _ _ _
  rw [reassoc_of% hm]
  simp only [pullbackFst, Category.assoc]
  rfl
set_option backward.isDefEq.respectTransparency false in
/-- Transport along equality of base morphisms preserves the first projection. -/
@[reassoc]
theorem pullbackCongr_hom_fst {f g : T ⟶ S} [IsAffineHom f] [IsAffineHom g]
    (h : f = g) (U : S.AffineEtale) :
    Scheme.Spec.map ((pullbackCongr h).hom.app U).left ≫ pullbackFst g U = pullbackFst f U := by
  subst g
  change Scheme.Spec.map (𝟙 ((pullback f).obj U).left) ≫ pullbackFst f U = pullbackFst f U
  exact (congrArg (fun a => a ≫ pullbackFst f U)
    (Scheme.Spec.map_id ((pullback f).obj U).left)).trans
    (Category.id_comp _)

end AlgebraicGeometry.Scheme.AffineEtale
