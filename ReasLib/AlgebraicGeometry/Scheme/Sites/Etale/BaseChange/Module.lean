module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Forget
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.LocallyQuasiFinite
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open CategoryTheory.Functor.RightDerived
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u v w z

namespace AlgebraicGeometry.Scheme.Etale.Universe

section Postcomposition

universe uC vC uD vD uH vH dC dD

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual K-injective universal witness is absolute: any specified
cochain right-derived model can be postcomposed with an arbitrary functor.
The unit remains the postcomposition of the specified cochain unit. -/
theorem cochainRightDerived_postcompose
    {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    [HasDerivedCategory.{dC} C] [HasDerivedCategory.{dD} D]
    [IsGrothendieckAbelian.{z} C]
    (F : C ⥤ D) [F.Additive]
    (RF : DerivedCategory C ⥤ DerivedCategory D)
    (β : RightDerived.Cochain.toDerived F ⟶ DerivedCategory.Q ⋙ RF)
    [RF.IsRightDerivedFunctor β (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))]
    {H : Type uH} [Category.{vH} H] (G : DerivedCategory D ⥤ H) :
    (RF ⋙ G).IsRightDerivedFunctor
      (whiskerRight β G ≫ (Functor.associator _ _ _).hom)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) := by
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let L := DerivedCategory.Qh (C := C)
  let V := HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ)
  let W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  let U := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)
  let T := KInjectiveModel.derived.{z} F
  let α := KInjectiveModel.unit.{z} F
  let αh := KInjectiveModel.Homotopy.unit.{z} F
  let e : T ≅ RF := rightDerivedUnique (RF := T) (RF' := RF)
    (α := α) (α'₂ := β) (W := U)
  let βh := αh ≫ whiskerLeft L e.hom
  letI : RF.IsRightDerivedFunctor βh W :=
    (isRightDerivedFunctor_iff_of_iso (RF := T) (RF' := RF)
      (α := αh) (α' := βh) (W := W) e rfl).mp inferInstance
  let γh := whiskerRight βh G ≫ (Functor.associator L RF G).hom
  letI : (RF ⋙ G).IsRightDerivedFunctor γh W :=
    KInjectiveModel.Homotopy.postcompose F RF βh G
  letI : (q ⋙ L).IsLocalization U :=
    Functor.IsLocalization.of_iso _ (DerivedCategory.quotientCompQhIso C).symm
  let γ₀ := whiskerLeft q γh ≫ (Functor.associator q L (RF ⋙ G)).inv
  letI : (RF ⋙ G).IsRightDerivedFunctor γ₀ U :=
    RightDerived.Composition.isRightDerivedFunctor_precomp q V L W U
      (Functor.Homotopy.toDerived F ⋙ G) (RF ⋙ G) γh
  let γ := γ₀ ≫ whiskerRight (DerivedCategory.quotientCompQhIso C).hom (RF ⋙ G)
  letI : (RF ⋙ G).IsRightDerivedFunctor γ U :=
    RightDerived.Composition.isRightDerivedFunctor_of_iso_localization U
      (DerivedCategory.quotientCompQhIso C) _ (RF ⋙ G) γ₀
  let i : q ⋙ (Functor.Homotopy.toDerived F ⋙ G) ≅
      RightDerived.Cochain.toDerived F ⋙ G :=
    (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight (Functor.Homotopy.cochainIso F) G
  have hβ : α ≫ whiskerLeft DerivedCategory.Q e.hom = β := by
    simpa only [e, rightDerivedUnique, rightDerivedNatIso_hom, Iso.refl_hom,
      Category.id_comp] using
      (rightDerivedNatTrans_fac T RF α β U (𝟙 _))
  have hγ : γ ≫ whiskerLeft DerivedCategory.Q (Iso.refl (RF ⋙ G)).hom =
      i.hom ≫ (whiskerRight β G ≫ (Functor.associator _ _ _).hom) := by
    ext A
    have h : α.app A ≫ T.map ((DerivedCategory.quotientCompQhIso C).inv.app A) ≫
        e.hom.app (L.obj (q.obj A)) ≫
        RF.map ((DerivedCategory.quotientCompQhIso C).hom.app A) = β.app A := by
      erw [e.hom.naturality_assoc]
      simp only [Category.assoc, ← RF.map_comp, Iso.inv_hom_id_app,
        Functor.map_id, Category.comp_id]
      erw [RF.map_id, Category.comp_id]
      exact NatTrans.congr_app hβ A
    simp only [γ, γ₀, γh, βh, αh, q, L, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Iso.refl_hom, NatTrans.id_app,
      Category.comp_id, Category.id_comp, Functor.comp_map,
      KInjectiveModel.Homotopy.unit_app_quotient,
      KInjectiveModel.Homotopy.unitOnCochains,
      isoWhiskerRight_inv, isoWhiskerRight_hom,
      i, Iso.trans_hom, Iso.symm_hom, Category.assoc, Functor.map_comp]
    erw [Category.comp_id]
    simpa only [q, L, α, T, Functor.comp_obj, Functor.comp_map,
      Functor.map_comp, Category.assoc, Category.comp_id] using
      congrArg (fun t ↦ G.map ((Functor.Homotopy.cochainIso F).hom.app A ≫ t)) h
  exact ⟨(isLeftKanExtension_iff_of_iso₂ γ
    (whiskerRight β G ≫ (Functor.associator _ _ _).hom) i
    (Iso.refl (RF ⋙ G)) hγ).mp
      (IsRightDerivedFunctor.isLeftKanExtension (RF ⋙ G) γ U)⟩

end Postcomposition

section OrdinaryBaseChange

variable {X Y X' Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (h_cart : IsPullback g' f' f g)
variable (Λ : Type v) [Ring Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasWeakSheafify X'.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasWeakSheafify Y'.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasSheafify X'.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [HasSheafify Y'.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback f).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback g).op.HasLeftKanExtension P]
variable [∀ P : Y'.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback f').op.HasLeftKanExtension P]
variable [∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback g').op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback (f' ≫ g)).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
  (smallEtalePullback (g' ≫ f)).op.HasLeftKanExtension P]

/-- The underived Sites pullback mate `g⁻¹ f_* ⟶ f'_* (g')⁻¹` of a cartesian
square, obtained as the right mate of the inverse-image square. -/
def etaleModulePushforwardBaseChange :
    etaleModulePushforward.{u, v, w} f Λ ⋙ Sheaf.smallEtaleInverseImage g (ModuleCat.{w} Λ) ⟶
      Sheaf.smallEtaleInverseImage g' (ModuleCat.{w} Λ) ⋙ etaleModulePushforward.{u, v, w} f' Λ :=
  DerivedBaseChange.map
    ((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{w} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback f').sheafAdjunctionContinuous (ModuleCat.{w} Λ)
      Y'.smallEtaleTopology X'.smallEtaleTopology)
    (etaleModuleSheafPullback_square f g f' g' h_cart Λ)

/-- The underived mate is the right mate of the inverse-image square. -/
theorem etaleModulePushforwardBaseChange_eq :
    etaleModulePushforwardBaseChange f g f' g' h_cart Λ =
      DerivedBaseChange.map
        ((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{w} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology)
        ((smallEtalePullback f').sheafAdjunctionContinuous (ModuleCat.{w} Λ)
          Y'.smallEtaleTopology X'.smallEtaleTopology)
        (etaleModuleSheafPullback_square f g f' g' h_cart Λ) :=
  rfl

variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [∀ U : Y.Etale,
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [∀ U : X'.Etale,
  HasWeakSheafify (X'.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [∀ U : Y'.Etale,
  HasWeakSheafify (Y'.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ))]
variable [HasDerivedCategory (Sheaf X'.smallEtaleTopology (ModuleCat.{w} Λ))]
variable [HasDerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ))]


/-- The iterated cochain unit for `Rf_* ⋙ g⁻¹`, using exactness of inverse
image. -/
def etaleDerivedPushforwardBaseChange_srcUnit
    [(etaleModulePushforward.{u, v, w} f Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))] :
    RightDerived.Cochain.toDerived
        (etaleModulePushforward.{u, v, w} f Λ ⋙ Sheaf.smallEtaleInverseImage g (ModuleCat.{w} Λ)) ⟶
      DerivedCategory.Q ⋙
        (etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ) :=
  (Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (etaleModulePushforward.{u, v, w} f Λ ⋙ Sheaf.smallEtaleInverseImage g (ModuleCat.{w} Λ)))
        (ComplexShape.up ℤ)).symm
      (DerivedCategory.Q :
        CochainComplex (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ)) ℤ ⥤
          DerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ)))).hom ≫
    (Functor.associator ((etaleModulePushforward.{u, v, w} f Λ).mapHomologicalComplex (ComplexShape.up ℤ)) ((Sheaf.smallEtaleInverseImage g (ModuleCat.{w} Λ)).mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.Q :
        CochainComplex (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ)) ℤ ⥤
          DerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ)))).hom ≫
    whiskerLeft
      ((etaleModulePushforward.{u, v, w} f Λ).mapHomologicalComplex (ComplexShape.up ℤ))
      (Sheaf.smallEtaleInverseImage g (ModuleCat.{w} Λ)).mapDerivedCategoryFactors.inv ≫
    (Functor.associator
      ((etaleModulePushforward.{u, v, w} f Λ).mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.Q :
        CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ)) ℤ ⥤
          DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ)))
      (etaleModuleDerivedInverseImage g Λ)).inv ≫
    whiskerRight (RightDerived.Cochain.unit (etaleModulePushforward.{u, v, w} f Λ))
      (etaleModuleDerivedInverseImage g Λ) ≫
    (Functor.associator
      (DerivedCategory.Q :
        CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) ℤ ⥤
          DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)))
      (etaleDerivedPushforward f)
      (etaleModuleDerivedInverseImage g Λ)).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Exactness of inverse image makes `Rf_* ⋙ g⁻¹` a right-derived functor of
`f_* ⋙ g⁻¹`. -/
instance etaleDerivedPushforwardBaseChange_src_isRightDerived
    [IsGrothendieckAbelian.{z} (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
    [(etaleModulePushforward.{u, v, w} f Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))] :
    (etaleDerivedPushforward f ⋙
        etaleModuleDerivedInverseImage g Λ).IsRightDerivedFunctor
      (etaleDerivedPushforwardBaseChange_srcUnit f g Λ)
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ)) := by
  let F := etaleModulePushforward f Λ
  let H := Sheaf.smallEtaleInverseImage g (ModuleCat.{w} Λ)
  let RF := etaleDerivedPushforward f (Λ := Λ)
  let G := etaleModuleDerivedInverseImage g Λ
  let β := RightDerived.Cochain.unit F
  let i : RightDerived.Cochain.toDerived (F ⋙ H) ≅
      RightDerived.Cochain.toDerived F ⋙ G :=
    isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H))
          (ComplexShape.up ℤ)).symm DerivedCategory.Q ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        H.mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm
  let α := whiskerRight β G ≫ (Functor.associator _ _ _).hom
  letI : RF.IsRightDerivedFunctor β
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ)) := by
    change (RightDerived.Cochain.functor F).IsRightDerivedFunctor
      (RightDerived.Cochain.unit F) _
    exact RightDerived.Cochain.isRightDerived F
  letI : (RF ⋙ G).IsRightDerivedFunctor α
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ)) :=
    Universe.cochainRightDerived_postcompose F RF β G
  have hi : etaleDerivedPushforwardBaseChange_srcUnit f g Λ ≫
      whiskerLeft DerivedCategory.Q (Iso.refl (RF ⋙ G)).hom = i.hom ≫ α := by
    ext K
    simp only [etaleDerivedPushforwardBaseChange_srcUnit, i, α, F, H, RF, G, β,
      Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom,
      Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id, Category.assoc]
    all_goals erw [Category.id_comp, Category.comp_id, Category.comp_id]
  exact ⟨(isLeftKanExtension_iff_of_iso₂
    (etaleDerivedPushforwardBaseChange_srcUnit f g Λ) α i
    (Iso.refl (RF ⋙ G)) hi).mpr
      (IsRightDerivedFunctor.isLeftKanExtension (RF ⋙ G) α
        (HomologicalComplex.quasiIso
          (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ)))⟩



/-- The iterated cochain unit for `(g')⁻¹ ⋙ Rf'_*`. -/
def etaleDerivedPushforwardBaseChange_tgtUnit
    [(etaleModulePushforward.{u, v, w} f' Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f' Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X'.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))] :
    RightDerived.Cochain.toDerived
        (Sheaf.smallEtaleInverseImage g' (ModuleCat.{w} Λ) ⋙ etaleModulePushforward.{u, v, w} f' Λ) ⟶
      DerivedCategory.Q ⋙
        (etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f') :=
  RightDerived.Cochain.ExactFirst.unit
    (ExactFunctor.of (Sheaf.smallEtaleInverseImage g' (ModuleCat.{w} Λ)))
    (etaleModulePushforward.{u, v, w} f' Λ)

/-- Derived base-change mate `g⁻¹ Rf_* ⟶ Rf'_* (g')⁻¹` of a cartesian square,
on unbounded derived categories of étale module sheaves. -/
@[irreducible]
def etaleDerivedPushforwardBaseChange
    [IsGrothendieckAbelian.{z} (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
    [(etaleModulePushforward.{u, v, w} f Λ).Additive]
    [(etaleModulePushforward.{u, v, w} f' Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f' Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X'.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))] :
    etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ ⟶
      etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f' :=
  rightDerivedNatTrans
    (etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ)
    (etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f')
    (etaleDerivedPushforwardBaseChange_srcUnit f g Λ)
    (etaleDerivedPushforwardBaseChange_tgtUnit f' g' Λ)
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))
    (whiskerRight
      (NatTrans.mapHomologicalComplex
        (etaleModulePushforwardBaseChange f g f' g' h_cart Λ)
        (ComplexShape.up ℤ))
      (DerivedCategory.Q :
        CochainComplex (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ)) ℤ ⥤
          DerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ))))

/-- The derived `Rf_*` base-change comparison at an object of `D(X_étale, Λ)`. -/
@[irreducible]
def etaleDerivedPushforwardBaseChange_app
    [IsGrothendieckAbelian.{z} (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
    [(etaleModulePushforward.{u, v, w} f Λ).Additive]
    [(etaleModulePushforward.{u, v, w} f' Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f' Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X'.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))) :
    (etaleModuleDerivedInverseImage g Λ).obj
      ((etaleDerivedPushforward f).obj K) ⟶
      (etaleDerivedPushforward f').obj
        ((etaleModuleDerivedInverseImage g' Λ).obj K) :=
  (etaleDerivedPushforwardBaseChange f g f' g' h_cart Λ).app K

/-- The derived pushforward base-change component is evaluation of the canonical mate. -/
theorem etaleDerivedPushforwardBaseChange_app_eq
    [IsGrothendieckAbelian.{z} (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
    [(etaleModulePushforward.{u, v, w} f Λ).Additive]
    [(etaleModulePushforward.{u, v, w} f' Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f' Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X'.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))) :
    etaleDerivedPushforwardBaseChange_app f g f' g' h_cart Λ K =
      (etaleDerivedPushforwardBaseChange f g f' g' h_cart Λ).app K := by
  unfold etaleDerivedPushforwardBaseChange_app
  rfl

/-- The derived `Rf_*` mate is the right-derived natural transformation of the
underived Sites mate. -/
theorem etaleDerivedPushforwardBaseChange_eq
    [IsGrothendieckAbelian.{z} (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
    [(etaleModulePushforward.{u, v, w} f Λ).Additive]
    [(etaleModulePushforward.{u, v, w} f' Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f' Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X'.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))] :
    etaleDerivedPushforwardBaseChange f g f' g' h_cart Λ =
      rightDerivedNatTrans
        (etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ)
        (etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f')
        (etaleDerivedPushforwardBaseChange_srcUnit f g Λ)
        (etaleDerivedPushforwardBaseChange_tgtUnit f' g' Λ)
        (HomologicalComplex.quasiIso
          (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))
        (whiskerRight
          (NatTrans.mapHomologicalComplex
            (etaleModulePushforwardBaseChange f g f' g' h_cart Λ)
            (ComplexShape.up ℤ))
          (DerivedCategory.Q :
            CochainComplex (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ)) ℤ ⥤
              DerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ)))) :=
  by
    unfold etaleDerivedPushforwardBaseChange
    rfl

/-- The derived comparison factors the specified source unit through the
termwise underived mate and the specified target unit. -/
theorem etaleDerivedPushforwardBaseChange_unit
    [IsGrothendieckAbelian.{z} (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
    [(etaleModulePushforward.{u, v, w} f Λ).Additive]
    [(etaleModulePushforward.{u, v, w} f' Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f' Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X'.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))] :
    etaleDerivedPushforwardBaseChange_srcUnit f g Λ ≫
        whiskerLeft DerivedCategory.Q
          (etaleDerivedPushforwardBaseChange f g f' g' h_cart Λ) =
      whiskerRight
          (NatTrans.mapHomologicalComplex
            (etaleModulePushforwardBaseChange f g f' g' h_cart Λ)
            (ComplexShape.up ℤ)) DerivedCategory.Q ≫
        etaleDerivedPushforwardBaseChange_tgtUnit f' g' Λ := by
  unfold etaleDerivedPushforwardBaseChange
  exact rightDerivedNatTrans_fac _ _ _ _ _ _

end OrdinaryBaseChange

end AlgebraicGeometry.Scheme.Etale.Universe

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y X' Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (h_cart : IsPullback g' f' f g)
variable (Λ : Type u) [Ring Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasWeakSheafify X'.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasWeakSheafify Y'.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify X'.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y'.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify X'.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y'.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback f).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback g).op.HasLeftKanExtension P]
variable [∀ P : Y'.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback f').op.HasLeftKanExtension P]
variable [∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback g').op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback (f' ≫ g)).op.HasLeftKanExtension P]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback (g' ≫ f)).op.HasLeftKanExtension P]

/-- The underived Sites pullback mate `g⁻¹ f_* ⟶ f'_* (g')⁻¹` of a cartesian
square, obtained as the right mate of the inverse-image square. -/
def etaleModulePushforwardBaseChange :
    etaleModulePushforward f Λ ⋙ Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ) ⟶
      Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ) ⋙ etaleModulePushforward f' Λ :=
  DerivedBaseChange.map
    ((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology)
    ((smallEtalePullback f').sheafAdjunctionContinuous (ModuleCat.{u} Λ)
      Y'.smallEtaleTopology X'.smallEtaleTopology)
    (etaleModuleSheafPullback_square f g f' g' h_cart Λ)

/-- The underived mate is the right mate of the inverse-image square. -/
theorem etaleModulePushforwardBaseChange_eq :
    etaleModulePushforwardBaseChange f g f' g' h_cart Λ =
      DerivedBaseChange.map
        ((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
          Y.smallEtaleTopology X.smallEtaleTopology)
        ((smallEtalePullback f').sheafAdjunctionContinuous (ModuleCat.{u} Λ)
          Y'.smallEtaleTopology X'.smallEtaleTopology)
        (etaleModuleSheafPullback_square f g f' g' h_cart Λ) :=
  rfl

variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [X'.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y'.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [X.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [X'.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y'.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ U : Y.Etale,
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ U : X'.Etale,
  HasWeakSheafify (X'.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ U : Y'.Etale,
  HasWeakSheafify (Y'.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf X'.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{u} Λ))]

section CompactSupportBaseChange

variable [IsSeparated f] [LocallyOfFiniteType f] [LocallyQuasiFinite f]
variable [IsSeparated f'] [LocallyOfFiniteType f'] [LocallyQuasiFinite f']
variable [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (smallEtalePullback g).op.HasLeftKanExtension P]
variable [∀ P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (smallEtalePullback g').op.HasLeftKanExtension P]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (smallEtalePullback g).op]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (smallEtalePullback g').op]

/-- Forgetting coefficients identifies `g⁻¹ (f_! F)` with
`g⁻¹ ((etaleLowerShriek f) (forget F))` along `lowerShriekModule_forget`
and `lowerShriekIso_separated`. -/
def lowerShriekModuleBaseChange_forgetLeft
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (sheafCompose Y'.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj
        ((Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)).obj ((lowerShriekModule f Λ).obj F)) ≅
      (etaleAbelianSheafPullback g).obj
        ((etaleLowerShriek f).obj (etaleModuleForget Λ F)) := by
  letI : (sheafToPresheaf Y'.smallEtaleTopology AddCommGrpCat).IsRightAdjoint :=
    HasSheafify.isRightAdjoint
  exact (etaleModuleSheafPullback_compSheafComposeIso g Λ).app
      ((lowerShriekModule f Λ).obj F) ≪≫
    (etaleAbelianSheafPullback g).mapIso
      ((lowerShriekModule_forgetFunctorIso f Λ).app F ≪≫
        (lowerShriekIso_separated f).app (etaleModuleForget Λ F))

/-- Forgetting coefficients identifies `f'_! ((g')⁻¹ F)` with
`(etaleLowerShriek f') ((g')⁻¹ (forget F))`. -/
def lowerShriekModuleBaseChange_forgetRight
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (sheafCompose Y'.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).obj
        ((lowerShriekModule f' Λ).obj ((Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ)).obj F)) ≅
      (etaleLowerShriek f').obj
        ((etaleAbelianSheafPullback g').obj (etaleModuleForget Λ F)) := by
  letI : (sheafToPresheaf X'.smallEtaleTopology AddCommGrpCat).IsRightAdjoint :=
    HasSheafify.isRightAdjoint
  exact (lowerShriekModule_forgetFunctorIso f' Λ).app
      ((Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ)).obj F) ≪≫
    (lowerShriekIso_separated f').app
      (etaleModuleForget Λ ((Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ)).obj F)) ≪≫
    (etaleLowerShriek f').mapIso
      ((etaleModuleSheafPullback_compSheafComposeIso g' Λ).app F)

/-- The compact-support base-change map on underlying abelian sheaves respects scalar multiplication. -/
theorem lowerShriekModuleBaseChange_smul
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (U : Y'.Etaleᵒᵖ) (r : Λ)
    (x : ((Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)).obj ((lowerShriekModule f Λ).obj F)).obj.obj U) :
    (((lowerShriekModuleBaseChange_forgetLeft f g Λ F).hom ≫
          etaleLowerShriekBaseChange_app f g f' g' h_cart (etaleModuleForget Λ F) ≫
          (lowerShriekModuleBaseChange_forgetRight f' g' Λ F).inv).hom.app U).hom (r • x) =
      HSMul.hSMul (α := Λ)
        (β := ((lowerShriekModule f' Λ).obj ((Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ)).obj F)).obj.obj U)
        (γ := ((lowerShriekModule f' Λ).obj ((Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ)).obj F)).obj.obj U)
        r ((((lowerShriekModuleBaseChange_forgetLeft f g Λ F).hom ≫
          etaleLowerShriekBaseChange_app f g f' g' h_cart (etaleModuleForget Λ F) ≫
          (lowerShriekModuleBaseChange_forgetRight f' g' Λ F).inv).hom.app U).hom x) := sorry

/-- The compact-support base-change morphism of module sheaves is the scalar-compatible lift of the abelian comparison. -/
def lowerShriekModuleBaseChange_app
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)).obj ((lowerShriekModule f Λ).obj F) ⟶
      (lowerShriekModule f' Λ).obj ((Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ)).obj F) :=
  liftModuleSheafHom
    ((lowerShriekModuleBaseChange_forgetLeft f g Λ F).hom ≫
          etaleLowerShriekBaseChange_app f g f' g' h_cart (etaleModuleForget Λ F) ≫
          (lowerShriekModuleBaseChange_forgetRight f' g' Λ F).inv)
    (lowerShriekModuleBaseChange_smul f g f' g' h_cart Λ F)

/-- Compact-support base change is natural in the module sheaf. -/
theorem lowerShriekModuleBaseChange_naturality
    {F G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)} (α : F ⟶ G) :
    (lowerShriekModule f Λ ⋙ Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)).map α ≫
        lowerShriekModuleBaseChange_app f g f' g' h_cart Λ G =
      lowerShriekModuleBaseChange_app f g f' g' h_cart Λ F ≫
        (Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ) ⋙ lowerShriekModule f' Λ).map α := sorry

/-- The canonical compact-support base-change transformation on étale module sheaves. -/
def lowerShriekModuleBaseChange :
    lowerShriekModule f Λ ⋙ Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ) ⟶
      Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ) ⋙ lowerShriekModule f' Λ where
  app := lowerShriekModuleBaseChange_app f g f' g' h_cart Λ
  naturality := fun _ _ α ↦ lowerShriekModuleBaseChange_naturality f g f' g' h_cart Λ α

/-- The objectwise comparison is the component of
`lowerShriekModuleBaseChange`. -/
theorem lowerShriekModuleBaseChange_app_eq
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    lowerShriekModuleBaseChange_app f g f' g' h_cart Λ F =
      (lowerShriekModuleBaseChange f g f' g' h_cart Λ).app F :=
  sorry

/-- After forgetting coefficients and identifying compact support with
`etaleLowerShriek`, the module comparison is the canonical abelian compact-support comparison. -/
theorem lowerShriekModuleBaseChange_eq_etaleLowerShriekBaseChange
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (sheafCompose Y'.smallEtaleTopology
          (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})).map
        (lowerShriekModuleBaseChange_app f g f' g' h_cart Λ F) =
      (lowerShriekModuleBaseChange_forgetLeft f g Λ F).hom ≫
        etaleLowerShriekBaseChange_app f g f' g' h_cart
          (etaleModuleForget Λ F) ≫
        (lowerShriekModuleBaseChange_forgetRight f' g' Λ F).inv :=
  sorry

/-- Derived compact-support base change `g⁻¹ f_! ⟶ f'_! (g')⁻¹` on
`D(X_étale, Λ)`, obtained by applying `mapDerivedCategory` to the underived
comparison. -/
@[irreducible]
def lowerShriekModuleDerivedBaseChange :
    lowerShriekModuleDerived f Λ ⋙ etaleModuleDerivedInverseImage g Λ ⟶
      etaleModuleDerivedInverseImage g' Λ ⋙ lowerShriekModuleDerived f' Λ :=
  (ExactFunctor.MapDerivedCategory.compFunctorIso
      (ExactFunctor.of (lowerShriekModule f Λ)) (ExactFunctor.of (Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)))).inv ≫
    ExactFunctor.MapDerivedCategory.map
      (ObjectProperty.homMk
        (lowerShriekModuleBaseChange f g f' g' h_cart Λ) :
        ExactFunctor.of
            (lowerShriekModule f Λ ⋙ Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)) ⟶
          ExactFunctor.of
            (Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ) ⋙ lowerShriekModule f' Λ)) ≫
    (ExactFunctor.MapDerivedCategory.compFunctorIso
      (ExactFunctor.of (Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ))) (ExactFunctor.of (lowerShriekModule f' Λ))).hom

/-- The derived compact-support comparison at an object of `D(X_étale, Λ)`. -/
@[irreducible]
def lowerShriekModuleDerivedBaseChange_app (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :
    (etaleModuleDerivedInverseImage g Λ).obj
      ((lowerShriekModuleDerived f Λ).obj K) ⟶
      (lowerShriekModuleDerived f' Λ).obj
        ((etaleModuleDerivedInverseImage g' Λ).obj K) :=
  (lowerShriekModuleDerivedBaseChange f g f' g' h_cart Λ).app K

/-- The derived lower-shriek base-change component is evaluation of the canonical transformation. -/
theorem lowerShriekModuleDerivedBaseChange_app_eq
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :
    lowerShriekModuleDerivedBaseChange_app f g f' g' h_cart Λ K =
      (lowerShriekModuleDerivedBaseChange f g f' g' h_cart Λ).app K := by
  unfold lowerShriekModuleDerivedBaseChange_app
  rfl

end CompactSupportBaseChange

/-- The iterated cochain unit for `Rf_* ⋙ g⁻¹`, using exactness of inverse
image. -/
def etaleDerivedPushforwardBaseChange_srcUnit
    [(etaleModulePushforward f Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))] :
    RightDerived.Cochain.toDerived
        (etaleModulePushforward f Λ ⋙ Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)) ⟶
      DerivedCategory.Q ⋙
        (etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ) :=
  (Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (etaleModulePushforward f Λ ⋙ Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)))
        (ComplexShape.up ℤ)).symm
      (DerivedCategory.Q :
        CochainComplex (Sheaf Y'.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ ⥤
          DerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{u} Λ)))).hom ≫
    (Functor.associator ((etaleModulePushforward f Λ).mapHomologicalComplex (ComplexShape.up ℤ)) ((Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)).mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.Q :
        CochainComplex (Sheaf Y'.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ ⥤
          DerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{u} Λ)))).hom ≫
    whiskerLeft
      ((etaleModulePushforward f Λ).mapHomologicalComplex (ComplexShape.up ℤ))
      (Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)).mapDerivedCategoryFactors.inv ≫
    (Functor.associator
      ((etaleModulePushforward f Λ).mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.Q :
        CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ ⥤
          DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))
      (etaleModuleDerivedInverseImage g Λ)).inv ≫
    whiskerRight (RightDerived.Cochain.unit (etaleModulePushforward f Λ))
      (etaleModuleDerivedInverseImage g Λ) ≫
    (Functor.associator
      (DerivedCategory.Q :
        CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ ⥤
          DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))
      (etaleDerivedPushforward f)
      (etaleModuleDerivedInverseImage g Λ)).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Exactness of inverse image makes `Rf_* ⋙ g⁻¹` a right-derived functor of
`f_* ⋙ g⁻¹`. -/
instance etaleDerivedPushforwardBaseChange_src_isRightDerived
    [(etaleModulePushforward f Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))] :
    (etaleDerivedPushforward f ⋙
        etaleModuleDerivedInverseImage g Λ).IsRightDerivedFunctor
      (etaleDerivedPushforwardBaseChange_srcUnit f g Λ)
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ)) := by
  let F := etaleModulePushforward f Λ
  let H := Sheaf.smallEtaleInverseImage g (ModuleCat.{u} Λ)
  let RF := etaleDerivedPushforward f (Λ := Λ)
  let G := etaleModuleDerivedInverseImage g Λ
  let β := RightDerived.Cochain.unit F
  let i : RightDerived.Cochain.toDerived (F ⋙ H) ≅
      RightDerived.Cochain.toDerived F ⋙ G :=
    isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ H))
          (ComplexShape.up ℤ)).symm DerivedCategory.Q ≪≫
      Functor.associator _ _ _ ≪≫
      isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        H.mapDerivedCategoryFactors.symm ≪≫
      (Functor.associator _ _ _).symm
  let α := whiskerRight β G ≫ (Functor.associator _ _ _).hom
  letI := Hom.instIsGrothendieckAbelian_etaleModuleSheaf Λ X
  letI : RF.IsRightDerivedFunctor β
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ)) := by
    change (RightDerived.Cochain.functor F).IsRightDerivedFunctor
      (RightDerived.Cochain.unit F) _
    exact RightDerived.Cochain.isRightDerived F
  letI : (RF ⋙ G).IsRightDerivedFunctor α
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ)) :=
    Universe.cochainRightDerived_postcompose F RF β G
  have hi : etaleDerivedPushforwardBaseChange_srcUnit f g Λ ≫
      whiskerLeft DerivedCategory.Q (Iso.refl (RF ⋙ G)).hom = i.hom ≫ α := by
    ext K
    simp only [etaleDerivedPushforwardBaseChange_srcUnit, i, α, F, H, RF, G, β,
      Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom,
      Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id, Category.assoc]
    all_goals erw [Category.id_comp, Category.comp_id, Category.comp_id]
  exact ⟨(isLeftKanExtension_iff_of_iso₂
    (etaleDerivedPushforwardBaseChange_srcUnit f g Λ) α i
    (Iso.refl (RF ⋙ G)) hi).mpr
      (IsRightDerivedFunctor.isLeftKanExtension (RF ⋙ G) α
        (HomologicalComplex.quasiIso
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ)))⟩



/-- The iterated cochain unit for `(g')⁻¹ ⋙ Rf'_*`. -/
def etaleDerivedPushforwardBaseChange_tgtUnit
    [(etaleModulePushforward f' Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward f' Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X'.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))] :
    RightDerived.Cochain.toDerived
        (Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ) ⋙ etaleModulePushforward f' Λ) ⟶
      DerivedCategory.Q ⋙
        (etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f') :=
  RightDerived.Cochain.ExactFirst.unit
    (ExactFunctor.of (Sheaf.smallEtaleInverseImage g' (ModuleCat.{u} Λ)))
    (etaleModulePushforward f' Λ)

/-- Derived base-change mate `g⁻¹ Rf_* ⟶ Rf'_* (g')⁻¹` of a cartesian square,
on unbounded derived categories of étale module sheaves. -/
@[irreducible]
def etaleDerivedPushforwardBaseChange
    [(etaleModulePushforward f Λ).Additive]
    [(etaleModulePushforward f' Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward f' Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X'.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))] :
    etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ ⟶
      etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f' :=
  rightDerivedNatTrans
    (etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ)
    (etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f')
    (etaleDerivedPushforwardBaseChange_srcUnit f g Λ)
    (etaleDerivedPushforwardBaseChange_tgtUnit f' g' Λ)
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))
    (whiskerRight
      (NatTrans.mapHomologicalComplex
        (etaleModulePushforwardBaseChange f g f' g' h_cart Λ)
        (ComplexShape.up ℤ))
      (DerivedCategory.Q :
        CochainComplex (Sheaf Y'.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ ⥤
          DerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{u} Λ))))

/-- The derived `Rf_*` base-change comparison at an object of `D(X_étale, Λ)`. -/
@[irreducible]
def etaleDerivedPushforwardBaseChange_app
    [(etaleModulePushforward f Λ).Additive]
    [(etaleModulePushforward f' Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward f' Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X'.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :
    (etaleModuleDerivedInverseImage g Λ).obj
      ((etaleDerivedPushforward f).obj K) ⟶
      (etaleDerivedPushforward f').obj
        ((etaleModuleDerivedInverseImage g' Λ).obj K) :=
  (etaleDerivedPushforwardBaseChange f g f' g' h_cart Λ).app K

/-- The derived pushforward base-change component is evaluation of the canonical mate. -/
theorem etaleDerivedPushforwardBaseChange_app_eq
    [(etaleModulePushforward f Λ).Additive]
    [(etaleModulePushforward f' Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward f' Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X'.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :
    etaleDerivedPushforwardBaseChange_app f g f' g' h_cart Λ K =
      (etaleDerivedPushforwardBaseChange f g f' g' h_cart Λ).app K := by
  unfold etaleDerivedPushforwardBaseChange_app
  rfl

/-- The derived `Rf_*` mate is the right-derived natural transformation of the
underived Sites mate. -/
theorem etaleDerivedPushforwardBaseChange_eq
    [(etaleModulePushforward f Λ).Additive]
    [(etaleModulePushforward f' Λ).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward f Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward f' Λ))
      (HomologicalComplex.quasiIso
        (Sheaf X'.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))] :
    etaleDerivedPushforwardBaseChange f g f' g' h_cart Λ =
      rightDerivedNatTrans
        (etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ)
        (etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f')
        (etaleDerivedPushforwardBaseChange_srcUnit f g Λ)
        (etaleDerivedPushforwardBaseChange_tgtUnit f' g' Λ)
        (HomologicalComplex.quasiIso
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ComplexShape.up ℤ))
        (whiskerRight
          (NatTrans.mapHomologicalComplex
            (etaleModulePushforwardBaseChange f g f' g' h_cart Λ)
            (ComplexShape.up ℤ))
          (DerivedCategory.Q :
            CochainComplex (Sheaf Y'.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ ⥤
              DerivedCategory (Sheaf Y'.smallEtaleTopology (ModuleCat.{u} Λ)))) :=
  by
    unfold etaleDerivedPushforwardBaseChange
    rfl


end AlgebraicGeometry.Scheme.Etale

end
