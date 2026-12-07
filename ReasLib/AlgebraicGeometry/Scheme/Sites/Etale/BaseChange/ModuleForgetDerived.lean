module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.ModuleForget
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology

/-!
# Forgetting coefficients in the canonical derived base-change map

The constructions here postcompose the actual module derived mate with exact
forgetting. They retain its specified cochain units. The homology comparisons
are components of the exact-functor comparison, simultaneously in every degree.
These comparisons do not assert that base change is invertible.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale

noncomputable section
universe u v w z

namespace AlgebraicGeometry.Scheme.Etale.Universe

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

variable [IsGrothendieckAbelian.{z} (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
variable [(etaleModulePushforward.{u, v, w} f Λ).Additive]
variable [(etaleModulePushforward.{u, v, w} f' Λ).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f Λ))
  (HomologicalComplex.quasiIso
    (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived (etaleModulePushforward.{u, v, w} f' Λ))
  (HomologicalComplex.quasiIso
    (Sheaf X'.smallEtaleTopology (ModuleCat.{w} Λ)) (ComplexShape.up ℤ))]
variable [HasSheafify Y'.smallEtaleTopology AddCommGrpCat.{w}]
variable [Y'.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})]
variable [HasDerivedCategory (Sheaf Y'.smallEtaleTopology AddCommGrpCat.{w})]

/-- Exact forgetting on the target site, using the sectionwise coefficient
forgetful functor. -/
abbrev moduleForgetOnTarget :=
  sheafCompose Y'.smallEtaleTopology (forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})

variable [PreservesFiniteLimits (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ)]
variable [PreservesFiniteColimits (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ)]

/-- Sectionwise forgetting preserves sums of sheaf morphisms. -/
theorem moduleForgetOnTarget_additive :
    (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).Additive where
  map_add := by
    intro F G a b
    rfl

local instance : (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).Additive :=
  moduleForgetOnTarget_additive.{u, v, w} (Y' := Y') Λ

/-- The canonical derived module mate followed by exact forgetting. -/
def etaleDerivedPushforwardBaseChange_forget :
    (etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ) ⋙
        (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory ⟶
      (etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f') ⋙
        (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory :=
  whiskerRight (etaleDerivedPushforwardBaseChange f g f' g' h_cart Λ)
    (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory

/-- The forgotten component is obtained by applying the derived coefficient
forgetful functor to the specified module component. -/
theorem etaleDerivedPushforwardBaseChange_forget_app
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))) :
    (etaleDerivedPushforwardBaseChange_forget f g f' g' h_cart Λ).app K =
      (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory.map
        ((etaleDerivedPushforwardBaseChange f g f' g' h_cart Λ).app K) := rfl

/-- Naturality holds on all unbounded derived objects. -/
theorem etaleDerivedPushforwardBaseChange_forget_naturality
    {K L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))}
    (a : K ⟶ L) :
    (((etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ) ⋙
      (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory).map a) ≫
      (etaleDerivedPushforwardBaseChange_forget f g f' g' h_cart Λ).app L =
    (etaleDerivedPushforwardBaseChange_forget f g f' g' h_cart Λ).app K ≫
      (((etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f') ⋙
        (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory).map a) :=
  (etaleDerivedPushforwardBaseChange_forget f g f' g' h_cart Λ).naturality a

set_option backward.isDefEq.respectTransparency false in
/-- Cochain unit factorization after forgetting, evaluated at an arbitrary
complex. Both units are the existing specified module units. -/
theorem etaleDerivedPushforwardBaseChange_forget_unit
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) ℤ) :
    (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory.map
        ((etaleDerivedPushforwardBaseChange_srcUnit f g Λ).app K) ≫
      (etaleDerivedPushforwardBaseChange_forget f g f' g' h_cart Λ).app
        (DerivedCategory.Q.obj K) =
    (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory.map
        (DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex
            (etaleModulePushforwardBaseChange f g f' g' h_cart Λ)
            (ComplexShape.up ℤ)).app K)) ≫
      (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory.map
        ((etaleDerivedPushforwardBaseChange_tgtUnit f' g' Λ).app K) := by
  have h := congrArg (fun t ↦ t.app K)
    (etaleDerivedPushforwardBaseChange_unit f g f' g' h_cart Λ)
  simpa only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    etaleDerivedPushforwardBaseChange_forget_app, Functor.map_comp] using
    congrArg ((moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory.map) h

/-- The source cochain unit starts at the localization of the termwise
forgotten source complex. The localization factor fixes its normalization. -/
def etaleDerivedPushforwardBaseChange_forgetSourceUnit
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) ℤ) :=
  (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategoryFactors.inv.app
      (((etaleModulePushforward f Λ ⋙
        Sheaf.smallEtaleInverseImage g (ModuleCat.{w} Λ)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≫
    (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory.map
      ((etaleDerivedPushforwardBaseChange_srcUnit f g Λ).app K)

/-- The target unit uses the same specified localization factor. -/
def etaleDerivedPushforwardBaseChange_forgetTargetUnit
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) ℤ) :=
  (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategoryFactors.inv.app
      (((Sheaf.smallEtaleInverseImage g' (ModuleCat.{w} Λ) ⋙
        etaleModulePushforward f' Λ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) ≫
    (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory.map
      ((etaleDerivedPushforwardBaseChange_tgtUnit f' g' Λ).app K)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized unit square is an equation in the abelian derived
category, with the actual termwise forgotten module mate on its upper edge. -/
theorem etaleDerivedPushforwardBaseChange_forget_cochain_unit
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) ℤ) :
    etaleDerivedPushforwardBaseChange_forgetSourceUnit f g Λ K ≫
        (etaleDerivedPushforwardBaseChange_forget f g f' g' h_cart Λ).app
          (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map
        (((moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapHomologicalComplex
          (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex
            (etaleModulePushforwardBaseChange f g f' g' h_cart Λ)
            (ComplexShape.up ℤ)).app K)) ≫
        etaleDerivedPushforwardBaseChange_forgetTargetUnit f' g' Λ K := by
  dsimp only [etaleDerivedPushforwardBaseChange_forgetSourceUnit,
    etaleDerivedPushforwardBaseChange_forgetTargetUnit]
  rw [Category.assoc, etaleDerivedPushforwardBaseChange_forget_unit]
  have h := (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategoryFactors.inv.naturality
    ((NatTrans.mapHomologicalComplex
      (etaleModulePushforwardBaseChange f g f' g' h_cart Λ)
      (ComplexShape.up ℤ)).app K)
  simpa only [Functor.comp_map, Category.assoc] using
    congrArg (fun t ↦ t ≫
      (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory.map
        ((etaleDerivedPushforwardBaseChange_tgtUnit f' g' Λ).app K)) h.symm

/-- The source homology comparison is the specified exact-forgetting
comparison at the actual source of the module mate. -/
def etaleDerivedPushforwardBaseChange_forgetSourceHomology
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))) (q : ℤ) :=
  (Functor.MapDerivedCategory.homologyFunctorIso
    (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ) q).app
      ((etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ).obj K)

/-- The target homology comparison uses the same natural comparison. -/
def etaleDerivedPushforwardBaseChange_forgetTargetHomology
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))) (q : ℤ) :=
  (Functor.MapDerivedCategory.homologyFunctorIso
    (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ) q).app
      ((etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f').obj K)

/-- Naturality of the source homology comparison in the input complex. -/
theorem etaleDerivedPushforwardBaseChange_forgetSourceHomology_naturality
    {K L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))}
    (a : K ⟶ L) (q : ℤ) :
    (DerivedCategory.homologyFunctor
        (Sheaf Y'.smallEtaleTopology AddCommGrpCat.{w}) q).map
        ((moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory.map
          ((etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ).map a)) ≫
      (etaleDerivedPushforwardBaseChange_forgetSourceHomology f g Λ L q).hom =
    (etaleDerivedPushforwardBaseChange_forgetSourceHomology f g Λ K q).hom ≫
      (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).map
        ((DerivedCategory.homologyFunctor
          (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ)) q).map
          ((etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ).map a)) :=
  (Functor.MapDerivedCategory.homologyFunctorIso
    (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ) q).hom.naturality
      ((etaleDerivedPushforward f ⋙ etaleModuleDerivedInverseImage g Λ).map a)

/-- Naturality of the target homology comparison in the input complex. -/
theorem etaleDerivedPushforwardBaseChange_forgetTargetHomology_naturality
    {K L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))}
    (a : K ⟶ L) (q : ℤ) :
    (DerivedCategory.homologyFunctor
        (Sheaf Y'.smallEtaleTopology AddCommGrpCat.{w}) q).map
        ((moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).mapDerivedCategory.map
          ((etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f').map a)) ≫
      (etaleDerivedPushforwardBaseChange_forgetTargetHomology f' g' Λ L q).hom =
    (etaleDerivedPushforwardBaseChange_forgetTargetHomology f' g' Λ K q).hom ≫
      (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).map
        ((DerivedCategory.homologyFunctor
          (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ)) q).map
          ((etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f').map a)) :=
  (Functor.MapDerivedCategory.homologyFunctorIso
    (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ) q).hom.naturality
      ((etaleModuleDerivedInverseImage g' Λ ⋙ etaleDerivedPushforward f').map a)

/-- In every integer degree, homology of the forgotten mate is forgetting of
homology of that same mate, under the two specified natural comparisons. -/
theorem etaleDerivedPushforwardBaseChange_forget_homology
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))) (q : ℤ) :
    (DerivedCategory.homologyFunctor
        (Sheaf Y'.smallEtaleTopology AddCommGrpCat.{w}) q).map
        ((etaleDerivedPushforwardBaseChange_forget f g f' g' h_cart Λ).app K) ≫
      (etaleDerivedPushforwardBaseChange_forgetTargetHomology f' g' Λ K q).hom =
    (etaleDerivedPushforwardBaseChange_forgetSourceHomology f g Λ K q).hom ≫
      (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ).map
        ((DerivedCategory.homologyFunctor
          (Sheaf Y'.smallEtaleTopology (ModuleCat.{w} Λ)) q).map
          ((etaleDerivedPushforwardBaseChange f g f' g' h_cart Λ).app K)) :=
  (Functor.MapDerivedCategory.homologyFunctorIso
    (moduleForgetOnTarget.{u, v, w} (Y' := Y') Λ) q).hom.naturality
      ((etaleDerivedPushforwardBaseChange f g f' g' h_cart Λ).app K)

end AlgebraicGeometry.Scheme.Etale.Universe
end
