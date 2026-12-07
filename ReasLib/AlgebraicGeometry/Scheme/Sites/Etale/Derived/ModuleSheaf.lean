module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Pushforward.Additive
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Pullback
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.InverseImage.Adjunction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Square
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Square
public import ReasLib.CategoryTheory.Sites.MorphismOfSites.Exactness

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open CategoryTheory.Functor.RightDerived
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.Etale

/-- Small-étale module sheaves admit K-injective resolutions, giving total
right derivation of étale module pushforward. -/
instance instHasRightDerived_etaleModulePushforward
    {S T : Scheme.{u}} (f : S ⟶ T) (Λ : Type u) [Ring Λ]
    [HasSheafify S.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify T.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ V : S.Etale, HasWeakSheafify (S.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [∀ V : T.Etale, HasWeakSheafify (T.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [HasDerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))] :
    HasRightDerivedFunctor (RightDerived.Cochain.toDerived (etaleModulePushforward f Λ))
      (HomologicalComplex.quasiIso (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
        (ComplexShape.up ℤ)) :=
  by
    letI : IsGrothendieckAbelian.{u}
        (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :=
      Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology S (ModuleCat.{u} Λ)
    exact Functor.KInjectiveModel.hasRightDerived (etaleModulePushforward f Λ)

/-- Unfolding `etaleModulePushforward` recovers right-derivability of continuous
small-étale module pushforward. -/
instance instHasRightDerived_sheafPushforwardContinuous
    {S T : Scheme.{u}} (f : S ⟶ T) (Λ : Type u) [Ring Λ]
    [HasSheafify S.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify T.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ V : S.Etale, HasWeakSheafify (S.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [∀ V : T.Etale, HasWeakSheafify (T.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [HasDerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))] :
    HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ) T.smallEtaleTopology S.smallEtaleTopology))
      (HomologicalComplex.quasiIso (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
        (ComplexShape.up ℤ)) :=
  instHasRightDerived_etaleModulePushforward f Λ

/-- The underived composite `f_* ⋙ g_*` admits a total right derived functor. -/
instance instHasRightDerived_etaleModulePushforward_functorComp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (Λ : Type u) [Ring Λ]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify Z.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ V : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [∀ V : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [∀ V : Z.Etale, HasWeakSheafify (Z.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u} Λ))] :
    HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        (etaleModulePushforward f Λ ⋙ etaleModulePushforward g Λ))
      (HomologicalComplex.quasiIso (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
        (ComplexShape.up ℤ)) := by
  letI : IsGrothendieckAbelian.{u}
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X (ModuleCat.{u} Λ)
  exact Functor.KInjectiveModel.hasRightDerived
    (etaleModulePushforward f Λ ⋙ etaleModulePushforward g Λ)

attribute [local instance 2000] instHasRightDerived_sheafPushforwardContinuous in
/-- Derived étale pushforward satisfies the universal property of the right derived functor. -/
instance instIsRightDerived_etaleDerivedPushforward
    {S T : Scheme.{u}} (f : S ⟶ T) (Λ : Type u) [Ring Λ]
    [HasSheafify S.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify T.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ V : S.Etale, HasWeakSheafify (S.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [∀ V : T.Etale, HasWeakSheafify (T.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [HasDerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))] :
    (etaleDerivedPushforward f : DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) ⥤ DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))).IsRightDerivedFunctor
      (RightDerived.Cochain.unit (etaleModulePushforward f Λ))
      (HomologicalComplex.quasiIso (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
        (ComplexShape.up ℤ)) :=
  Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
    (RightDerived.Cochain.toDerived (etaleModulePushforward f Λ))
    DerivedCategory.Q
    (HomologicalComplex.quasiIso (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
      (ComplexShape.up ℤ))


/-- Every additive functor between small-étale module-sheaf categories admits total right
derivation, using K-injective resolutions in its Grothendieck source. -/
instance moduleSheafFunctor_hasRightDerived
    {S T : Scheme.{u}} {Λ : Type u} [Ring Λ]
    [HasSheafify S.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify T.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ V : S.Etale, HasWeakSheafify (S.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [∀ V : T.Etale, HasWeakSheafify (T.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [HasDerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))]
    (F : Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ) ⥤
      Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ)) [F.Additive] :
    HasRightDerivedFunctor (RightDerived.Cochain.toDerived F)
      (HomologicalComplex.quasiIso (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))
        (ComplexShape.up ℤ)) := by
  letI : IsGrothendieckAbelian.{u}
      (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology S (ModuleCat.{u} Λ)
  exact Functor.KInjectiveModel.hasRightDerived F

section NormalizedAdjunction

variable {A B : Scheme.{u}} (p : A ⟶ B) (Λ : Type u) [CommRing Λ]
variable [HasSheafify A.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify B.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : A.Etale, HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ U : B.Etale, HasWeakSheafify (B.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ F : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback p).op.HasLeftKanExtension F]

/-- A derived inverse/direct-image adjunction is geometrically normalized when its unit,
on complexes, is the actual sheaf-adjunction unit followed by the right-derived unit.
The exact inverse-image factor identifies the two presentations of its target. -/
abbrev ModuleDerivedAdjunctionIsNormalized
    (adj : etaleModuleDerivedInverseImage p Λ ⊣ etaleDerivedPushforward p) : Prop :=
  ∀ K : CochainComplex (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ,
    adj.unit.app (DerivedCategory.Q.obj K) ≫
        (etaleDerivedPushforward p).map
          ((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapDerivedCategoryFactors.hom.app K) =
      DerivedCategory.Q.map
          ((Adjunction.mapHomologicalComplexAdjunction
            ((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
              B.smallEtaleTopology A.smallEtaleTopology) (ComplexShape.up ℤ)).unit.app K) ≫
        (RightDerived.Cochain.unit (etaleModulePushforward p Λ)).app
          (((Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)

/-- A supplied derived geometric adjunction, with its normalization separated from the
adjunction data by a subtype.  No adjunction is selected from an existence proposition. -/
abbrev ModuleDerivedAdjunction :=
  {adj : etaleModuleDerivedInverseImage p Λ ⊣ etaleDerivedPushforward p //
    ModuleDerivedAdjunctionIsNormalized p Λ adj}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The existing derived adjunction has the geometric unit normalization.  This is a
law about an already constructed adjunction, not an existence claim used to choose data. -/
theorem etaleModuleDerivedInverseImageAdjunction_isNormalized :
    ModuleDerivedAdjunctionIsNormalized p Λ
      (etaleModuleDerivedInverseImageAdjunction p Λ) := by
  intro K
  let L := ExactFunctor.of (Sheaf.smallEtaleInverseImage p (ModuleCat.{u} Λ))
  let R := etaleModulePushforward p Λ
  let a := (smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
    B.smallEtaleTopology A.smallEtaleTopology
  let e := (Adjunction.Derived.KInjective.right R).rightDerivedUnique
    (RightDerived.Cochain.functor R)
    (Adjunction.Derived.KInjective.rightUnit R) (RightDerived.Cochain.unit R)
    (HomologicalComplex.quasiIso (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))
      (ComplexShape.up ℤ))
  have factor := Adjunction.derivedη_fac_app
    (Adjunction.mapHomologicalComplexAdjunction a (ComplexShape.up ℤ))
    (HomologicalComplex.quasiIso (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))
      (ComplexShape.up ℤ))
    (Adjunction.Derived.KInjective.leftFactor L)
    (Adjunction.Derived.KInjective.rightUnit R) K
  have unit := Functor.rightDerivedNatTrans_app
    (Adjunction.Derived.KInjective.right R) (RightDerived.Cochain.functor R)
    (Adjunction.Derived.KInjective.rightUnit R) (RightDerived.Cochain.unit R)
    (HomologicalComplex.quasiIso (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))
      (ComplexShape.up ℤ)) (𝟙 (RightDerived.Cochain.toDerived R))
    (L.obj.mapHomologicalComplex (ComplexShape.up ℤ) |>.obj K)
  change
    ((Adjunction.Derived.KInjective.adjunction L R a).unit.app
        (DerivedCategory.Q.obj K) ≫ e.hom.app _) ≫
      (RightDerived.Cochain.functor R).map (L.obj.mapDerivedCategoryFactors.hom.app K) = _
  rw [Category.assoc, ← e.hom.naturality, ← Category.assoc]
  change
    ((Adjunction.Derived.KInjective.adjunction L R a).unit.app
        (DerivedCategory.Q.obj K) ≫
      (Adjunction.Derived.KInjective.right R).map
        (L.obj.mapDerivedCategoryFactors.hom.app K)) ≫ e.hom.app _ = _
  change (Adjunction.Derived.KInjective.adjunction L R a).unit.app
      (DerivedCategory.Q.obj K) ≫
      (Adjunction.Derived.KInjective.right R).map
        (L.obj.mapDerivedCategoryFactors.hom.app K) = _ at factor
  rw [factor, Category.assoc]
  simpa only [e, L, R, a, RightDerived.Cochain.toDerived,
    Functor.Derived.Cochain.toDerived, ExactFunctor.of, Sheaf.smallEtaleInverseImage,
    Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
    Iso.refl_hom, NatTrans.id_app, Functor.id_obj, Functor.comp_obj, Category.id_comp] using
    congrArg (fun t => DerivedCategory.Q.map
      ((Adjunction.mapHomologicalComplexAdjunction a (ComplexShape.up ℤ)).unit.app K) ≫ t) unit

/-- The canonical normalized derived adjunction.  Its underlying adjunction is the
existing exact/K-injective construction; only its normalization is a proof field. -/
def moduleDerivedAdjunction : ModuleDerivedAdjunction p Λ :=
  ⟨etaleModuleDerivedInverseImageAdjunction p Λ,
    etaleModuleDerivedInverseImageAdjunction_isNormalized p Λ⟩

/-- Forgetting the normalization recovers the existing geometric adjunction. -/
@[simp]
theorem moduleDerivedAdjunction_val :
    (moduleDerivedAdjunction p Λ).val =
      etaleModuleDerivedInverseImageAdjunction p Λ := rfl

/-- The geometric unit normalization makes the supplied adjunction unique. -/
theorem moduleDerivedAdjunction_unique (a b : ModuleDerivedAdjunction p Λ) : a = b := sorry

end NormalizedAdjunction

section IntegralInverseImage

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]

-- Supply the coefficient-specific adjoints before elaborating the comparisons.
local instance : HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance : HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

variable [X.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u})]
variable [∀ F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} (ULift.{u} ℤ),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [(forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (smallEtalePullback f).op]

/-- Integral coefficient change commutes with the actual inverse image.
This is the existing Kan-extension/sheafification comparison, specialized to
the integer coefficient owner. -/
def etaleIntegralSheafInverseImageIso :
    Sheaf.smallEtaleInverseImage f (ModuleCat.{u} (ULift.{u} ℤ)) ⋙
        (etaleIntegralSheafEquivalence X).functor ≅
      (etaleIntegralSheafEquivalence Y).functor ⋙ Hom.etaleAbelianSheafPullback f :=
  etaleModuleSheafPullback_compSheafComposeIso f (ULift.{u} ℤ)

/-- The inverse-image coefficient comparison preserves the geometric units,
so an arbitrary automorphism of the comparison is excluded. -/
theorem etaleIntegralSheafInverseImageIso_unit
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :
    whiskerRight
        (((smallEtalePullback f).sheafAdjunctionContinuous
          (ModuleCat.{u} (ULift.{u} ℤ)) Y.smallEtaleTopology X.smallEtaleTopology).unit.app F).hom
        (forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u}) ≫
      whiskerLeft (smallEtalePullback f).op
        ((etaleIntegralSheafInverseImageIso f).hom.app F).hom =
      (((smallEtalePullback f).sheafAdjunctionContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology).unit.app
          ((etaleIntegralSheafEquivalence Y).functor.obj F)).hom :=
  Functor.sheafPullback.compSheafComposeIso_unit (smallEtalePullback f)
    (forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u})
    Y.smallEtaleTopology X.smallEtaleTopology F

variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ U : Y.Etale,
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [HasDerivedCategory.{w} (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})]

/-- Use exactness of the actual morphism-of-sites inverse image, with
sheafification assumptions local to the source and target. -/
local instance etaleIntegralAbelianInverseImage_preservesFiniteLimits :
    PreservesFiniteLimits (Hom.etaleAbelianSheafPullback f) :=
  (Functor.IsMorphismOfSites.abelianPullback_exact (smallEtalePullback f)).1

/-- The finite-colimit half of the same geometric exactness statement. -/
local instance etaleIntegralAbelianInverseImage_preservesFiniteColimits :
    PreservesFiniteColimits (Hom.etaleAbelianSheafPullback f) :=
  (Functor.IsMorphismOfSites.abelianPullback_exact (smallEtalePullback f)).2

/-- Use the additive structures belonging to the same abelian categories
as the exact derived functor. -/
local instance etaleIntegralAbelianInverseImage_additive :
    @CategoryTheory.Functor.Additive
      (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ _
      Abelian.toPreadditive Abelian.toPreadditive (Hom.etaleAbelianSheafPullback f) :=
  ExactFunctor.additive (ExactFunctor.of (Hom.etaleAbelianSheafPullback f))

/-- Localizing the specified sheaf comparison gives compatibility with the
actual module derived inverse image and exact abelian inverse image. -/
def etaleIntegralDerivedInverseImageIso :
    etaleModuleDerivedInverseImage f (ULift.{u} ℤ) ⋙
        (etaleIntegralDerivedEquivalence X).functor ≅
      (etaleIntegralDerivedEquivalence Y).functor ⋙
        (Hom.etaleAbelianSheafPullback f).mapDerivedCategory :=
  ExactFunctor.MapDerivedCategory.squareIso
    (ExactFunctor.of (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} (ULift.{u} ℤ))))
    (ExactFunctor.of (etaleIntegralSheafEquivalence X).functor)
    (ExactFunctor.of (etaleIntegralSheafEquivalence Y).functor)
    (ExactFunctor.of (Hom.etaleAbelianSheafPullback f))
    (ObjectProperty.isoMk _ (etaleIntegralSheafInverseImageIso f))

/-- The bounded-below comparison uses the same exact inverse-image owner
as `Hom.etaleDerivedInverseImage`, with assumptions local to the two schemes. -/
def etaleIntegralDerivedPlusInverseImageIso :
    ExactFunctor.Derived.Plus.functor
        (ExactFunctor.of (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} (ULift.{u} ℤ)))) ⋙
        (etaleIntegralDerivedPlusEquivalence X).functor ≅
      (etaleIntegralDerivedPlusEquivalence Y).functor ⋙
        ExactFunctor.Derived.Plus.functor (ExactFunctor.of (Hom.etaleAbelianSheafPullback f)) :=
  ExactFunctor.Derived.Plus.squareIso
    (ExactFunctor.of (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} (ULift.{u} ℤ))))
    (ExactFunctor.of (etaleIntegralSheafEquivalence X).functor)
    (ExactFunctor.of (etaleIntegralSheafEquivalence Y).functor)
    (ExactFunctor.of (Hom.etaleAbelianSheafPullback f))
    (ObjectProperty.isoMk _ (etaleIntegralSheafInverseImageIso f))

end IntegralInverseImage

end AlgebraicGeometry.Scheme.Etale

end
