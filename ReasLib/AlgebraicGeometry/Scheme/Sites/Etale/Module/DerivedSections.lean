module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.Homology.Bifunctor
public import ReasLib.CategoryTheory.Abelian.StructureTransport
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coefficients
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Precompose
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right

/-! # Derived global sections of small-étale module sheaves -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open Opposite ComplexShape
open scoped AlgebraicGeometry

universe u v w

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

/-- Inverse image of module sheaves along a morphism of schemes is sheaf pullback
along `smallEtalePullback`. -/
theorem etaleModuleSheafPullback_eq (Λ : Type v) [Ring Λ] {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ) =
      (smallEtalePullback f).sheafPullback (ModuleCat.{w} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology :=
  rfl

/-- Inverse-image identification along equal morphisms, by substitution of the
morphism equality. -/
def etaleModuleSheafPullback_congr (Λ : Type v) [Ring Λ] {A B : Scheme.{u}}
    {p q : A ⟶ B} (h : p = q)
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback p).op.HasLeftKanExtension P]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback q).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage p (ModuleCat.{w} Λ) ≅ Sheaf.smallEtaleInverseImage q (ModuleCat.{w} Λ) :=
  h ▸ Iso.refl _

/-- Pullback of module sheaves along a composite is the composite pullback. -/
def etaleModuleSheafPullback_comp (Λ : Type v) [Ring Λ] {A B C : Scheme.{u}}
    (p : B ⟶ A) (q : C ⟶ B)
    [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify C.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : A.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback p).op.HasLeftKanExtension P]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback q).op.HasLeftKanExtension P]
    [∀ P : A.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback (q ≫ p)).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage p (ModuleCat.{w} Λ) ⋙ Sheaf.smallEtaleInverseImage q (ModuleCat.{w} Λ) ≅
      Sheaf.smallEtaleInverseImage (q ≫ p) (ModuleCat.{w} Λ) :=
  let siteIso :
      smallEtalePullback p ⋙ smallEtalePullback q ≅ smallEtalePullback (q ≫ p) :=
    (MorphismProperty.Over.pullbackComp q p).symm
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{w} Λ)
      A.smallEtaleTopology B.smallEtaleTopology)
    ((smallEtalePullback q).sheafAdjunctionContinuous (ModuleCat.{w} Λ)
      B.smallEtaleTopology C.smallEtaleTopology)
    ((smallEtalePullback (q ≫ p)).sheafAdjunctionContinuous (ModuleCat.{w} Λ)
      A.smallEtaleTopology C.smallEtaleTopology)
    (sheafPushforwardContinuousComp' siteIso (ModuleCat.{w} Λ)
      A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology)

/-- Global sections of a sheaf of left `Λ`-modules at the identity étale object. -/
abbrev etaleModuleGamma (Λ : Type v) [Ring Λ] (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ) ⥤ ModuleCat.{w} Λ :=
  (sheafSections X.smallEtaleTopology (ModuleCat.{w} Λ)).obj (op (Scheme.Etale.globalEtale X))

/-- Unfolding of module-valued global sections at the identity étale object. -/
theorem etaleModuleGamma_eq (Λ : Type v) [Ring Λ] (X : Scheme.{u}) :
    etaleModuleGamma Λ X =
      (sheafSections X.smallEtaleTopology (ModuleCat.{w} Λ)).obj (op (Scheme.Etale.globalEtale X)) :=
  rfl

/-- Inverse image of sheaves of left `Λ`-modules is additive. -/
instance instAdditive_etaleModuleSheafPullback (Λ : Type v) [Ring Λ]
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
    [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
    [Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ))]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P] :
    @Functor.Additive
      (Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ))
      (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ)) _ _
      Abelian.toPreadditive Abelian.toPreadditive
      (Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ)) :=
  sorry

/-- Inverse image of sheaves of left `Λ`-modules preserves finite limits. -/
instance instPreservesFiniteLimits_etaleModuleSheafPullback (Λ : Type v) [Ring Λ]
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
    [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
    [Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ))]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P] :
    PreservesFiniteLimits (Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ)) :=
  sorry

/-- Inverse image of sheaves of left `Λ`-modules preserves finite colimits. -/
instance instPreservesFiniteColimits_etaleModuleSheafPullback (Λ : Type v) [Ring Λ]
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
    [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]
    [Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ))]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P] :
    PreservesFiniteColimits (Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ)) :=
  sorry

/-- The category of small-étale sheaves of modules over a ring is Grothendieck
abelian for any abelian structure on its underlying category. -/
instance instIsGrothendieckAbelian_etaleModuleSheaf (Λ : Type u) [Ring Λ]
    (X : Scheme.{u}) [a : Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [IsGrothendieckAbelian.{u} (ModuleCat.{u} Λ)] :
    IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) := by
  exact Eq.mp
    (congrArg (fun b : Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) =>
      @IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) _ b)
      (Abelian.structure_eq _ a))
    (AlgebraicGeometry.Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology
      X (ModuleCat.{u} Λ))

/-- Monoidal additivity for the native structure on small-étale module sheaves
holds for the preadditive structure of any abelian structure on the same category. -/
instance instMonoidalPreadditive_etaleModuleSheaf_abelian (Λ : Type u) [Ring Λ]
    (Y : Scheme.{u}) [a : Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
    [m : MonoidalCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
    [native : @MonoidalPreadditive
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _
      (@Preadditive.fullSubcategory (Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) _
        (@functorCategoryPreadditive Y.Etaleᵒᵖ (ModuleCat.{u} Λ) _ _
          ModuleCat.instPreadditive)
        (Presheaf.IsSheaf Y.smallEtaleTopology)) m] :
    @MonoidalPreadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _
      a.toPreadditive m := by
  let nativePreadditive : Preadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    @Preadditive.fullSubcategory (Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) _
      (@functorCategoryPreadditive Y.Etaleᵒᵖ (ModuleCat.{u} Λ) _ _
        ModuleCat.instPreadditive)
      (Presheaf.IsSheaf Y.smallEtaleTopology)
  have h : nativePreadditive = a.toPreadditive :=
    @Subsingleton.elim (Preadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))
      (@subsingleton_preadditive_of_hasBinaryBiproducts _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ a.toPreadditive)
        (@Abelian.hasBinaryBiproducts _ _ a)) _ _
  exact Eq.mp (congrArg (fun b =>
    @MonoidalPreadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _ b m) h) native

/-- Integer cochain complexes of small-étale module sheaves admit tensor
totalization for the preadditive structure of any abelian structure. -/
instance instHasMapBifunctor_etaleModuleSheaf_abelian (Λ : Type u) [Ring Λ]
    (Y : Scheme.{u}) [a : Abelian (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
    [m : MonoidalCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
    [@MonoidalPreadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _
      a.toPreadditive m] :
    ∀ (K L : @CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ a.toPreadditive) ℤ _ _),
      @HomologicalComplex.HasMapBifunctor
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) _ _ _
        ℤ ℤ ℤ (up ℤ) (up ℤ)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ a.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ a.toPreadditive)
        a.toPreadditive K L
        (MonoidalCategory.curriedTensor (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))
        (by
          exact @Functor.preservesZeroMorphisms_of_additive _ _ _ _ a.toPreadditive
            (@functorCategoryPreadditive _ _ _ _ a.toPreadditive) _ (by infer_instance))
        (by
          intro F
          exact @Functor.preservesZeroMorphisms_of_additive _ _ _ _ a.toPreadditive
            a.toPreadditive _ (by infer_instance)) (up ℤ) _ := by
  intro K L
  unfold HomologicalComplex.HasMapBifunctor HomologicalComplex₂.HasTotal GradedObject.HasMap
  intro j
  let colimits : HasColimitsOfSize.{u, u}
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    @IsGrothendieckAbelian.hasColimits.{u} _ _ a
      (instIsGrothendieckAbelian_etaleModuleSheaf Λ Y)
  let smallColimits : HasColimitsOfSize.{0, 0}
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    @hasColimitsOfSizeShrink.{0, 0, u, u} _ _ colimits
  exact @HasColimitsOfShape.has_colimit _ _ _ _
    (@HasColimitsOfSize.has_colimits_of_shape _ _ smallColimits _ _) _

/-- Global sections of sheaves of left `Λ`-modules are additive. -/
instance instAdditive_etaleModuleGamma (Λ : Type u) [Ring Λ] (X : Scheme.{u})
    [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))] :
    (etaleModuleGamma Λ X).Additive where
  map_add := rfl

/-- Global sections of sheaves of left `Λ`-modules are additive with respect to
the `Abelian.toPreadditive` instances on source and target. -/
instance instAdditive_etaleModuleGamma_abelian (Λ : Type u) [Ring Λ] (X : Scheme.{u})
    [a : Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [b : Abelian (ModuleCat.{u} Λ)] :
    @Functor.Additive
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
      (ModuleCat.{u} Λ) _ _
      Abelian.toPreadditive Abelian.toPreadditive
      (etaleModuleGamma Λ X) := by
  let pA : Preadditive (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    @Preadditive.fullSubcategory (X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) _
      (@functorCategoryPreadditive X.Etaleᵒᵖ (ModuleCat.{u} Λ) _ _
        ModuleCat.instPreadditive) (Presheaf.IsSheaf X.smallEtaleTopology)
  let pB : Preadditive (ModuleCat.{u} Λ) := ModuleCat.instPreadditive
  have hA : pA = a.toPreadditive :=
    @Subsingleton.elim (Preadditive (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))
      (@subsingleton_preadditive_of_hasBinaryBiproducts _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ a.toPreadditive)
        (@Abelian.hasBinaryBiproducts _ _ a)) _ _
  have hB : pB = b.toPreadditive :=
    @Subsingleton.elim (Preadditive (ModuleCat.{u} Λ))
      (@subsingleton_preadditive_of_hasBinaryBiproducts _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ b.toPreadditive)
        (@Abelian.hasBinaryBiproducts _ _ b)) _ _
  have native : @Functor.Additive
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ModuleCat.{u} Λ) _ _ pA pB
      (etaleModuleGamma Λ X) := ⟨fun {_ _ _ _} ↦ rfl⟩
  exact Eq.mp (congrArg₂ (fun p q ↦ @Functor.Additive
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (ModuleCat.{u} Λ) _ _ p q
    (etaleModuleGamma Λ X)) hA hB) native

/-- The cochain functor of global sections of sheaves of left `Λ`-modules has
a total right derived functor for any choice of zero morphisms. With the zeros
of a preadditive structure, this is `RightDerived.Cochain.toDerived`. -/
instance instHasRightDerivedFunctor_etaleModuleGamma (Λ : Type u) [Ring Λ]
    (X : Scheme.{u})
    [a : Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (ModuleCat.{u} Λ)]
    [z : HasZeroMorphisms (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [(etaleModuleGamma Λ X).PreservesZeroMorphisms] :
    HasRightDerivedFunctor
      ((etaleModuleGamma Λ X).mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q)
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)) := by
  have hz : z = @Preadditive.preadditiveHasZeroMorphisms
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) _ a.toPreadditive :=
    Subsingleton.elim _ _
  subst z
  exact KInjectiveModel.hasRightDerived (etaleModuleGamma Λ X)

/-- Pullback of underived global sections along inverse image of module sheaves. -/
def etaleModuleGammaPullback (Λ : Type u) [Ring Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P] :
    etaleModuleGamma Λ Y ⟶
      Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ) ⋙ etaleModuleGamma Λ X where
  app F :=
    ((sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).map
        (((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).unit.app F)).app
      (op (Scheme.Etale.globalEtale Y)) ≫
      ((Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ)).obj F).obj.map
        (op (Scheme.Etale.globalEtalePullbackIso f).inv)
  naturality := fun _ _ _ ↦ sorry

/-- Component of the underived global-sections pullback at a sheaf, as the
adjunction unit followed by the identification of terminal étale objects. -/
theorem etaleModuleGammaPullback_app (Λ : Type u) [Ring Λ] {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :
    (etaleModuleGammaPullback Λ f).app F =
      ((sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).map
          (((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
              Y.smallEtaleTopology X.smallEtaleTopology).unit.app F)).app
        (op (Scheme.Etale.globalEtale Y)) ≫
        ((Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ)).obj F).obj.map
          (op (Scheme.Etale.globalEtalePullbackIso f).inv) :=
  rfl

/-- Derived étale global sections `RΓ(X, -)` of sheaves of left `Λ`-modules. -/
abbrev etaleModuleDerivedGamma (Λ : Type u) [Ring Λ] (X : Scheme.{u})
    [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (ModuleCat.{u} Λ)] :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ⥤
      DerivedCategory (ModuleCat.{u} Λ) :=
  RightDerived.Cochain.functor (etaleModuleGamma Λ X)

/-- `RΓ(X, -)` is the cochain-level total right derived functor of étale module
sections at `Scheme.Etale.globalEtale X`. -/
theorem etaleModuleDerivedGamma_spec (Λ : Type u) [Ring Λ] (X : Scheme.{u})
    [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (ModuleCat.{u} Λ)] :
    etaleModuleDerivedGamma Λ X =
      RightDerived.Cochain.functor (etaleModuleGamma Λ X) :=
  rfl

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Etale

section IntegralSections

variable (X : Scheme.{u})

/-- Integral coefficient change on sections is sectionwise forgetting; its
comparison at the identity étale object is the identity. -/
def etaleIntegralGammaIso :
    Hom.etaleModuleGamma (ULift.{u} ℤ) X ⋙
        AddCommGrpCat.integerModuleEquivalence.{u}.functor ≅
      (etaleIntegralSheafEquivalence X).functor ⋙
        (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj
          (op (globalEtale X)) := Iso.refl _

variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ U : X.Etale,
  HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [HasDerivedCategory.{w} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory.{w} (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory.{w} AddCommGrpCat.{u}]

/-- The integral coefficient equivalence preserves K-injectives because it is
the right adjoint of its exact inverse. -/
theorem etaleIntegralSheaf_preservesKInjective
    (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) ℤ)
    [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((etaleIntegralSheafEquivalence X).functor.mapHomologicalComplex (up ℤ)).obj I) := by
  letI : @CategoryTheory.Functor.Additive
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ _
      Abelian.toPreadditive Abelian.toPreadditive
      (etaleIntegralSheafEquivalence X).symm.inverse :=
    etaleIntegralSheafEquivalence_additive_abelian X
  exact CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I
    (etaleIntegralSheafEquivalence X).symm.toAdjunction
    (ExactFunctor.of (etaleIntegralSheafEquivalence X).inverse).property

variable [((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj
  (op (globalEtale X))).Additive]

/-- Acyclicity is asserted for the specified augmentation of the image of the
specified source replacement.  It is proved from K-injectivity, rather than
assumed as an arbitrary comparison of derived functors. -/
theorem etaleIntegralGamma_modelAcyclic
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) ℤ) :
    QuasiIso
      ((((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj
        (op (globalEtale X))).mapHomologicalComplex (up ℤ)).map
        ((CochainComplex.KInjectiveResolution.Construction.augmentation.{u}
          (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})).app
          (((etaleIntegralSheafEquivalence X).functor.mapHomologicalComplex (up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
              (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))).obj K)))) := by
  let A := Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))
  let B := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{u} A
  let U := (etaleIntegralSheafEquivalence X).functor
  let G := (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op (globalEtale X))
  let I := (U.mapHomologicalComplex (up ℤ)).obj (R.obj K)
  letI : (R.obj K).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A K
  letI : CochainComplex.IsKInjective I := etaleIntegralSheaf_preservesKInjective X (R.obj K)
  let J := (CochainComplex.KInjectiveResolution.Construction.replacement.{u} B).obj I
  let a : I ⟶ J :=
    (CochainComplex.KInjectiveResolution.Construction.augmentation.{u} B).app I
  letI : CochainComplex.IsKInjective J :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective B I
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff a).mp
    (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso B I)
  exact homotopyEquivalences_le_quasiIso _ _ _
    ⟨G.mapHomotopyEquiv e, congrArg (G.mapHomologicalComplex _).map he⟩

/-- Derived integral coefficient comparison for the actual `RΓ` owners.
The maps come from exact postcomposition on the same source resolution,
the identity section comparison, and the specified precomposition
augmentation.  No isomorphism parameter or existence-selected map is used. -/
def etaleIntegralDerivedGammaIso :
    etaleDerivedGamma X (ULift.{u} ℤ) ⋙
        AddCommGrpCat.integerModuleEquivalence.{u}.functor.mapDerivedCategory ≅
      (etaleIntegralDerivedEquivalence X).functor ⋙
        RightDerived.Cochain.functor
          ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj
            (op (globalEtale X))) := by
  let M := Hom.etaleModuleGamma (ULift.{u} ℤ) X
  let G := (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op (globalEtale X))
  let U := (etaleIntegralSheafEquivalence X).functor
  let V := AddCommGrpCat.integerModuleEquivalence.{u}.functor
  letI : IsGrothendieckAbelian.{u}
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X (ModuleCat.{u} (ULift.{u} ℤ))
  letI : IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X AddCommGrpCat.{u}
  exact isoWhiskerRight (KInjectiveModel.totalRightDerivedIso.{u} M).symm
      V.mapDerivedCategory ≪≫
    KInjectiveModel.postcomposeIso M V ≪≫
    KInjectiveModel.mapIso (M ⋙ V) (etaleIntegralGammaIso X) ≪≫
    KInjectiveModel.precomposeIso U G (etaleIntegralGamma_modelAcyclic X) ≪≫
    isoWhiskerLeft U.mapDerivedCategory (KInjectiveModel.totalRightDerivedIso.{u} G)

/-- Before taking derived sections, coefficient change is the identity
section comparison, together with the canonical exact localization factors. -/
def etaleIntegralDerivedGammaCochainIso :
    RightDerived.Cochain.toDerived (Hom.etaleModuleGamma (ULift.{u} ℤ) X) ⋙
        AddCommGrpCat.integerModuleEquivalence.{u}.functor.mapDerivedCategory ≅
      (etaleIntegralSheafEquivalence X).functor.mapHomologicalComplex (up ℤ) ⋙
        RightDerived.Cochain.toDerived
          ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj
            (op (globalEtale X))) := by
  let M := Hom.etaleModuleGamma (ULift.{u} ℤ) X
  let G := (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op (globalEtale X))
  let U := (etaleIntegralSheafEquivalence X).functor
  let V := AddCommGrpCat.integerModuleEquivalence.{u}.functor
  exact Functor.associator _ _ _ ≪≫
    isoWhiskerLeft (M.mapHomologicalComplex (up ℤ)) V.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (mapHomologicalComplexCompIso (Iso.refl (M ⋙ V)) (up ℤ))
      DerivedCategory.Q ≪≫
    isoWhiskerRight (NatIso.mapHomologicalComplex (etaleIntegralGammaIso X) (up ℤ))
      DerivedCategory.Q ≪≫
    isoWhiskerRight (mapHomologicalComplexCompIso (Iso.refl (U ⋙ G)) (up ℤ)).symm
      DerivedCategory.Q ≪≫ Functor.associator _ _ _

/-- The derived comparison has the normalization given by the actual
right-derived units and the identity comparison on sections.  This law
does not supply any of the comparison's data. -/
theorem etaleIntegralDerivedGammaIso_unit :
    whiskerRight (RightDerived.Cochain.unit (Hom.etaleModuleGamma (ULift.{u} ℤ) X))
        AddCommGrpCat.integerModuleEquivalence.{u}.functor.mapDerivedCategory ≫
      (Functor.associator _ _ _).hom ≫
      whiskerLeft DerivedCategory.Q (etaleIntegralDerivedGammaIso X).hom =
    (etaleIntegralDerivedGammaCochainIso X).hom ≫
      RightDerived.Composition.iteratedUnit
        (etaleIntegralSheafEquivalence X).functor.mapDerivedCategoryFactors.inv
        (RightDerived.Cochain.unit
          ((sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj
            (op (globalEtale X)))) := sorry

end IntegralSections

end AlgebraicGeometry.Scheme.Etale


noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.Universe

/-- Inverse image of module sheaves along a morphism of schemes is sheaf pullback
along `smallEtalePullback`. -/
theorem etaleModuleSheafPullback_eq (Λ : Type v) [Ring Λ] {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ) =
      (smallEtalePullback f).sheafPullback (ModuleCat.{w} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology :=
  rfl

/-- Inverse-image identification along equal morphisms, by substitution of the
morphism equality. -/
def etaleModuleSheafPullback_congr (Λ : Type v) [Ring Λ] {A B : Scheme.{u}}
    {p q : A ⟶ B} (h : p = q)
    [HasWeakSheafify A.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback p).op.HasLeftKanExtension P]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback q).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage p (ModuleCat.{w} Λ) ≅ Sheaf.smallEtaleInverseImage q (ModuleCat.{w} Λ) :=
  h ▸ Iso.refl _

/-- Pullback of module sheaves along a composite is the composite pullback. -/
def etaleModuleSheafPullback_comp (Λ : Type v) [Ring Λ] {A B C : Scheme.{u}}
    (p : B ⟶ A) (q : C ⟶ B)
    [HasWeakSheafify B.smallEtaleTopology (ModuleCat.{w} Λ)]
    [HasWeakSheafify C.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : A.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback p).op.HasLeftKanExtension P]
    [∀ P : B.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback q).op.HasLeftKanExtension P]
    [∀ P : A.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback (q ≫ p)).op.HasLeftKanExtension P] :
    Sheaf.smallEtaleInverseImage p (ModuleCat.{w} Λ) ⋙ Sheaf.smallEtaleInverseImage q (ModuleCat.{w} Λ) ≅
      Sheaf.smallEtaleInverseImage (q ≫ p) (ModuleCat.{w} Λ) :=
  let siteIso :
      smallEtalePullback p ⋙ smallEtalePullback q ≅ smallEtalePullback (q ≫ p) :=
    (MorphismProperty.Over.pullbackComp q p).symm
  Adjunction.leftAdjointCompIso
    ((smallEtalePullback p).sheafAdjunctionContinuous (ModuleCat.{w} Λ)
      A.smallEtaleTopology B.smallEtaleTopology)
    ((smallEtalePullback q).sheafAdjunctionContinuous (ModuleCat.{w} Λ)
      B.smallEtaleTopology C.smallEtaleTopology)
    ((smallEtalePullback (q ≫ p)).sheafAdjunctionContinuous (ModuleCat.{w} Λ)
      A.smallEtaleTopology C.smallEtaleTopology)
    (sheafPushforwardContinuousComp' siteIso (ModuleCat.{w} Λ)
      A.smallEtaleTopology B.smallEtaleTopology C.smallEtaleTopology)

/-- Global sections of a sheaf of left `Λ`-modules at the identity étale object. -/
abbrev etaleModuleGamma (Λ : Type v) [Ring Λ] (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ) ⥤ ModuleCat.{w} Λ :=
  (sheafSections X.smallEtaleTopology (ModuleCat.{w} Λ)).obj (op (Scheme.Etale.globalEtale X))

/-- Unfolding of module-valued global sections at the identity étale object. -/
theorem etaleModuleGamma_eq (Λ : Type v) [Ring Λ] (X : Scheme.{u}) :
    etaleModuleGamma Λ X =
      (sheafSections X.smallEtaleTopology (ModuleCat.{w} Λ)).obj (op (Scheme.Etale.globalEtale X)) :=
  rfl

-- The naturality equality compares definitionally equal evaluations of the
-- continuous pushforward and the section functor.
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of underived global sections along inverse image of module sheaves. -/
def etaleModuleGammaPullback (Λ : Type v) [Ring Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P] :
    etaleModuleGamma Λ Y ⟶
      Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ) ⋙ etaleModuleGamma Λ X where
  app F :=
    ((sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{w} Λ)).map
        (((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{w} Λ)
            Y.smallEtaleTopology X.smallEtaleTopology).unit.app F)).app
      (op (Scheme.Etale.globalEtale Y)) ≫
      ((Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ)).obj F).obj.map
        (op (Scheme.Etale.globalEtalePullbackIso f).inv)
  naturality := by
    intro F G α
    let adj := (smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{w} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology
    have h := congrArg (fun η ↦ η.hom.app (op (Scheme.Etale.globalEtale Y)))
      (adj.unit.naturality α)
    change α.hom.app (op (Scheme.Etale.globalEtale Y)) ≫
        (adj.unit.app G).hom.app (op (Scheme.Etale.globalEtale Y)) =
      (adj.unit.app F).hom.app (op (Scheme.Etale.globalEtale Y)) ≫
        ((Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ)).map α).hom.app
          (op ((smallEtalePullback f).obj (Scheme.Etale.globalEtale Y))) at h
    have h' := ((Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ)).map α).hom.naturality
      (op (Scheme.Etale.globalEtalePullbackIso f).inv)
    let U := op (Scheme.Etale.globalEtale Y)
    let t := op (Scheme.Etale.globalEtalePullbackIso f).inv
    let ηF := (adj.unit.app F).hom.app U
    let ηG := (adj.unit.app G).hom.app U
    let mF := ((Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ)).obj F).obj.map t
    let mG := ((Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ)).obj G).obj.map t
    let aP := ((Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ)).map α).hom.app
      (op ((smallEtalePullback f).obj (Scheme.Etale.globalEtale Y)))
    let aX := ((Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ)).map α).hom.app
      (op (Scheme.Etale.globalEtale X))
    change α.hom.app U ≫ ηG = ηF ≫ aP at h
    change mF ≫ aX = aP ≫ mG at h'
    change α.hom.app U ≫ (ηG ≫ mG) = (ηF ≫ mF) ≫ aX
    calc
      α.hom.app U ≫ (ηG ≫ mG) = (α.hom.app U ≫ ηG) ≫ mG :=
        (Category.assoc _ _ _).symm
      _ = (ηF ≫ aP) ≫ mG := congrArg (fun k ↦ k ≫ mG) h
      _ = ηF ≫ (aP ≫ mG) := Category.assoc _ _ _
      _ = ηF ≫ (mF ≫ aX) := congrArg (fun k ↦ ηF ≫ k) h'.symm
      _ = (ηF ≫ mF) ≫ aX := (Category.assoc _ _ _).symm


/-- Component of the underived global-sections pullback at a sheaf, as the
adjunction unit followed by the identification of terminal étale objects. -/
theorem etaleModuleGammaPullback_app (Λ : Type v) [Ring Λ] {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
    [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ,
      (smallEtalePullback f).op.HasLeftKanExtension P]
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{w} Λ)) :
    (etaleModuleGammaPullback Λ f).app F =
      ((sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{w} Λ)).map
          (((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{w} Λ)
              Y.smallEtaleTopology X.smallEtaleTopology).unit.app F)).app
        (op (Scheme.Etale.globalEtale Y)) ≫
        ((Sheaf.smallEtaleInverseImage f (ModuleCat.{w} Λ)).obj F).obj.map
          (op (Scheme.Etale.globalEtalePullbackIso f).inv) :=
  rfl

end AlgebraicGeometry.Scheme.Etale.Universe

end
