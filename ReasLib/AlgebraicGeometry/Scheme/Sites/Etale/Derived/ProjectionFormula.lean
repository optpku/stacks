module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.GroupTheory.Torsion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.InverseImage.Tensor

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf
open CategoryTheory.DerivedCategory
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} {Λ : Type v} [CommRing Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [((X.smallEtaleTopology.W :
    MorphismProperty (X.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ))).IsMonoidal]
local instance hasWeakSheafifyX :
    HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ) :=
  HasSheafify.isRightAdjoint
local instance monoidalCategoryX :
    MonoidalCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) :=
  Sheaf.moduleSheafMonoidalCategory
variable [MonoidalPreadditive (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [((Y.smallEtaleTopology.W :
    MorphismProperty (Y.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ))).IsMonoidal]
local instance hasWeakSheafifyY :
    HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{v} Λ) :=
  HasSheafify.isRightAdjoint
local instance monoidalCategoryY :
    MonoidalCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ)) :=
  Sheaf.moduleSheafMonoidalCategory
variable [MonoidalPreadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ (K L : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) (ComplexShape.up ℤ)]
variable [∀ (K L : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))) (ComplexShape.up ℤ)]
variable [hXTensor :
    DerivedTensor.Right.Has (C := Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [hYTensor :
    DerivedTensor.Right.Has (C := Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))]

/-- For a proper morphism of schemes and a torsion commutative coefficient ring, derived
pushforward on étale module sheaves satisfies the projection formula for arbitrary unbounded
derived objects. -/
theorem etalePushforwardDerived_tensor_inverseImage_of_isProper
    (f : X ⟶ Y) [IsProper f]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{v} Λ) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{v} Λ) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) (ComplexShape.up ℤ))]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{v} Λ) Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint]
    [((smallEtalePullback f).sheafPullback
        (ModuleCat.{v} Λ) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [PreservesFiniteLimits
      ((smallEtalePullback f).sheafPullback
        (ModuleCat.{v} Λ) Y.smallEtaleTopology X.smallEtaleTopology)]
    [PreservesFiniteColimits
      ((smallEtalePullback f).sheafPullback
        (ModuleCat.{v} Λ) Y.smallEtaleTopology X.smallEtaleTopology)]
    (hΛ : AddMonoid.IsTorsion Λ)
    (E : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)))
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{v} Λ))) :
    Nonempty
      ((RightDerived.Cochain.functor
            ((smallEtalePullback f).sheafPushforwardContinuous
              (ModuleCat.{v} Λ) Y.smallEtaleTopology X.smallEtaleTopology)).obj E ⊗ᴸ K ≅
        (RightDerived.Cochain.functor
            ((smallEtalePullback f).sheafPushforwardContinuous
              (ModuleCat.{v} Λ) Y.smallEtaleTopology X.smallEtaleTopology)).obj
          (E ⊗ᴸ
            (((smallEtalePullback f).sheafPullback
                (ModuleCat.{v} Λ) Y.smallEtaleTopology X.smallEtaleTopology).mapDerivedCategory.obj
              K))) := sorry

end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme.Hom

-- Pin the coefficient-sheaf tensor to the canonical localization structure while
-- elaborating the class assumptions below.  The explicit weak-sheafification
-- projection avoids the typeclass search loop introduced by the updated API.
local instance etaleModuleSheafMonoidalCategory {S : Scheme.{u}} {Λ : Type v}
    [CommRing Λ] [HasSheafify S.smallEtaleTopology (ModuleCat.{v} Λ)]
    [hW : (S.smallEtaleTopology.W (A := ModuleCat.{v} Λ)).IsMonoidal] :
    MonoidalCategory (Sheaf S.smallEtaleTopology (ModuleCat.{v} Λ)) :=
  @Sheaf.moduleSheafMonoidalCategory _ _ S.smallEtaleTopology Λ inferInstance
    HasSheafify.isRightAdjoint hW

/-- For a proper morphism and a bounded-below complex with locally torsion cohomology,
the canonical projection-formula morphism is invertible. Both tensor expressions are
bounded below. `ULift ℤ` represents integer coefficients via `ULift.ringEquiv`. -/
theorem etaleDerivedPushforward_tensor_inverseImage
    {X Y : Scheme.{u}}
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
    [∀ V : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over V) (ModuleCat.{u} (ULift.{u} ℤ))]
    [∀ V : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over V) (ModuleCat.{u} (ULift.{u} ℤ))]
    [(X.smallEtaleTopology.W (A := ModuleCat.{u} (ULift.{u} ℤ))).IsMonoidal]
    [(Y.smallEtaleTopology.W (A := ModuleCat.{u} (ULift.{u} ℤ))).IsMonoidal]

    [MonoidalPreadditive (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
    [MonoidalPreadditive (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
    [∀ G₁ G₂ : GradedObject ℤ
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))), GradedObject.HasTensor G₁ G₂]
    [∀ G₁ G₂ : GradedObject ℤ
    (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))), GradedObject.HasTensor G₁ G₂]

    [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
    [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
    [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
    [HomotopyCategory.Koszul.TensorDescends (C := (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))))]
    [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
    [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
    [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
    [HomotopyCategory.Koszul.TensorDescends (C := (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))))]

    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]

    [DerivedTensor.Bifunctor.Has
    (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
    [DerivedTensor.Bifunctor.Has
    (C := Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]

    [X.smallEtaleTopology.HasSheafCompose
      (forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u})]
    (f : X ⟶ Y) [IsProper f]
    [∀ F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} (ULift.{u} ℤ),
  (smallEtalePullback f).op.HasLeftKanExtension F]
    [((smallEtalePullback f).sheafPushforwardContinuous
    (ModuleCat.{u} (ULift.{u} ℤ)) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
  (CategoryTheory.Functor.RightDerived.Cochain.toDerived
    ((smallEtalePullback f).sheafPushforwardContinuous
      (ModuleCat.{u} (ULift.{u} ℤ)) Y.smallEtaleTopology X.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) (ComplexShape.up ℤ))]
    [IsGrothendieckAbelian (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]

    (E : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))))
    (hE : ∀ i : ℤ,
      IsLocallyTorsion
        ((sheafCompose X.smallEtaleTopology
            (forget₂ (ModuleCat.{u} (ULift.{u} ℤ)) AddCommGrpCat.{u})).obj
          ((DerivedCategory.Plus.homologyFunctor
              (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) i).obj E)))
    (K : DerivedCategory.Plus (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :
    (∃ n : ℤ,
      (DerivedTensor.Bifunctor.obj (DerivedCategory.Plus.ι.obj E)
        ((Etale.etaleModuleDerivedInverseImage f (ULift.{u} ℤ)).obj
          (DerivedCategory.Plus.ι.obj K))).IsGE n) ∧
    (∃ n : ℤ,
      (DerivedTensor.Bifunctor.obj
        ((Etale.etaleDerivedPushforward f).obj (DerivedCategory.Plus.ι.obj E))
        (DerivedCategory.Plus.ι.obj K)).IsGE n) ∧
    IsIso (Etale.moduleDerivedProjectionFormulaHom f (ULift.{u} ℤ)
      (hTensorTarget := Etale.moduleDerivedInverseImageTensorTarget_isLeftDerivedFunctor f _)
      (DerivedCategory.Plus.ι.obj E) (DerivedCategory.Plus.ι.obj K)) := sorry

end AlgebraicGeometry.Scheme.Hom

end
