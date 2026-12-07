module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ProjectionFormula
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.Sheaf CategoryTheory.DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

/- Lemma 59.92.5: for a proper morphism, bounded-below étale complexes satisfy the
projection formula when the first complex has torsion cohomology. Abelian sheaves are
represented by modules over `ULift.{u} ℤ`, canonically identified with integer modules
by `ULift.ringEquiv`. Both tensor expressions are bounded below. -/
@[stacks 0F0F] #check
  (AlgebraicGeometry.Scheme.Hom.etaleDerivedPushforward_tensor_inverseImage :
    ∀ {X Y : Scheme.{u}}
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
    (K : DerivedCategory.Plus (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))),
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
      (DerivedCategory.Plus.ι.obj E) (DerivedCategory.Plus.ι.obj K)))

end

end
