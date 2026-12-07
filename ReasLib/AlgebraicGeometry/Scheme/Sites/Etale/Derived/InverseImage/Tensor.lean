module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.InverseImage.Adjunction

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Sheaf CategoryTheory.DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme ComplexShape

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.Etale

variable {A B : Scheme.{u}} (p : A ⟶ B) (Λ : Type u) [CommRing Λ]
variable [HasSheafify A.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify B.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ V : A.Etale, HasWeakSheafify (A.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
variable [∀ V : B.Etale, HasWeakSheafify (B.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
variable [∀ F : B.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback p).op.HasLeftKanExtension F]
variable [(A.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
variable [(B.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]

variable [MonoidalPreadditive (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [MonoidalPreadditive (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ G₁ G₂ : GradedObject ℤ
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)), GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ : GradedObject ℤ
    (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)), GradedObject.HasTensor G₁ G₂]

variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)))]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ)))]

variable [HasDerivedCategory.{w} (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory.{w} (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))]

variable [DerivedTensor.Bifunctor.Has
    (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [DerivedTensor.Bifunctor.Has
    (C := Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- Exact étale inverse image preserves K-flat complexes. Consequently applying it in
both variables to the derived tensor computes the left derived functor of the ordinary
inverse-image tensor target, with the displayed canonical counit. See Stacks,
Cohomology on Sites, Lemmas `pullback-K-flat` and `pullback-tensor-product`. -/
theorem moduleDerivedInverseImageTensorTarget_isLeftDerivedFunctor :
    ((etaleModuleDerivedInverseImage p Λ).prod (etaleModuleDerivedInverseImage p Λ) ⋙
      DerivedTensor.Bifunctor.functor).IsLeftDerivedFunctor
        (moduleDerivedInverseImageTensorTargetCounit p Λ) DerivedTensor.Bifunctor.qis :=
  moduleDerivedInverseImageTensorTarget_isLeftDerived_from_complex p Λ

variable [hTensorTarget :
    ((etaleModuleDerivedInverseImage p Λ).prod (etaleModuleDerivedInverseImage p Λ) ⋙
      DerivedTensor.Bifunctor.functor).IsLeftDerivedFunctor
        (moduleDerivedInverseImageTensorTargetCounit p Λ) DerivedTensor.Bifunctor.qis]

/-- The canonical lift of the ordinary inverse-image tensor comparison through the
canonical derived-tensor counits. Its normalization uniquely determines this lift. -/
def moduleDerivedInverseImageTensorNatTrans :
    moduleDerivedInverseImageTensorComparison p Λ :=
  Functor.leftDerivedNatTrans _ _
    (moduleDerivedInverseImageTensorSourceCounit p Λ)
    (moduleDerivedInverseImageTensorTargetCounit p Λ)
    DerivedTensor.Bifunctor.qis (modulePullbackHomotopyTensorHom p Λ)

/-- The canonical lift has the normalization of the concrete total-complex comparison. -/
theorem moduleDerivedInverseImageTensorNatTrans_isNormalized :
    moduleDerivedInverseImageTensorIsNormalized p Λ
      (moduleDerivedInverseImageTensorNatTrans p Λ) :=
  Functor.leftDerivedNatTrans_fac _ _ _ _ _ _

omit hTensorTarget in
/-- The canonical inverse-image tensor comparison with its target derived-functor
instance supplied by the concrete construction. -/
def moduleDerivedInverseImageTensorNatTransCanonical :
    moduleDerivedInverseImageTensorComparison p Λ := by
  letI :
      ((etaleModuleDerivedInverseImage p Λ).prod (etaleModuleDerivedInverseImage p Λ) ⋙
        DerivedTensor.Bifunctor.functor).IsLeftDerivedFunctor
          (moduleDerivedInverseImageTensorTargetCounit p Λ) DerivedTensor.Bifunctor.qis :=
    moduleDerivedInverseImageTensorTarget_isLeftDerivedFunctor p Λ
  exact moduleDerivedInverseImageTensorNatTrans p Λ

omit hTensorTarget in
/-- The canonical inverse-image tensor comparison is normalized. -/
theorem moduleDerivedInverseImageTensorNatTransCanonical_isNormalized :
    moduleDerivedInverseImageTensorIsNormalized p Λ
      (moduleDerivedInverseImageTensorNatTransCanonical p Λ) := by
  letI :
      ((etaleModuleDerivedInverseImage p Λ).prod (etaleModuleDerivedInverseImage p Λ) ⋙
        DerivedTensor.Bifunctor.functor).IsLeftDerivedFunctor
          (moduleDerivedInverseImageTensorTargetCounit p Λ) DerivedTensor.Bifunctor.qis :=
    moduleDerivedInverseImageTensorTarget_isLeftDerivedFunctor p Λ
  exact moduleDerivedInverseImageTensorNatTrans_isNormalized p Λ

variable [((smallEtalePullback p).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) B.smallEtaleTopology A.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (CategoryTheory.Functor.RightDerived.Cochain.toDerived
    ((smallEtalePullback p).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) B.smallEtaleTopology A.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ))]
variable [IsGrothendieckAbelian (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- The projection-formula morphism is adjoint to the canonical inverse-image tensor
comparison followed by tensoring the derived adjunction counit with the identity. -/
def moduleDerivedProjectionFormulaHom
    (E : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} Λ)))
    (K : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} Λ))) :
    DerivedTensor.Bifunctor.obj ((etaleDerivedPushforward p).obj E) K ⟶
      (etaleDerivedPushforward p).obj
        (DerivedTensor.Bifunctor.obj E ((etaleModuleDerivedInverseImage p Λ).obj K)) :=
  (etaleModuleDerivedInverseImageAdjunction p Λ).homEquiv _ _
    (moduleDerivedInverseImageTensorHom p Λ
        (moduleDerivedInverseImageTensorNatTrans p Λ) _ _ ≫
      DerivedTensor.Bifunctor.functor.map
        ((etaleModuleDerivedInverseImageAdjunction p Λ).counit.app E,
          𝟙 ((etaleModuleDerivedInverseImage p Λ).obj K)))

end AlgebraicGeometry.Scheme.Etale

end
