module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Normalized derived tensor comparisons for constant sheaves

The projection-formula arrow is the adjoint of inverse-image tensor comparison followed by
counit tensor identity (Cohomology on Sites, Projection formula). Its construction below uses
explicit inputs, never an inverse chosen from a projection-formula theorem. The normalization
conditions record both the original adjunction on complexes and the ordinary tensor comparison.
They prevent an arbitrary derived adjunction or a rescaled tensorator from changing the arrow.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.DerivedCategory ComplexShape
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u v w

namespace CategoryTheory.ConstantSheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {R : Type w} [CommRing R]
variable [HasWeakSheafify J (ModuleCat.{w} R)]
variable [((J.W : MorphismProperty (Cᵒᵖ ⥤ ModuleCat.{w} R))).IsMonoidal]

/-- Tensoring constant presheaves is the constant presheaf on the tensor product. -/
def constantPresheafTensorIso (M N : ModuleCat.{w} R) :
    (Functor.const Cᵒᵖ).obj M ⊗ (Functor.const Cᵒᵖ).obj N ≅
      (Functor.const Cᵒᵖ).obj (M ⊗ N) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intro X Y f; change (𝟙 M ⊗ₘ 𝟙 N) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; simp only [tensorHom_id, id_whiskerRight, Category.id_comp])

/-- The canonical tensorator of the constant sheaf functor, obtained by sheafification. -/
def constantTensorator (M N : ModuleCat.{w} R) :
    (constantSheaf J (ModuleCat.{w} R)).obj M ⊗
        (constantSheaf J (ModuleCat.{w} R)).obj N ⟶
      (constantSheaf J (ModuleCat.{w} R)).obj (M ⊗ N) :=
  (Functor.Monoidal.μIso (presheafToSheaf J (ModuleCat.{w} R))
      ((Functor.const Cᵒᵖ).obj M) ((Functor.const Cᵒᵖ).obj N)).hom ≫
    (presheafToSheaf J (ModuleCat.{w} R)).map (constantPresheafTensorIso M N).hom

end CategoryTheory.ConstantSheaf

universe u₁ v₁ w₁ u₂ v₂ w₂

namespace CategoryTheory.ConstantSheaf.DerivedTensor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
variable [MonoidalCategory A] [MonoidalPreadditive A]
variable [MonoidalCategory B] [MonoidalPreadditive B]
variable [∀ K L : CochainComplex A ℤ,
  HomologicalComplex.HasMapBifunctor K L (curriedTensor A) (up ℤ)]
variable [∀ K L : CochainComplex B ℤ,
  HomologicalComplex.HasMapBifunctor K L (curriedTensor B) (up ℤ)]
variable [DerivedCategory.DerivedTensor.Right.Has (C := A)]
variable [DerivedCategory.DerivedTensor.Right.Has (C := B)]
variable (F : A ⥤ B) [F.Additive]
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable (G : B ⥤ A) [G.Additive]
variable [(RightDerived.Cochain.toDerived G).HasRightDerivedFunctor
  (HomologicalComplex.quasiIso B (up ℤ))]

/-- The projection-formula map: the mate of tensor comparison followed by counit tensor identity.
The adjunction and tensor comparison are explicit data, not chosen from a Prop theorem. -/
def mapOf
    (adj : F.mapDerivedCategory ⊣ RightDerived.Cochain.functor G)
    (t : ∀ M K : DerivedCategory A,
      F.mapDerivedCategory.obj (M ⊗ᴸ K) ⟶
        F.mapDerivedCategory.obj M ⊗ᴸ F.mapDerivedCategory.obj K)
    (E : DerivedCategory B) (K : DerivedCategory A) :
    (RightDerived.Cochain.functor G).obj E ⊗ᴸ K ⟶
      (RightDerived.Cochain.functor G).obj (E ⊗ᴸ F.mapDerivedCategory.obj K) :=
  (adj.homEquiv _ _)
    (t ((RightDerived.Cochain.functor G).obj E) K ≫
      (DerivedCategory.DerivedTensor.Right.functor (F.mapDerivedCategory.obj K)).map
        (adj.counit.app E))

/-- The defining adjoint of the projection-formula arrow. -/
theorem mapOf_adjoint
    (adj : F.mapDerivedCategory ⊣ RightDerived.Cochain.functor G)
    (t : ∀ M K : DerivedCategory A,
      F.mapDerivedCategory.obj (M ⊗ᴸ K) ⟶
        F.mapDerivedCategory.obj M ⊗ᴸ F.mapDerivedCategory.obj K)
    (E : DerivedCategory B) (K : DerivedCategory A) :
    (adj.homEquiv _ _).symm (mapOf F G adj t E K) =
      t ((RightDerived.Cochain.functor G).obj E) K ≫
        (DerivedCategory.DerivedTensor.Right.functor (F.mapDerivedCategory.obj K)).map
          (adj.counit.app E) :=
  (adj.homEquiv _ _).symm_apply_apply _

/-- Normalization of the derived adjunction by the actual degreewise counit of `F ⊣ G`. -/
def IsDerivedAdjunction (adj₀ : F ⊣ G)
    (adj : F.mapDerivedCategory ⊣ RightDerived.Cochain.functor G) : Prop :=
  ∀ (P : CochainComplex B ℤ),
    F.mapDerivedCategory.map ((RightDerived.Cochain.unit G).app P) ≫
        adj.counit.app (DerivedCategory.Q.obj P) =
      F.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (up ℤ)).obj P) ≫
        DerivedCategory.Q.map
          ((adj₀.mapHomologicalComplexAdjunction (up ℤ)).counit.app P)

section TensorNormalization

variable [∀ X Y : GradedObject ℤ A, GradedObject.HasTensor X Y]
variable [∀ X Y Z : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [∀ X Y Z W : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X Y Z W]
variable [∀ X Y : GradedObject ℤ B, GradedObject.HasTensor X Y]
variable [∀ X Y Z : GradedObject ℤ B, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject ℤ B, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [∀ X Y Z W : GradedObject ℤ B, GradedObject.HasTensor₄ObjExt X Y Z W]
variable [HomotopyCategory.Koszul.TensorDescends (C := A)]
variable [HomotopyCategory.Koszul.TensorDescends (C := B)]
variable [F.Monoidal] [Functor.Cochain.HasMappedTensorTotals F]

/-- A derived tensor comparison descends the canonical, ordinary cochain tensorator.
This equation uses only its forward map, not an inverse obtained from an unproved `IsIso`. -/
def IsTensorComparison
    (MA : CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Model (C := A))
    (MB : CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Model (C := B))
    (e : MA.functor ⋙ F.mapDerivedCategory ≅
      (F.mapDerivedCategory.prod F.mapDerivedCategory) ⋙ MB.functor) : Prop :=
  ∀ (P Q : CochainComplex A ℤ),
    e.hom.app (DerivedCategory.Q.obj P, DerivedCategory.Q.obj Q) ≫
        MB.functor.map (Prod.mkHom
          (F.mapDerivedCategoryFactors.hom.app P)
          (F.mapDerivedCategoryFactors.hom.app Q)) ≫
        CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Right.Model.counitAppOfQ MB
          ((F.mapHomologicalComplex (up ℤ)).obj P)
          ((F.mapHomologicalComplex (up ℤ)).obj Q) ≫
        DerivedCategory.Q.map (Functor.Cochain.tensorComparison F P Q) =
      F.mapDerivedCategory.map
          (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Right.Model.counitAppOfQ
            MA P Q) ≫
        F.mapDerivedCategoryFactors.hom.app (P ⊗ Q)

/-- Canonicality of a fixed-right tensor comparison, via existing two-variable model owners.
All witnesses stay inside this proposition; this definition selects no mathematical data. -/
def IsCanonicalTensorComparisonWith
    (t : ∀ M K : DerivedCategory A,
      F.mapDerivedCategory.obj (M ⊗ᴸ K) ⟶
        F.mapDerivedCategory.obj M ⊗ᴸ F.mapDerivedCategory.obj K) : Prop :=
  ∃ (MA : CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Model (C := A))
    (MB : CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Model (C := B))
    (hA : ∀ K, CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Right.Model.Compatible MA K)
    (hB : ∀ K, CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Right.Model.Compatible MB K)
    (e : MA.functor ⋙ F.mapDerivedCategory ≅
      (F.mapDerivedCategory.prod F.mapDerivedCategory) ⋙ MB.functor),
    IsTensorComparison F MA MB e ∧
    ∀ M K, t M K =
      F.mapDerivedCategory.map
        (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
          MA K (hA K) M).hom ≫
      e.hom.app (M, K) ≫
      (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Right.Model.isoAppOf
        MB (F.mapDerivedCategory.obj K) (hB _) (F.mapDerivedCategory.obj M)).inv

end TensorNormalization

/-- Canonical tensor comparison, including existence of the auxiliary graded totalizations.
Keeping these witnesses in `Prop` avoids imposing additional hypotheses on source-facing
projection-formula statements, and does not choose a derived tensor model from them. -/
def IsCanonicalTensorComparison
    [F.Monoidal] [Functor.Cochain.HasMappedTensorTotals F]
    (t : ∀ M K : DerivedCategory A,
      F.mapDerivedCategory.obj (M ⊗ᴸ K) ⟶
        F.mapDerivedCategory.obj M ⊗ᴸ F.mapDerivedCategory.obj K) : Prop :=
  ∃ hAtensor : (∀ X Y : GradedObject ℤ A, GradedObject.HasTensor X Y),
  letI := hAtensor
  ∃ hAleft : (∀ X Y Z : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X Y Z),
  letI := hAleft
  ∃ hAright : (∀ X Y Z : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X Y Z),
  letI := hAright
  ∃ hAext : (∀ X Y Z W : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X Y Z W),
  letI := hAext
  ∃ hAdesc : (HomotopyCategory.Koszul.TensorDescends (C := A)),
  letI := hAdesc
  ∃ hBtensor : (∀ X Y : GradedObject ℤ B, GradedObject.HasTensor X Y),
  letI := hBtensor
  ∃ hBleft : (∀ X Y Z : GradedObject ℤ B, GradedObject.HasGoodTensor₁₂Tensor X Y Z),
  letI := hBleft
  ∃ hBright : (∀ X Y Z : GradedObject ℤ B, GradedObject.HasGoodTensorTensor₂₃ X Y Z),
  letI := hBright
  ∃ hBext : (∀ X Y Z W : GradedObject ℤ B, GradedObject.HasTensor₄ObjExt X Y Z W),
  letI := hBext
  ∃ hBdesc : (HomotopyCategory.Koszul.TensorDescends (C := B)),
  letI := hBdesc
  IsCanonicalTensorComparisonWith F t

end CategoryTheory.ConstantSheaf.DerivedTensor
