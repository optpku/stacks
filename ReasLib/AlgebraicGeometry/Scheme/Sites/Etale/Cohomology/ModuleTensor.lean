module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.GroupTheory.Torsion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CohomologicalDimension
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.DerivedTensor

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf
open CategoryTheory.DerivedCategory
open Opposite
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Etale

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
variable {Λ : Type v} [CommRing Λ]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [((X.smallEtaleTopology.W :
    MorphismProperty (X.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ))).IsMonoidal]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory (ModuleCat.{v} Λ)]
variable [MonoidalPreadditive (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ (K L : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))) (ComplexShape.up ℤ)]
variable [∀ (K L : CochainComplex (ModuleCat.{v} Λ) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor (ModuleCat.{v} Λ)) (ComplexShape.up ℤ)]
variable [hSheafTensor : DerivedTensor.Right.Has
  (C := Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [hModTensor : DerivedTensor.Right.Has (C := ModuleCat.{v} Λ)]
variable [(constantSheaf X.smallEtaleTopology (ModuleCat.{v} Λ)).Additive]
variable [PreservesFiniteLimits (constantSheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [PreservesFiniteColimits (constantSheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [((sheafSections X.smallEtaleTopology (ModuleCat.{v} Λ)).obj
    (op (globalEtale X))).Additive]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      ((sheafSections X.smallEtaleTopology (ModuleCat.{v} Λ)).obj
        (op (globalEtale X))))
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)) (ComplexShape.up ℤ))]

/-- The normalized canonical projection-formula arrow of Stacks 0F12 is invertible.
The witnesses remain in `Prop`: this theorem does not select an adjunction, tensorator or inverse
from an unfinished existence proof. Normalization fixes the ordinary constant-sheaf tensorator,
the derived adjunction counit, and the tensor comparison on localized complexes. -/
theorem rGamma_tensor_constant_module
    (hcd : cohomologicalDimension X ≠ ⊤)
    (hΛ : AddMonoid.IsTorsion Λ)
    (E : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ)))
    (K : DerivedCategory (ModuleCat.{v} Λ)) :
    let F := constantSheaf X.smallEtaleTopology (ModuleCat.{v} Λ)
    let G := (sheafSections X.smallEtaleTopology (ModuleCat.{v} Λ)).obj
      (op (globalEtale X))
    ∃ (hT : IsTerminal (globalEtale X))
      (fm : F.Monoidal)
      (htot : Functor.Cochain.HasMappedTensorTotals F)
      (adj : F.mapDerivedCategory ⊣ RightDerived.Cochain.functor G)
      (t : ∀ M K : DerivedCategory (ModuleCat.{v} Λ),
        F.mapDerivedCategory.obj (M ⊗ᴸ K) ⟶
          F.mapDerivedCategory.obj M ⊗ᴸ F.mapDerivedCategory.obj K),
      (∀ M N, @Functor.LaxMonoidal.μ _ _ _ _ _ _ F fm.toLaxMonoidal M N =
        CategoryTheory.ConstantSheaf.constantTensorator X.smallEtaleTopology M N) ∧
      CategoryTheory.ConstantSheaf.DerivedTensor.IsDerivedAdjunction F G
        (constantSheafAdj X.smallEtaleTopology (ModuleCat.{v} Λ) hT) adj ∧
      (letI := fm
       letI := htot
       CategoryTheory.ConstantSheaf.DerivedTensor.IsCanonicalTensorComparison F t) ∧
      IsIso (CategoryTheory.ConstantSheaf.DerivedTensor.mapOf F G adj t E K) := sorry

end AlgebraicGeometry.Scheme.Etale

end
