module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.GroupTheory.Torsion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.CompactSupport
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero.Exactness
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Preservation
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

-- Use the given coproduct shape before searching for specialized colimit instances.
attribute [local instance 1100] hasColimitOfHasColimitsOfShape
open CategoryTheory.Functor
open CategoryTheory.GrothendieckTopology
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- Derived extension by zero preserves arbitrary coproducts by its actual
adjunction to derived restriction. In particular this applies to the open
immersion of a compactification, independently of its proper structure map. -/
theorem etaleDerivedExtensionByZero_preservesCoproducts
    {U S : Scheme.{u}} (j : U ⟶ S) [Etale j] (Λ : Type u) [CommRing Λ]
    [HasSheafify U.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ V : U.Etale,
      HasWeakSheafify (U.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasSheafify S.smallEtaleTopology (ModuleCat.{u} Λ)]
    [∀ V : S.Etale,
      HasWeakSheafify (S.smallEtaleTopology.over V) (ModuleCat.{u} Λ)]
    [HasDerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u} Λ))]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
      (etaleRestriction j).op.HasLeftKanExtension F]
    [(etaleExtensionByZero j (ModuleCat.{u} Λ)).Additive]
    [PreservesFiniteLimits (etaleExtensionByZero j (ModuleCat.{u} Λ))]
    [PreservesFiniteColimits (etaleExtensionByZero j (ModuleCat.{u} Λ))]
    (I : Type u) :
    PreservesColimitsOfShape (Discrete I)
      (etaleExtensionByZero j (ModuleCat.{u} Λ)).mapDerivedCategory := by
  exact (etaleDerivedExtensionByZeroAdjunction j Λ).leftAdjoint_preservesColimits.preservesColimitsOfShape

variable {Y : Scheme.{u}} (X : Over Y) {Λ : Type u} [CommRing Λ]
variable [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]
variable (P : Compactification.Of Y X)
variable [HasSheafify X.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : X.left.Etale,
  HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify P.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : P.obj.right.left.Etale,
  HasWeakSheafify (P.obj.right.left.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : Y.Etale,
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F]
variable [(etaleExtensionByZero (Compactification.Of.ι P)
    (ModuleCat.{u} Λ)).Additive]
variable [PreservesFiniteLimits
  (etaleExtensionByZero (Compactification.Of.ι P) (ModuleCat.{u} Λ))]
variable [PreservesFiniteColimits
  (etaleExtensionByZero (Compactification.Of.ι P) (ModuleCat.{u} Λ))]
variable [((smallEtalePullback P.obj.right.hom).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) Y.smallEtaleTopology
    P.obj.right.left.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback P.obj.right.hom).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.smallEtaleTopology
      P.obj.right.left.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]

section CoproductComparison

variable {I : Type u} (K : I → DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)))
variable [HasCoproductsOfShape I (DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)))]
variable [HasCoproductsOfShape I (DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))]

/-- Derived lower shriek along a separated finite-type morphism of quasi-compact,
quasi-separated schemes commutes with coproducts of uniformly bounded-below
families with torsion cohomology sheaves. -/
theorem etaleDerivedLowerShriek_preservesCoproduct
    [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    [HasSheafCompose X.left.smallEtaleTopology
      (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
    (a : ℤ) (hK : ∀ i, DerivedCategory.IsGE (K i) a)
    (h_tors : ∀ i, etaleDerivedIsTorsion (K i)) :
    IsIso (CategoryTheory.Limits.sigmaComparison (etaleDerivedLowerShriek X P) K) := by
  letI : IsGrothendieckAbelian.{u}
      (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology
      P.obj.right.left (ModuleCat.{u} Λ)
  letI : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (etaleModulePushforward P.obj.right.hom Λ))
      (HomologicalComplex.quasiIso
        (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))
        (ComplexShape.up ℤ)) :=
    KInjectiveModel.hasRightDerived.{u} (etaleModulePushforward P.obj.right.hom Λ)
  letI : HasCoproductsOfShape I
      (DerivedCategory (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))) :=
    DerivedCategory.Coproduct.hasCoproductsOfShape_of_grothendieck
  let E := (etaleExtensionByZero (Compactification.Of.ι P)
    (ModuleCat.{u} Λ)).mapDerivedCategory
  let R := etaleDerivedPushforward P.obj.right.hom (Λ := Λ)
  letI : HasColimit (Discrete.functor (E.obj ∘ K)) :=
    HasColimitsOfShape.has_colimit _
  letI := etaleDerivedExtensionByZero_preservesCoproducts (Compactification.Of.ι P) Λ I
  have hEK : ∀ i, DerivedCategory.IsGE (E.obj (K i)) a := by
    intro i
    letI := hK i
    exact ExactFunctor.Derived.isGE
      (ExactFunctor.of (etaleExtensionByZero (Compactification.Of.ι P)
        (ModuleCat.{u} Λ))) (K i) a
  letI := etaleDerivedModulePushforward_preservesCoproduct
    P.obj.right.hom (Λ := Λ) (E.obj ∘ K) a hEK
  letI : PreservesColimit (Discrete.functor (E.obj ∘ K)) R :=
    PreservesCoproduct.of_iso_comparison R _
  letI : PreservesColimit (Discrete.functor K ⋙ E) R :=
    preservesColimit_of_iso_diagram R (Discrete.compNatIsoDiscrete K E).symm
  change IsIso (sigmaComparison (E ⋙ R) K)
  infer_instance

end CoproductComparison

/-- Derived lower shriek along a separated finite-type morphism of quasi-compact,
quasi-separated schemes preserves arbitrary discrete coproducts when the
coefficient ring is additively torsion. -/
theorem etaleDerivedLowerShriek_preservesCoproducts
    [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    (hΛ : AddMonoid.IsTorsion Λ) (I : Type u)
    [HasCoproductsOfShape I (DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)))]
    [HasCoproductsOfShape I (DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))] :
    PreservesColimitsOfShape (Discrete I)
      (etaleDerivedLowerShriek X P :
        DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)) ⥤ DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))) := by
  letI := etaleDerivedExtensionByZero_preservesCoproducts (Compactification.Of.ι P) Λ I
  letI := etaleDerivedModulePushforward_preservesCoproducts_of_isProper
    P.obj.right.hom (Λ := Λ) hΛ I
  unfold etaleDerivedLowerShriek
  infer_instance

end AlgebraicGeometry.Scheme.Etale

end
