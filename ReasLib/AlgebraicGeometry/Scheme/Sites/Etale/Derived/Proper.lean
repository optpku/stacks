module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Data.ZMod.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

attribute [local instance 1100] hasColimitOfHasColimitsOfShape

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The unbounded derived direct image on small étale sheaves of `ZMod n`-modules
preserves arbitrary coproducts along a proper morphism when `n` is positive. -/
@[stacks 0F0D]
theorem etalePushforwardDerived_preservesCoproducts_of_isProper
    (f : X ⟶ Y) [IsProper f] (n : ℕ) (hn : 0 < n)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ))]
    (I : Type u)
    [HasColimitsOfShape (Discrete I)
      (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))))]
    [HasColimitsOfShape (Discrete I)
      (DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))))] :
    PreservesColimitsOfShape (Discrete I)
      (RightDerived.Cochain.functor
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology)) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  letI (Z : Scheme.{u}) : IsGrothendieckAbelian.{u}
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology Z _
  letI (Z : Scheme.{u}) : HasDerivedCategory
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))) :=
    HasDerivedCategory.standard _
  letI (Z : Scheme.{u}) : HasColimitsOfSize.{u, u}
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))) :=
    IsGrothendieckAbelian.hasColimits _
  letI (Z : Scheme.{u}) : HasCoproducts.{u}
      (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))) :=
    fun J => HasColimitsOfSize.has_colimits_of_shape
      (C := Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))) (Discrete J)
  letI (Z : Scheme.{u}) : HasCoproductsOfShape I
      (DerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n))))) :=
    DerivedCategory.Coproduct.hasCoproductsOfShape_of_exact
  let G := Etale.etaleModulePushforward f (ULift.{u} (ZMod n))
  letI hG : HasRightDerivedFunctor (RightDerived.Cochain.toDerived G)
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n))))
        (ComplexShape.up ℤ)) := KInjectiveModel.hasRightDerived.{u} G
  letI : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ULift.{u} (ZMod n))) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n))))
        (ComplexShape.up ℤ)) := hG
  letI : PreservesColimitsOfShape (Discrete I) (RightDerived.Cochain.functor G) :=
    AlgebraicGeometry.Scheme.Etale.etaleDerivedModulePushforward_preservesCoproducts_of_isProper_withoutSliceSheafification
      f (Λ := ULift.{u} (ZMod n)) is_add_torsion_of_finite I
  let RF := AlgebraicGeometry.Scheme.Etale.ZModUniverseTransport.derivedPushforward n f
  let EX := AlgebraicGeometry.Scheme.Etale.ZModUniverseTransport.derived n X
  let EY := AlgebraicGeometry.Scheme.Etale.ZModUniverseTransport.derived n Y
  letI : PreservesColimitsOfShape (Discrete I) EX := inferInstance
  letI : PreservesColimitsOfShape (Discrete I) (EX ⋙ RightDerived.Cochain.functor G) :=
    comp_preservesColimitsOfShape EX _
  letI : PreservesColimitsOfShape (Discrete I) (RF ⋙ EY) :=
    preservesColimitsOfShape_of_natIso
      (AlgebraicGeometry.Scheme.Etale.ZModUniverseTransport.pushforwardIso n f).symm
  letI (K : I → DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
      IsIso (sigmaComparison RF K) := by
    exact (AlgebraicGeometry.Scheme.Etale.ZModUniverseTransport.derived_sigmaComparison_isIso_iff n Y RF K).mpr
      (inferInstance : IsIso (sigmaComparison (RF ⋙ EY) K))
  letI (K : I → DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
      PreservesColimit (Discrete.functor K) RF :=
    PreservesCoproduct.of_iso_comparison RF _
  exact preservesColimitsOfShape_of_discrete RF

/-- The unbounded derived direct image along a proper morphism preserves coproducts
for sheaves of modules over `ZMod n` when `n` is nonzero. -/
instance etalePushforwardDerived_preservesCoproducts
    (f : X ⟶ Y) [IsProper f] (n : ℕ) [NeZero n]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ))]
    (I : Type u)
    [HasColimitsOfShape (Discrete I)
      (DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))))]
    [HasColimitsOfShape (Discrete I)
      (DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))))] :
    PreservesColimitsOfShape (Discrete I)
      (RightDerived.Cochain.functor
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology)) :=
  etalePushforwardDerived_preservesCoproducts_of_isProper f n (NeZero.pos n) I

end AlgebraicGeometry.Scheme

end
