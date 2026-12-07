module

public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ZMod
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bifunctor.FixedRight
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ModuleSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.DerivedSections
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global
public import Mathlib.FieldTheory.IsSepClosed

public import ReasLib.CategoryTheory.Sites.AbelianTensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Universe
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.BoundedBelow
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.Tactic.CrossRefAttribute

/-! # The Künneth formula for étale cohomology -/

set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Sheaf CategoryTheory.DerivedCategory Opposite
open CategoryTheory.MonoidalCategory AlgebraicGeometry.Scheme.Hom
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- Weak sheafification of abelian small-étale presheaves follows from exact sheafification.
This is the abelian counterpart of `moduleHasWeakSheafify`. -/
instance (priority := 1100) instHasWeakSheafify_smallEtaleAbelian
    (Z : Scheme.{u}) [HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}] :
    HasWeakSheafify Z.smallEtaleTopology AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

/-- Resolve the existing canonical abelian sheaf tensor directly from the
small-étale sheafification hypothesis. This is the same localized monoidal
structure, with its weak-sheafification certificate supplied explicitly. -/
instance (priority := 11000) etaleKunnethAbelianTensorMonoidalCategory
    (A : Scheme.{u}) [h : HasSheafify A.smallEtaleTopology AddCommGrpCat.{u}] :
    MonoidalCategory (Sheaf A.smallEtaleTopology AddCommGrpCat.{u}) :=
  letI : HasWeakSheafify A.smallEtaleTopology AddCommGrpCat.{u} := h.isRightAdjoint
  abelianTensorMonoidalCategory A.smallEtaleTopology

section

variable {k : Type u} [Field k] [IsSepClosed k]
variable (X Y : SchemeOverField k)
variable [Algebraic X] [Algebraic Y]
variable [HasPullback X.hom Y.hom]
variable (n : ℕ) [NeZero n]
variable [∀ Z : Scheme.{u},
    HasDerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [HasDerivedCategory (ModuleCat.{u} (ZMod n))]
variable [∀ (K L : CochainComplex (ModuleCat.{u} (ZMod n)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (ModuleCat.TensorProduct.functor (ZMod n)) (ComplexShape.up ℤ)]
variable [∀ E : DerivedCategory (ModuleCat.{u} (ZMod n)),
    Functor.HasLeftDerivedFunctor
      (Bifunctor.Right.sourceFunctor (ModuleCat.TensorProduct.functor (ZMod n)) E)
      (HomotopyCategory.quasiIso (ModuleCat.{u} (ZMod n)) (ComplexShape.up ℤ))]
variable [∀ (K L : CochainComplex
      (Sheaf (pullback X.hom Y.hom).smallEtaleTopology (ModuleCat.{u} (ZMod n))) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (ModuleCat.TensorProduct.Sheaf.functor
        (pullback X.hom Y.hom).smallEtaleTopology (ZMod n)) (ComplexShape.up ℤ)]
variable [∀ E : DerivedCategory
      (Sheaf (pullback X.hom Y.hom).smallEtaleTopology (ModuleCat.{u} (ZMod n))),
    Functor.HasLeftDerivedFunctor
      (Bifunctor.Right.sourceFunctor
        (ModuleCat.TensorProduct.Sheaf.functor
          (pullback X.hom Y.hom).smallEtaleTopology (ZMod n)) E)
      (HomotopyCategory.quasiIso
        (Sheaf (pullback X.hom Y.hom).smallEtaleTopology (ModuleCat.{u} (ZMod n)))
        (ComplexShape.up ℤ))]
variable [∀ Z : Scheme.{u},
    ((sheafSections Z.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
      (op (globalEtale Z))).Additive]
variable [∀ Z : Scheme.{u},
    Functor.HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((sheafSections Z.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
          (op (globalEtale Z))))
      (HomologicalComplex.quasiIso
        (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ))]

/-- Over a separably closed field, derived global sections of the external derived tensor
product of arbitrary étale `ZMod n` complexes on finite-type schemes identify with the derived
tensor product of their derived global sections, when `n` is positive and invertible. -/
theorem rGamma_kunneth_zmod_of_finiteType
    (h_n : IsUnit (n : k))
    (E : DerivedCategory
      (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} (ZMod n))))
    (K : DerivedCategory
      (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    Nonempty
      ((RightDerived.Cochain.functor
            ((sheafSections (pullback X.hom Y.hom).smallEtaleTopology
                (ModuleCat.{u} (ZMod n))).obj
              (op (globalEtale (pullback X.hom Y.hom))))).obj
          (Bifunctor.Right.obj
            (ModuleCat.TensorProduct.Sheaf.functor
              (pullback X.hom Y.hom).smallEtaleTopology (ZMod n))
            ((zmodDerivedInverseImage (pullback.fst X.hom Y.hom) n).obj E)
            ((zmodDerivedInverseImage (pullback.snd X.hom Y.hom) n).obj K)) ≅
        Bifunctor.Right.obj (ModuleCat.TensorProduct.functor (ZMod n))
          ((RightDerived.Cochain.functor
              ((sheafSections X.left.smallEtaleTopology
                  (ModuleCat.{u} (ZMod n))).obj
                (op (globalEtale X.left)))).obj E)
          ((RightDerived.Cochain.functor
              ((sheafSections Y.left.smallEtaleTopology
                  (ModuleCat.{u} (ZMod n))).obj
                (op (globalEtale Y.left)))).obj K)) := sorry

end

variable {k : Type u} [Field k]
variable (X Y : SchemeOverField k)
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable [HasPullback X.hom Y.hom]

section

variable [∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ Z : Scheme.{u},
    HasInjectiveResolutions (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {A B : Scheme.{u}} (h : A ⟶ B),
    ((smallEtalePullback h).sheafPushforwardContinuous AddCommGrpCat.{u}
      B.smallEtaleTopology A.smallEtaleTopology).IsRightAdjoint]
variable [∀ Z : Scheme.{u},
    HasDerivedCategory.{u + 1} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]
local instance : HasWeakSheafify
    (pullback X.hom Y.hom).smallEtaleTopology AddCommGrpCat.{u} :=
  (‹∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}›
    (pullback X.hom Y.hom)).isRightAdjoint

local instance : MonoidalCategory
    (Sheaf (pullback X.hom Y.hom).smallEtaleTopology AddCommGrpCat.{u}) :=
  abelianTensorMonoidalCategory (pullback X.hom Y.hom).smallEtaleTopology

variable [((pullback X.hom Y.hom).smallEtaleTopology.W
    (A := AddCommGrpCat.{u})).IsMonoidal]
variable [MonoidalPreadditive AddCommGrpCat.{u}]
variable [∀ (K L : CochainComplex AddCommGrpCat.{u} ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor AddCommGrpCat.{u}) (ComplexShape.up ℤ)]
variable [hAbTensor : DerivedTensor.Right.Has (C := AddCommGrpCat.{u})]
variable [MonoidalPreadditive
    (Sheaf (pullback X.hom Y.hom).smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ (K L : CochainComplex
      (Sheaf (pullback X.hom Y.hom).smallEtaleTopology AddCommGrpCat.{u}) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor
        (Sheaf (pullback X.hom Y.hom).smallEtaleTopology AddCommGrpCat.{u}))
      (ComplexShape.up ℤ)]
variable [hXYTensor :
    DerivedTensor.Right.Has
      (C := Sheaf (pullback X.hom Y.hom).smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ Z : Scheme.{u},
    ((sheafSections Z.smallEtaleTopology AddCommGrpCat.{u}).obj
      (op (globalEtale Z))).Additive]
variable [∀ Z : Scheme.{u},
    Functor.HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((sheafSections Z.smallEtaleTopology AddCommGrpCat.{u}).obj
          (op (globalEtale Z))))
      (HomologicalComplex.quasiIso
        (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) (ComplexShape.up ℤ))]

/-- If `k` is a separably closed field, `X` is proper over `k`,
`Y` is quasi-compact and quasi-separated over `k`, `E ∈ D⁺(X_étale)` has torsion
cohomology sheaves, and `K ∈ D⁺(Y_étale)`, then
`RΓ(X ×_{Spec k} Y, pr₁⁻¹ E ⊗ᴸ pr₂⁻¹ K)` is isomorphic in `D(Ab)` to
`RΓ(X, E) ⊗ᴸ RΓ(Y, K)`. -/
@[stacks 0F14]
theorem rGamma_kunneth
    [IsSepClosed k] [IsProper X.hom]
    [CompactSpace Y.left] [QuasiSeparatedSpace Y.left]
    (E : DerivedCategory.Plus (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u}))
    (hE : DerivedCategory.Plus.cohomologyIn
      (IsLocallyTorsion :
        ObjectProperty (Sheaf X.left.smallEtaleTopology AddCommGrpCat.{u})) E)
    (K : DerivedCategory.Plus (Sheaf Y.left.smallEtaleTopology AddCommGrpCat.{u})) :
    Nonempty
      ((RightDerived.Cochain.functor
            ((sheafSections (pullback X.hom Y.hom).smallEtaleTopology
                AddCommGrpCat.{u}).obj
              (op (globalEtale (pullback X.hom Y.hom))))).obj
          (DerivedCategory.Plus.ι.obj
              ((etaleDerivedInverseImage (pullback.fst X.hom Y.hom)).obj E) ⊗ᴸ
            DerivedCategory.Plus.ι.obj
              ((etaleDerivedInverseImage (pullback.snd X.hom Y.hom)).obj K)) ≅
        ((RightDerived.Cochain.functor
              ((sheafSections X.left.smallEtaleTopology AddCommGrpCat.{u}).obj
                (op (globalEtale X.left)))).obj
            (DerivedCategory.Plus.ι.obj E) ⊗ᴸ
          (RightDerived.Cochain.functor
              ((sheafSections Y.left.smallEtaleTopology AddCommGrpCat.{u}).obj
                (op (globalEtale Y.left)))).obj
            (DerivedCategory.Plus.ι.obj K))) := sorry

end

section

open scoped ModuleCat.MonoidalCategoryMax

variable (n : ℕ)
variable [∀ Z : Scheme.{u},
    HasSheafify Z.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
variable [∀ Z : Scheme.{u},
    HasDerivedCategory (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [HasDerivedCategory (ModuleCat.{u} (ZMod n))]
variable [∀ {A B : Scheme.{u}} (h : A ⟶ B),
    ((smallEtalePullback h).sheafPushforwardContinuous (ModuleCat.{u} (ZMod n))
      B.smallEtaleTopology A.smallEtaleTopology).IsRightAdjoint]
variable [∀ {A B : Scheme.{u}} (h : A ⟶ B),
    PreservesFiniteLimits (zmodSheafPullback h n)]
variable [∀ {A B : Scheme.{u}} (h : A ⟶ B), (zmodSheafPullback h n).Additive]
variable [∀ {A B : Scheme.{u}} (h : A ⟶ B), (zmodSheafPushforward h n).Additive]
variable [((pullback X.hom Y.hom).smallEtaleTopology.W
    (A := ModuleCat.{u} (ZMod n))).IsMonoidal]
variable [MonoidalPreadditive (ModuleCat.{u} (ZMod n))]
variable [∀ (K L : CochainComplex (ModuleCat.{u} (ZMod n)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ)]
variable [hModTensor :
    DerivedTensor.Right.Has (C := ModuleCat.{u} (ZMod n))]
variable [MonoidalPreadditive
    (Sheaf (pullback X.hom Y.hom).smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [∀ (K L : CochainComplex
      (Sheaf (pullback X.hom Y.hom).smallEtaleTopology (ModuleCat.{u} (ZMod n))) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor
        (Sheaf (pullback X.hom Y.hom).smallEtaleTopology (ModuleCat.{u} (ZMod n))))
      (ComplexShape.up ℤ)]
variable [hXYModTensor :
    DerivedTensor.Right.Has
      (C := Sheaf (pullback X.hom Y.hom).smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [∀ Z : Scheme.{u},
    ((sheafSections Z.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
      (op (globalEtale Z))).Additive]
variable [∀ Z : Scheme.{u},
    Functor.HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((sheafSections Z.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
          (op (globalEtale Z))))
      (HomologicalComplex.quasiIso
        (Sheaf Z.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ))]

/-- Over a separably closed field, let `X` be proper and `Y` be of finite type.
For a nonzero modulus `n` and `E ∈ D(X_étale, ZMod n)` and `K ∈ D(Y_étale, ZMod n)` one has
`RΓ(X ×_{Spec k} Y, pr₁⁻¹ E ⊗ᴸ pr₂⁻¹ K) ≅ RΓ(X, E) ⊗ᴸ RΓ(Y, K)`
in `D(ModuleCat (ZMod n))`. -/
@[stacks 0F14]
theorem rGamma_kunneth_zmod
    [IsSepClosed k] [IsProper X.hom]
    [CompactSpace Y.left] [QuasiSeparatedSpace Y.left] [Algebraic Y] [NeZero n]
    (E : DerivedCategory
      (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} (ZMod n))))
    (K : DerivedCategory
      (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    Nonempty
      ((RightDerived.Cochain.functor
            ((sheafSections (pullback X.hom Y.hom).smallEtaleTopology
                (ModuleCat.{u} (ZMod n))).obj
              (op (globalEtale (pullback X.hom Y.hom))))).obj
          ((zmodDerivedInverseImage (pullback.fst X.hom Y.hom) n).obj E ⊗ᴸ
            (zmodDerivedInverseImage (pullback.snd X.hom Y.hom) n).obj K) ≅
        ((RightDerived.Cochain.functor
              ((sheafSections X.left.smallEtaleTopology
                  (ModuleCat.{u} (ZMod n))).obj
                (op (globalEtale X.left)))).obj E ⊗ᴸ
          (RightDerived.Cochain.functor
              ((sheafSections Y.left.smallEtaleTopology
                  (ModuleCat.{u} (ZMod n))).obj
                (op (globalEtale Y.left)))).obj K)) := sorry

end

end AlgebraicGeometry.Scheme.Etale

end


/-! ## Specified model comparisons for integral Künneth

These comparisons do not use any of the three `Nonempty` Künneth statements above.
The forward maps precede their invertibility laws.  Integral coefficient change
uses the existing `etaleIntegralDerivedGammaIso` and its unit normalization.
-/

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.Kunneth

set_option backward.isDefEq.respectTransparency false in
private theorem cochainUnit_isIso_of_isKInjective
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [IsGrothendieckAbelian.{u} C]
    (F : C ⥤ D) [F.Additive]
    [Functor.HasRightDerivedFunctor (RightDerived.Cochain.toDerived F)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))]
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso ((RightDerived.Cochain.unit F).app I) := by
  letI hNative : (RightDerived.Cochain.functor F).IsRightDerivedFunctor
      (RightDerived.Cochain.unit F)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit
      (RightDerived.Cochain.toDerived F) DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
  let T := Functor.KInjectiveModel.derived.{u} F
  let α := Functor.KInjectiveModel.unit.{u} F
  let e := Functor.rightDerivedUnique (RF := T) (RF' := RightDerived.Cochain.functor F)
    (α := α) (α'₂ := RightDerived.Cochain.unit F)
    (W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
  letI : IsIso (α.app I) := Functor.RightDerived.Homotopy.modelUnit_isIso F I
  have h := NatTrans.congr_app
    (Functor.rightDerivedNatTrans_fac T (RightDerived.Cochain.functor F) α
      (RightDerived.Cochain.unit F)
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) (𝟙 _)) I
  have he : α.app I ≫ e.hom.app (DerivedCategory.Q.obj I) =
      (RightDerived.Cochain.unit F).app I := by
    simpa only [e, Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
      Iso.refl_hom, NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.id_comp] using h
  rw [← he]
  infer_instance

section GlobalSectionsComposition

-- Use the geometric pushforward's existing K-injective derivation certificate.
attribute [local instance 2000] instHasRightDerived_sheafPushforwardContinuous

variable {A B : Scheme.{u}} (f : A ⟶ B)

/-- Global sections of direct image, evaluated at the identity étale object.
The map is restriction along the specified base-change isomorphism of that object. -/
def integralPushforwardGammaIso :
    etaleModulePushforward f (ULift.{u} ℤ) ⋙ Hom.etaleModuleGamma (ULift.{u} ℤ) B ≅
      Hom.etaleModuleGamma (ULift.{u} ℤ) A :=
  NatIso.ofComponents
    (fun F => F.obj.mapIso (globalEtalePullbackIso f).op.symm)
    (by
      intro F G α
      exact (α.hom.naturality (op (globalEtalePullbackIso f).inv)).symm)

variable [HasSheafify A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasSheafify B.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ U : A.Etale,
  HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ U : B.Etale,
  HasWeakSheafify (B.smallEtaleTopology.over U) (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [HasDerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [HasDerivedCategory (ModuleCat.{u} (ULift.{u} ℤ))]

local instance : IsGrothendieckAbelian.{u}
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :=
  Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology A (ModuleCat.{u} (ULift.{u} ℤ))

local instance : IsGrothendieckAbelian.{u}
    (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :=
  Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology B (ModuleCat.{u} (ULift.{u} ℤ))

local instance : HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived (etaleModulePushforward f (ULift.{u} ℤ)))
    (HomologicalComplex.quasiIso
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) (ComplexShape.up ℤ)) :=
  Functor.KInjectiveModel.hasRightDerived.{u} (etaleModulePushforward f (ULift.{u} ℤ))

/-- The actual cochain comparison, before deriving global sections. -/
def integralGammaCochainIso :
    RightDerived.Cochain.toDerived (Hom.etaleModuleGamma (ULift.{u} ℤ) A) ≅
      (etaleModulePushforward f (ULift.{u} ℤ)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        RightDerived.Cochain.toDerived (Hom.etaleModuleGamma (ULift.{u} ℤ) B) :=
  isoWhiskerRight
      (NatIso.mapHomologicalComplex (integralPushforwardGammaIso f).symm (ComplexShape.up ℤ))
      DerivedCategory.Q ≪≫
    isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (etaleModulePushforward f (ULift.{u} ℤ) ⋙
          Hom.etaleModuleGamma (ULift.{u} ℤ) B)) (ComplexShape.up ℤ)).symm
      DerivedCategory.Q ≪≫ Functor.associator _ _ _

/-- The geometric cochain comparison followed by the two specified derivation units. -/
def integralGammaIteratedUnit :
    RightDerived.Cochain.toDerived (Hom.etaleModuleGamma (ULift.{u} ℤ) A) ⟶
      DerivedCategory.Q ⋙
        (etaleDerivedPushforward f (Λ := ULift.{u} ℤ) ⋙
          RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) B)) :=
  (integralGammaCochainIso f).hom ≫
    RightDerived.Composition.iteratedUnit
      (RightDerived.Cochain.unit (etaleModulePushforward f (ULift.{u} ℤ)))
      (RightDerived.Cochain.unit (Hom.etaleModuleGamma (ULift.{u} ℤ) B))

/-- The specified Leray comparison from cochain-derived global sections to the
existing derived direct-image model followed by derived global sections.
Its data use the right-derived universal map, without any invertibility assumption. -/
def integralGammaComparison :
    RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) A) ⟶
      etaleDerivedPushforward f (Λ := ULift.{u} ℤ) ⋙
        RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) B) :=
  (RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) A)).rightDerivedDesc
    (RightDerived.Cochain.unit (Hom.etaleModuleGamma (ULift.{u} ℤ) A))
    (HomologicalComplex.quasiIso
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) (ComplexShape.up ℤ))
    _ (integralGammaIteratedUnit f)

/-- Unit normalization fixes the comparison against the geometric map on sections. -/
theorem integralGammaComparison_unit :
    RightDerived.Cochain.unit (Hom.etaleModuleGamma (ULift.{u} ℤ) A) ≫
        whiskerLeft DerivedCategory.Q (integralGammaComparison f) =
      integralGammaIteratedUnit f :=
  Functor.rightDerived_fac _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Direct image preserves K-injectives, since its geometric left adjoint is exact;
thus the specified Leray comparison is invertible.  This law selects no data. -/
theorem integralGammaComparison_isIso : IsIso (integralGammaComparison f) := by
  let F := etaleModulePushforward f (ULift.{u} ℤ)
  let G := Hom.etaleModuleGamma (ULift.{u} ℤ) B
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{u}
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))
  have hI (I : CochainComplex
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) ℤ)
      [I.IsKInjective] :
      IsIso ((integralGammaComparison f).app (DerivedCategory.Q.obj I)) := by
    letI (P : B.Etaleᵒᵖ ⥤ ModuleCat.{u} (ULift.{u} ℤ)) :
        (smallEtalePullback f).op.HasLeftKanExtension P :=
      smallEtaleHasLeftKanExtension f P
    letI : ((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} (ULift.{u} ℤ)) B.smallEtaleTopology A.smallEtaleTopology).IsRightAdjoint :=
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (smallEtalePullback f)
        (ModuleCat.{u} (ULift.{u} ℤ)) B.smallEtaleTopology A.smallEtaleTopology).isRightAdjoint
    let adj := (smallEtalePullback f).sheafAdjunctionContinuous
      (ModuleCat.{u} (ULift.{u} ℤ)) B.smallEtaleTopology A.smallEtaleTopology
    letI : CochainComplex.IsKInjective
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
      CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I adj
        (ExactFunctor.of (Sheaf.smallEtaleInverseImage f
          (ModuleCat.{u} (ULift.{u} ℤ)))).property
    letI := cochainUnit_isIso_of_isKInjective F I
    letI := cochainUnit_isIso_of_isKInjective G
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    letI := cochainUnit_isIso_of_isKInjective
      (Hom.etaleModuleGamma (ULift.{u} ℤ) A) I
    have hi : IsIso ((integralGammaIteratedUnit f).app I) := by
      dsimp only [integralGammaIteratedUnit, NatTrans.comp_app]
      rw [RightDerived.Composition.iteratedUnit_app]
      infer_instance
    have h := NatTrans.congr_app (integralGammaComparison_unit f) I
    change (RightDerived.Cochain.unit
        (Hom.etaleModuleGamma (ULift.{u} ℤ) A)).app I ≫
      (integralGammaComparison f).app (DerivedCategory.Q.obj I) =
        (integralGammaIteratedUnit f).app I at h
    haveI : IsIso ((RightDerived.Cochain.unit
        (Hom.etaleModuleGamma (ULift.{u} ℤ) A)).app I ≫
        (integralGammaComparison f).app (DerivedCategory.Q.obj I)) := by
      rw [h]
      exact hi
    exact IsIso.of_isIso_comp_left
      ((RightDerived.Cochain.unit (Hom.etaleModuleGamma (ULift.{u} ℤ) A)).app I)
      ((integralGammaComparison f).app (DerivedCategory.Q.obj I))
  haveI (E : DerivedCategory
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :
      IsIso ((integralGammaComparison f).app E) := by
    let K := DerivedCategory.Q.objPreimage E
    let I := R.obj K
    letI : I.IsKInjective :=
      CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ K
    let e : DerivedCategory.Q.obj I ≅ E :=
      (Functor.KInjectiveModel.inputAugmentationIso
        (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) K).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso E
    letI := hI I
    haveI : IsIso ((RightDerived.Cochain.functor
        (Hom.etaleModuleGamma (ULift.{u} ℤ) A)).map e.hom ≫
        (integralGammaComparison f).app E) := by
      rw [(integralGammaComparison f).naturality e.hom]
      infer_instance
    exact IsIso.of_isIso_comp_left
      ((RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) A)).map e.hom)
      ((integralGammaComparison f).app E)
  exact NatIso.isIso_of_isIso_app _

/-- The Leray isomorphism whose forward map is the specified cochain-derived
comparison. Its inverse is the unique inverse of that map. -/
def integralGammaIso :
    RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) A) ≅
      etaleDerivedPushforward f (Λ := ULift.{u} ℤ) ⋙
        RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) B) := by
  letI := integralGammaComparison_isIso f
  exact asIso (integralGammaComparison f)

/-- The isomorphism retains the original universal comparison as its forward map. -/
@[simp]
theorem integralGammaIso_hom :
    (integralGammaIso f).hom = integralGammaComparison f := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse Leray comparison also respects the specified cochain units. -/
theorem integralGammaIso_inv_unit :
    integralGammaIteratedUnit f ≫ whiskerLeft DerivedCategory.Q (integralGammaIso f).inv =
      RightDerived.Cochain.unit (Hom.etaleModuleGamma (ULift.{u} ℤ) A) := by
  rw [← integralGammaComparison_unit f]
  change (RightDerived.Cochain.unit (Hom.etaleModuleGamma (ULift.{u} ℤ) A) ≫
    whiskerLeft DerivedCategory.Q (integralGammaIso f).hom) ≫
      whiskerLeft DerivedCategory.Q (integralGammaIso f).inv = _
  simp only [Category.assoc, ← Functor.whiskerLeft_comp, Iso.hom_inv_id,
    Functor.whiskerLeft_id', Category.comp_id]

section IntegralAbelianSections

variable [HasSheafify A.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasDerivedCategory (Sheaf A.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory AddCommGrpCat.{u}]
variable [((sheafSections A.smallEtaleTopology AddCommGrpCat.{u}).obj
  (op (globalEtale A))).Additive]

/-- The integral Leray comparison in the abelian-sheaf presentation.  Coefficient
change is the existing resolution-induced isomorphism, followed by the specified
module comparison.  No isomorphism or natural transformation is supplied by a caller. -/
def integralAbelianGammaComparison :
    (etaleIntegralDerivedEquivalence A).functor ⋙
        RightDerived.Cochain.functor
          ((sheafSections A.smallEtaleTopology AddCommGrpCat.{u}).obj (op (globalEtale A))) ⟶
      (etaleDerivedPushforward f (Λ := ULift.{u} ℤ) ⋙
        RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) B)) ⋙
          AddCommGrpCat.integerModuleEquivalence.{u}.functor.mapDerivedCategory :=
  (etaleIntegralDerivedGammaIso A).inv ≫
    whiskerRight (integralGammaComparison f)
      AddCommGrpCat.integerModuleEquivalence.{u}.functor.mapDerivedCategory

/-- Only the already specified Leray arrow is inverted in establishing this law. -/
theorem integralAbelianGammaComparison_isIso :
    IsIso (integralAbelianGammaComparison f) := by
  letI : IsIso (integralGammaComparison f) := integralGammaComparison_isIso f
  exact ((etaleIntegralDerivedGammaIso A).symm ≪≫
    isoWhiskerRight (asIso (integralGammaComparison f))
      AddCommGrpCat.integerModuleEquivalence.{u}.functor.mapDerivedCategory).isIso_hom

end IntegralAbelianSections

end GlobalSectionsComposition

section IntegralTensorModels

variable (A : Scheme.{u})
variable [HasSheafify A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [(A.smallEtaleTopology.W (A := ModuleCat.{u} (ULift.{u} ℤ))).IsMonoidal]
variable [MonoidalPreadditive (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [∀ G₁ G₂ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))),
  GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends
  (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [DerivedTensor.Bifunctor.Has
  (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [DerivedTensor.Right.Has
  (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable (K : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))))

/-- Compare the tensor model used by the sheaf-valued Künneth map with the
fixed-right tensor model.  The arrow is the existing counit-induced universal map. -/
def integralTensorComparison :
    DerivedTensor.Bifunctor.rightFunctor K ⟶ DerivedTensor.Right.functor K :=
  (DerivedTensor.Right.functor K).leftDerivedLift
    (DerivedTensor.Right.counit K)
    (HomotopyCategory.quasiIso
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) (ComplexShape.up ℤ))
    (DerivedTensor.Bifunctor.rightFunctor K) (DerivedTensor.Bifunctor.Right.counitOf K)

/-- The tensor comparison respects the actual two tensor counits. -/
theorem integralTensorComparison_counit :
    whiskerLeft DerivedCategory.Qh (integralTensorComparison A K) ≫
        DerivedTensor.Right.counit K = DerivedTensor.Bifunctor.Right.counitOf K :=
  Functor.leftDerived_fac _ _ _ _ _

/-- For integral étale module sheaves, K-flat resolutions identify the specified
two-variable and fixed-right tensor models.  No comparison is chosen from this law. -/
theorem integralTensorComparison_isIso : IsIso (integralTensorComparison A K) := sorry

variable [∀ U : A.Etale,
  HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory (ModuleCat.{u} (ULift.{u} ℤ))]

/-- Applying the actual cochain-derived global-sections functor transports the
specified tensor comparison to a comparison of the two RΓ models. -/
def integralTensorGammaComparison
    (E : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :
    (RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) A)).obj
        (DerivedTensor.Bifunctor.obj E K) ⟶
      (RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) A)).obj (E ⊗ᴸ K) :=
  (RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) A)).map
    ((integralTensorComparison A K).app E)

/-- Invertibility is inherited from the named tensor-comparison law. -/
theorem integralTensorGammaComparison_isIso
    (E : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :
    IsIso (integralTensorGammaComparison A K E) := by
  letI : IsIso (integralTensorComparison A K) := integralTensorComparison_isIso A K
  exact ((RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) A)).mapIso
    ((asIso (integralTensorComparison A K)).app E)).isIso_hom

end IntegralTensorModels

section IntegralModuleTensorModels

variable [HasDerivedCategory (ModuleCat.{u} (ULift.{u} ℤ))]
variable [MonoidalPreadditive (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ G₁ G₂ : GradedObject ℤ (ModuleCat.{u} (ULift.{u} ℤ)),
  GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (ModuleCat.{u} (ULift.{u} ℤ)),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (ModuleCat.{u} (ULift.{u} ℤ)),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (ModuleCat.{u} (ULift.{u} ℤ)),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := ModuleCat.{u} (ULift.{u} ℤ))]
variable [DerivedTensor.Bifunctor.Has (C := ModuleCat.{u} (ULift.{u} ℤ))]
variable [DerivedTensor.Right.Has (C := ModuleCat.{u} (ULift.{u} ℤ))]
variable (K : DerivedCategory (ModuleCat.{u} (ULift.{u} ℤ)))

/-- The matching tensor-model comparison on the coefficient category, used on
pairs of RΓ values.  Its forward map is specified by the two counits. -/
def integralModuleTensorComparison :
    DerivedTensor.Bifunctor.rightFunctor K ⟶ DerivedTensor.Right.functor K :=
  (DerivedTensor.Right.functor K).leftDerivedLift
    (DerivedTensor.Right.counit K)
    (HomotopyCategory.quasiIso (ModuleCat.{u} (ULift.{u} ℤ)) (ComplexShape.up ℤ))
    (DerivedTensor.Bifunctor.rightFunctor K) (DerivedTensor.Bifunctor.Right.counitOf K)

/-- The module tensor comparison has the same counit normalization. -/
theorem integralModuleTensorComparison_counit :
    whiskerLeft DerivedCategory.Qh (integralModuleTensorComparison K) ≫
        DerivedTensor.Right.counit K = DerivedTensor.Bifunctor.Right.counitOf K :=
  Functor.leftDerived_fac _ _ _ _ _

/-- K-flat integer-module resolutions make this specified comparison invertible. -/
theorem integralModuleTensorComparison_isIso :
    IsIso (integralModuleTensorComparison K) := sorry

end IntegralModuleTensorModels

/-! ## `ZMod n` model comparisons

The two Künneth statements use the same canonical derived tensor, but spell
its external (two-variable) and fixed-right models differently.  These maps
make that comparison explicit.  Their definitions use only the tensor
counits, so no invertibility assumption on `n` in the base field is present.
-/

section ZModModelComparisons

open scoped ModuleCat.MonoidalCategoryMax

variable {A : Scheme.{u}} (n : ℕ)
variable [HasSheafify A.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
variable [HasDerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [HasDerivedCategory (ModuleCat.{u} (ZMod n))]
variable [((A.smallEtaleTopology.W (A := ModuleCat.{u} (ZMod n))).IsMonoidal)]
variable [MonoidalPreadditive
  (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [∀ (K L : CochainComplex
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (curriedTensor
        (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))))
      (ComplexShape.up ℤ)]
variable [DerivedTensor.Right.Has
  (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [∀ G₁ G₂ : GradedObject ℤ
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends
  (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [DerivedTensor.Bifunctor.Has
  (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [MonoidalPreadditive (ModuleCat.{u} (ZMod n))]
variable [∀ (K L : CochainComplex (ModuleCat.{u} (ZMod n)) ℤ),
  HomologicalComplex.HasMapBifunctor K L
    (curriedTensor (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ)]
variable [DerivedTensor.Right.Has (C := ModuleCat.{u} (ZMod n))]
variable [∀ G₁ G₂ : GradedObject ℤ (ModuleCat.{u} (ZMod n)),
  GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (ModuleCat.{u} (ZMod n)),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (ModuleCat.{u} (ZMod n)),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (ModuleCat.{u} (ZMod n)),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends
  (C := ModuleCat.{u} (ZMod n))]
variable [DerivedTensor.Bifunctor.Has (C := ModuleCat.{u} (ZMod n))]

/-- The specified external-tensor source for a fixed right `ZMod n` object. -/
abbrev zmodExternalTensorSource
    (K : DerivedCategory
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))) ⥤
      DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
  DerivedTensor.Bifunctor.rightFunctor K

/-- The specified fixed-right target for a `ZMod n` tensor comparison. -/
abbrev zmodExternalTensorTarget
    (K : DerivedCategory
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))) ⥤
      DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :=
  DerivedTensor.Right.functor K

/-- The canonical external-tensor comparison, before its invertibility law. -/
def zmodExternalTensorComparison
    (K : DerivedCategory
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    zmodExternalTensorSource n K ⟶ zmodExternalTensorTarget n K :=
  (zmodExternalTensorTarget n K).leftDerivedLift
    (DerivedTensor.Right.counit K)
    (HomotopyCategory.quasiIso
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ))
    (zmodExternalTensorSource n K)
    (DerivedTensor.Bifunctor.Right.counitOf K)

/- The names below mirror the integral comparison API.  Keeping these wrappers
exposes the same source, target, and forward map to the two coefficient
theorems without introducing a second choice of comparison. -/

/-- Canonical `ZMod n` external tensor comparison (integral-API spelling). -/
abbrev zmodTensorComparison
    (K : DerivedCategory
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    DerivedTensor.Bifunctor.rightFunctor K ⟶ DerivedTensor.Right.functor K :=
  zmodExternalTensorComparison n K

/-- The external-tensor comparison has the prescribed counit normalization. -/
theorem zmodExternalTensorComparison_counit
    (K : DerivedCategory
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    whiskerLeft DerivedCategory.Qh (zmodExternalTensorComparison n K) ≫
        DerivedTensor.Right.counit K =
      DerivedTensor.Bifunctor.Right.counitOf K :=
  Functor.leftDerived_fac _ _ _ _ _

/-- Counit normalization for the integral-API spelling. -/
theorem zmodTensorComparison_counit
    (K : DerivedCategory
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    whiskerLeft DerivedCategory.Qh (zmodTensorComparison n K) ≫
        DerivedTensor.Right.counit K =
      DerivedTensor.Bifunctor.Right.counitOf K :=
  zmodExternalTensorComparison_counit n K

/-- Objectwise form of the external-tensor comparison. -/
def zmodExternalTensorObjComparison
    (E K : DerivedCategory
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    DerivedTensor.Bifunctor.obj E K ⟶ DerivedTensor.Right.obj E K :=
  (zmodExternalTensorComparison n K).app E

/-- Objectwise comparison in the orientation used by Künneth maps. -/
abbrev zmodTensorObjComparison
    (E K : DerivedCategory
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    DerivedTensor.Bifunctor.obj E K ⟶ DerivedTensor.Right.obj E K :=
  zmodExternalTensorObjComparison n E K

variable [∀ U : A.Etale,
  HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{u} (ZMod n))]
variable [((sheafSections A.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
  (op (globalEtale A))).Additive]
variable [Functor.HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((sheafSections A.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
      (op (globalEtale A))))
  (HomologicalComplex.quasiIso
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (ComplexShape.up ℤ))]

/-- Apply derived global sections to the specified external-tensor comparison. -/
def zmodTensorGammaComparison
    (E K : DerivedCategory
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) :
    (RightDerived.Cochain.functor
      ((sheafSections A.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
        (op (globalEtale A)))).obj
        (DerivedTensor.Bifunctor.obj E K) ⟶
      (RightDerived.Cochain.functor
      ((sheafSections A.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
        (op (globalEtale A)))).obj
        (DerivedTensor.Right.obj E K) :=
  (RightDerived.Cochain.functor
      ((sheafSections A.smallEtaleTopology (ModuleCat.{u} (ZMod n))).obj
        (op (globalEtale A)))).map
    (zmodTensorObjComparison n E K)

/-- The coefficient-side external-tensor comparison used for the two `RΓ`
values in the finite-type model. -/
abbrev zmodModuleTensorSource
    (K : DerivedCategory (ModuleCat.{u} (ZMod n))) :
    DerivedCategory (ModuleCat.{u} (ZMod n)) ⥤
      DerivedCategory (ModuleCat.{u} (ZMod n)) :=
  DerivedTensor.Bifunctor.rightFunctor K

abbrev zmodModuleTensorTarget
    (K : DerivedCategory (ModuleCat.{u} (ZMod n))) :
    DerivedCategory (ModuleCat.{u} (ZMod n)) ⥤
      DerivedCategory (ModuleCat.{u} (ZMod n)) :=
  DerivedTensor.Right.functor K


def zmodModuleTensorComparison
    (K : DerivedCategory (ModuleCat.{u} (ZMod n))) :
    DerivedTensor.Bifunctor.rightFunctor K ⟶ DerivedTensor.Right.functor K :=
  (DerivedTensor.Right.functor K).leftDerivedLift
    (DerivedTensor.Right.counit K)
    (HomotopyCategory.quasiIso (ModuleCat.{u} (ZMod n)) (ComplexShape.up ℤ))
    (DerivedTensor.Bifunctor.rightFunctor K)
    (DerivedTensor.Bifunctor.Right.counitOf K)

/-- Counit normalization for the coefficient-side comparison. -/
theorem zmodModuleTensorComparison_counit
    (K : DerivedCategory (ModuleCat.{u} (ZMod n))) :
    whiskerLeft DerivedCategory.Qh (zmodModuleTensorComparison n K) ≫
        DerivedTensor.Right.counit K =
      DerivedTensor.Bifunctor.Right.counitOf K :=
  Functor.leftDerived_fac _ _ _ _ _

/-- Objectwise coefficient-side comparison for the external tensor. -/
def zmodModuleTensorObjComparison
    (E K : DerivedCategory (ModuleCat.{u} (ZMod n))) :
    DerivedTensor.Bifunctor.obj E K ⟶ DerivedTensor.Right.obj E K :=
  (zmodModuleTensorComparison n K).app E


end ZModModelComparisons


end AlgebraicGeometry.Scheme.Etale.Kunneth

end

noncomputable section
namespace AlgebraicGeometry.Scheme.Etale.Kunneth


/-! ## Transport of integral tensor totalizations

The auxiliary construction below takes a specified ordinary comparison, never an
arbitrary isomorphism of derived objects. Its components are adjuncts of the
coproduct maps on the actual total complexes.
-/

namespace IntegralTensorTransport

open ComplexShape

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [MonoidalCategory C] [MonoidalCategory D]
variable [MonoidalPreadditive C] [MonoidalPreadditive D]
variable (E : C ≌ D) [E.functor.Additive]
variable (τ : tensor C ⋙ E.functor ⟶ E.functor.prod E.functor ⋙ tensor D)
variable [∀ G H : GradedObject ℤ C, GradedObject.HasTensor G H]
variable [∀ G H : GradedObject ℤ D, GradedObject.HasTensor G H]

/-- The comparison on a total degree, specified by the ordinary tensor map
and the coproduct inclusions through the actual equivalence adjunction. -/
def component (K L : CochainComplex C ℤ) (j : ℤ) :
    E.functor.obj ((HomologicalComplex.tensorObj K L).X j) ⟶
      (HomologicalComplex.tensorObj
        (E.functor.mapHomologicalComplex (up ℤ) |>.obj K)
        (E.functor.mapHomologicalComplex (up ℤ) |>.obj L)).X j :=
  (E.toAdjunction.homEquiv _ _).symm
    (HomologicalComplex.mapBifunctorDesc (fun a b hab =>
      E.toAdjunction.homEquiv _ _
        (τ.app (K.X a, L.X b) ≫ HomologicalComplex.ιTensorObj
          (E.functor.mapHomologicalComplex (up ℤ) |>.obj K)
          (E.functor.mapHomologicalComplex (up ℤ) |>.obj L) a b j hab)))

set_option backward.isDefEq.respectTransparency false in
/-- The total-degree map restricts to the original ordinary tensor comparison
on every coproduct summand. -/
@[reassoc]
theorem component_ι (K L : CochainComplex C ℤ) (a b j : ℤ) (h : a + b = j) :
    E.functor.map (HomologicalComplex.ιTensorObj K L a b j h) ≫ component E τ K L j =
      τ.app (K.X a, L.X b) ≫ HomologicalComplex.ιTensorObj
        (E.functor.mapHomologicalComplex (up ℤ) |>.obj K)
        (E.functor.mapHomologicalComplex (up ℤ) |>.obj L) a b j h := by
  simp only [component, ← Adjunction.homEquiv_naturality_left_symm,
    HomologicalComplex.ι_mapBifunctorDesc]
  exact (E.toAdjunction.homEquiv _ _).symm_apply_apply _

/-- Compatibility with both differentials and the cochain sign. -/
theorem component_comm (K L : CochainComplex C ℤ) (i j : ℤ) :
    E.functor.map ((HomologicalComplex.tensorObj K L).d i j) ≫ component E τ K L j =
      component E τ K L i ≫
        (HomologicalComplex.tensorObj
          (E.functor.mapHomologicalComplex (up ℤ) |>.obj K)
          (E.functor.mapHomologicalComplex (up ℤ) |>.obj L)).d i j := by
  sorry

/-- A cochain map with the specified summand components. -/
def complexHom (K L : CochainComplex C ℤ) :
    (E.functor.mapHomologicalComplex (up ℤ)).obj (HomologicalComplex.tensorObj K L) ⟶
      HomologicalComplex.tensorObj
        (E.functor.mapHomologicalComplex (up ℤ) |>.obj K)
        (E.functor.mapHomologicalComplex (up ℤ) |>.obj L) where
  f j := component E τ K L j
  comm' i j _ := (component_comm E τ K L i j).symm

/-- Naturality of the explicitly constructed total-complex map. -/
theorem complexHom_naturality {K K' L L' : CochainComplex C ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    (E.functor.mapHomologicalComplex (up ℤ)).map (HomologicalComplex.tensorHom f g) ≫
        complexHom E τ K' L' =
      complexHom E τ K L ≫ HomologicalComplex.tensorHom
        ((E.functor.mapHomologicalComplex (up ℤ)).map f)
        ((E.functor.mapHomologicalComplex (up ℤ)).map g) := by
  sorry

variable [∀ G H I : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor G H I]
variable [∀ G H I : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ G H I]
variable [∀ G H I J : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt G H I J]
variable [HomotopyCategory.Koszul.TensorDescends (C := C)]
variable [∀ G H I : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor G H I]
variable [∀ G H I : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ G H I]
variable [∀ G H I J : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt G H I J]
variable [HomotopyCategory.Koszul.TensorDescends (C := D)]
variable [HasDerivedCategory C] [HasDerivedCategory D]

abbrev source := tensor _ ⋙ E.functor.mapHomotopyCategory (up ℤ) ⋙ DerivedCategory.Qh
abbrev target := (E.functor.mapHomotopyCategory (up ℤ)).prod
  (E.functor.mapHomotopyCategory (up ℤ)) ⋙ tensor _ ⋙ DerivedCategory.Qh

/-- Descend the actual total-complex maps through the homotopy quotient. -/
def homotopyHom : source E ⟶ target E :=
  let qC := HomotopyCategory.quotient C (up ℤ)
  let qD := HomotopyCategory.quotient D (up ℤ)
  let F := E.functor.mapHomologicalComplex (up ℤ)
  let P := E.functor.mapHomotopyCategory (up ℤ)
  let QD := (DerivedCategory.Q : CochainComplex D ℤ ⥤ DerivedCategory D)
  let QhD := (DerivedCategory.Qh : HomotopyCategory D (up ℤ) ⥤ DerivedCategory D)
  let ε := E.functor.mapHomotopyCategoryFactors (up ℤ)
  let sourceIso : qC.prod qC ⋙ source E ≅ tensor _ ⋙ F ⋙ QD :=
    isoWhiskerRight (Functor.Monoidal.μNatIso qC) (P ⋙ QhD) ≪≫
      isoWhiskerLeft (tensor _) (isoWhiskerRight ε QhD ≪≫
        isoWhiskerLeft F (DerivedCategory.quotientCompQhIso D))
  let targetIso : qC.prod qC ⋙ target E ≅ F.prod F ⋙ tensor _ ⋙ QD :=
    isoWhiskerRight (NatIso.prod ε ε) (tensor _ ⋙ QhD) ≪≫
      isoWhiskerLeft (F.prod F) (isoWhiskerRight (Functor.Monoidal.μNatIso qD) QhD ≪≫
        isoWhiskerLeft (tensor _) (DerivedCategory.quotientCompQhIso D))
  let t : tensor _ ⋙ F ⋙ QD ⟶ F.prod F ⋙ tensor _ ⋙ QD :=
    { app K := QD.map (complexHom E τ K.1 K.2)
      naturality K L f := by
        change QD.map _ ≫ QD.map _ = QD.map _ ≫ QD.map _
        rw [← QD.map_comp, ← QD.map_comp]
        exact congrArg QD.map (complexHom_naturality E τ f.1 f.2) }
  Localization.liftNatTrans (qC.prod qC)
    ((HomologicalComplex.homotopyEquivalences C (up ℤ)).prod
      (HomologicalComplex.homotopyEquivalences C (up ℤ)))
    _ _ (source E) (target E) (sourceIso.hom ≫ t ≫ targetIso.inv)

variable [DerivedTensor.Bifunctor.Has (C := C)] [DerivedTensor.Bifunctor.Has (C := D)]

/-- Source counit, followed by the coefficient localization factor. -/
def sourceCounit : DerivedTensor.Bifunctor.localization ⋙
    (DerivedTensor.Bifunctor.functor ⋙ E.functor.mapDerivedCategory) ⟶ source E :=
  whiskerRight (DerivedTensor.Bifunctor.counit ≫ DerivedTensor.Bifunctor.sourceFunctorIso.inv)
      E.functor.mapDerivedCategory ≫
    whiskerLeft (tensor _) E.functor.mapDerivedCategoryFactorsh.hom

/-- Target counit, using the coefficient factor separately in each variable. -/
def targetCounit : DerivedTensor.Bifunctor.localization ⋙
    (E.functor.mapDerivedCategory.prod E.functor.mapDerivedCategory ⋙
      DerivedTensor.Bifunctor.functor) ⟶ target E :=
  whiskerRight (NatTrans.prod E.functor.mapDerivedCategoryFactorsh.hom
      E.functor.mapDerivedCategoryFactorsh.hom) DerivedTensor.Bifunctor.functor ≫
    whiskerLeft ((E.functor.mapHomotopyCategory (up ℤ)).prod
      (E.functor.mapHomotopyCategory (up ℤ)))
      (DerivedTensor.Bifunctor.counit ≫ DerivedTensor.Bifunctor.sourceFunctorIso.inv)

/-- An exact equivalence in each input transports the target universal property. -/
theorem target_isLeftDerived :
    (E.functor.mapDerivedCategory.prod E.functor.mapDerivedCategory ⋙
      DerivedTensor.Bifunctor.functor).IsLeftDerivedFunctor
        (targetCounit E) (DerivedTensor.Bifunctor.qis (C := C)) := by
  let P₀ := E.functor.mapHomotopyCategory (up ℤ)
  let qC := HomotopyCategory.quotient C (up ℤ)
  let qD := HomotopyCategory.quotient D (up ℤ)
  letI : P₀.EssSurj :=
    { mem_essImage := by
        intro X
        obtain ⟨K⟩ := X
        refine ⟨qC.obj ((E.mapHomologicalComplex (up ℤ)).inverse.obj K), ⟨?_⟩⟩
        exact (E.functor.mapHomotopyCategoryFactors (up ℤ)).app _ ≪≫
          qD.mapIso ((E.mapHomologicalComplex (up ℤ)).counitIso.app K) }
  letI : P₀.IsEquivalence := CategoryTheory.Functor.IsEquivalence.mk
  let P := P₀.prod P₀
  let G := E.functor.mapDerivedCategory.prod E.functor.mapDerivedCategory
  letI : P.IsEquivalence :=
    (P₀.asEquivalence.prod P₀.asEquivalence).isEquivalence_functor
  letI : G.IsEquivalence :=
    (E.mapDerivedCategory.prod E.mapDerivedCategory).isEquivalence_functor
  letI : E.functor.mapDerivedCategory.IsEquivalence := E.mapDerivedCategory.isEquivalence_functor
  let εD := DerivedTensor.Bifunctor.counit (C := D) ≫
    DerivedTensor.Bifunctor.sourceFunctorIso.inv
  have hD : (DerivedTensor.Bifunctor.functor (C := D)).IsRightKanExtension εD := by
    have h := Functor.IsLeftDerivedFunctor.isRightKanExtension
      (DerivedTensor.Bifunctor.functor (C := D)) DerivedTensor.Bifunctor.counit
      DerivedTensor.Bifunctor.qis
    exact (Functor.isRightKanExtension_iff_of_iso₂
      DerivedTensor.Bifunctor.counit εD DerivedTensor.Bifunctor.sourceFunctorIso.symm
      (Iso.refl _) (by simp [εD])).mp h
  let α := (Functor.associator P (DerivedTensor.Bifunctor.localization (C := D))
      DerivedTensor.Bifunctor.functor).hom ≫ whiskerLeft P εD
  have hpre : (DerivedTensor.Bifunctor.functor (C := D)).IsRightKanExtension α :=
    (Functor.isRightKanExtension_iff_precomp
      (DerivedTensor.Bifunctor.functor (C := D)) P εD).mp hD
  let e : DerivedTensor.Bifunctor.localization (C := C) ⋙ G ≅
      P ⋙ DerivedTensor.Bifunctor.localization (C := D) :=
    NatIso.prod E.functor.mapDerivedCategoryFactorsh E.functor.mapDerivedCategoryFactorsh
  have hpost := (Functor.isRightKanExtension_iff_postcomp₁ G e α).mp hpre
  constructor
  convert hpost using 1 <;>
    ext X <;>
    simp [targetCounit, α, εD, e, P, G, P₀]

/-- The forward comparison is the universal lift of the specified homotopy map. -/
def derivedHom : DerivedTensor.Bifunctor.functor ⋙ E.functor.mapDerivedCategory ⟶
    E.functor.mapDerivedCategory.prod E.functor.mapDerivedCategory ⋙
      DerivedTensor.Bifunctor.functor :=
  letI := target_isLeftDerived E
  Functor.leftDerivedNatTrans _ _ (sourceCounit E) (targetCounit E)
    DerivedTensor.Bifunctor.qis (homotopyHom E τ)

/-- Public counit normalization of the specified lift. -/
theorem derivedHom_counit :
    whiskerLeft DerivedTensor.Bifunctor.localization (derivedHom E τ) ≫ targetCounit E =
      sourceCounit E ≫ homotopyHom E τ := by
  letI := target_isLeftDerived E
  exact Functor.leftDerivedNatTrans_fac _ _ _ _ _ _

/-- An invertible ordinary tensor comparison remains invertible under the
exact coefficient equivalence and the two-variable universal lift. -/
theorem derivedHom_isIso [IsIso τ] : IsIso (derivedHom E τ) := by
  sorry

end IntegralTensorTransport

section IntegralSheafTensorCoefficients

variable (A : Scheme.{u})
variable [HasSheafify A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasSheafify A.smallEtaleTopology AddCommGrpCat.{u}]
variable [(A.smallEtaleTopology.W (A := ModuleCat.{u} (ULift.{u} ℤ))).IsMonoidal]
local instance : HasWeakSheafify A.smallEtaleTopology AddCommGrpCat.{u} := HasSheafify.isRightAdjoint
local instance : MonoidalCategory (Sheaf A.smallEtaleTopology AddCommGrpCat.{u}) := abelianTensorMonoidalCategory A.smallEtaleTopology
variable [MonoidalPreadditive (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [∀ G H : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))), GradedObject.HasTensor G H]
variable [MonoidalPreadditive (Sheaf A.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ G H : GradedObject ℤ (Sheaf A.smallEtaleTopology AddCommGrpCat.{u}), GradedObject.HasTensor G H]

/-- The canonical presentation of the localized module-sheaf tensor by
sheafification of its two underlying presheaves. -/
def integralModuleSheafTensorIsoSheafify
    (F G : Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :
    F ⊗ G ≅ ModuleCat.TensorProduct.Sheaf.obj A.smallEtaleTopology (ULift.{u} ℤ) F G :=
  let e : F.obj ⊗ G.obj ≅ ModuleCat.TensorProduct.Presheaf.obj F.obj G.obj :=
    NatIso.ofComponents (fun U => Iso.refl _) (by
      intro U V f
      apply ModuleCat.hom_ext
      apply _root_.TensorProduct.ext'
      intro m n
      rfl)
  ((asIso ((sheafificationAdjunction A.smallEtaleTopology
      (ModuleCat.{u} (ULift.{u} ℤ))).counit.app F)).symm ⊗ᵢ
    (asIso ((sheafificationAdjunction A.smallEtaleTopology
      (ModuleCat.{u} (ULift.{u} ℤ))).counit.app G)).symm) ≪≫
    Functor.Monoidal.μIso (presheafToSheaf A.smallEtaleTopology
      (ModuleCat.{u} (ULift.{u} ℤ))) F.obj G.obj ≪≫
    (presheafToSheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))).mapIso e

/-- Naturality after the canonical localized-tensor presentation. -/
theorem integralMonoidalOrdinaryTensorComparison_naturality
    {F F' G G' : Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))}
    (f : F ⟶ F') (g : G ⟶ G') :
    (etaleIntegralSheafEquivalence A).functor.map (f ⊗ₘ g) ≫
        (etaleIntegralSheafEquivalence A).functor.map
          (integralModuleSheafTensorIsoSheafify A F' G').hom ≫
        etaleIntegralTensorComparison A F' G' =
      ((etaleIntegralSheafEquivalence A).functor.map
          (integralModuleSheafTensorIsoSheafify A F G).hom ≫
        etaleIntegralTensorComparison A F G) ≫
        ((etaleIntegralSheafEquivalence A).functor.map f ⊗ₘ
          (etaleIntegralSheafEquivalence A).functor.map g) := by
  sorry

/-- The ordinary comparison for the actual localized monoidal tensor.
Its component explicitly retains the previously specified sheaf comparison. -/
def integralMonoidalOrdinaryTensorComparison :
    tensor _ ⋙ (etaleIntegralSheafEquivalence A).functor ⟶
      (etaleIntegralSheafEquivalence A).functor.prod
        (etaleIntegralSheafEquivalence A).functor ⋙ tensor _ where
  app FG := (etaleIntegralSheafEquivalence A).functor.map
    (integralModuleSheafTensorIsoSheafify A FG.1 FG.2).hom ≫
      etaleIntegralTensorComparison A FG.1 FG.2
  naturality FG FG' fg := by
    change (etaleIntegralSheafEquivalence A).functor.map (fg.1 ⊗ₘ fg.2) ≫ _ =
      _ ≫ ((etaleIntegralSheafEquivalence A).functor.map fg.1 ⊗ₘ
        (etaleIntegralSheafEquivalence A).functor.map fg.2)
    exact integralMonoidalOrdinaryTensorComparison_naturality A fg.1 fg.2

/-- Compatibility with the previously specified ordinary sheaf comparison. -/
theorem integralMonoidalOrdinaryTensorComparison_app
    (F G : Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :
    (integralMonoidalOrdinaryTensorComparison A).app (F, G) =
      (etaleIntegralSheafEquivalence A).functor.map
        (integralModuleSheafTensorIsoSheafify A F G).hom ≫
        (integralOrdinaryTensorComparison A).app (F, G) := rfl

/-- Invertibility of the specified ordinary monoidal coefficient map. -/
theorem integralMonoidalOrdinaryTensorComparison_isIso : IsIso (integralMonoidalOrdinaryTensorComparison A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro FG
  letI := etaleIntegralTensorComparison_isIso A FG.1 FG.2
  change IsIso ((etaleIntegralSheafEquivalence A).functor.map
    (integralModuleSheafTensorIsoSheafify A FG.1 FG.2).hom ≫
      etaleIntegralTensorComparison A FG.1 FG.2)
  infer_instance

/-- Integral coefficient exchange on actual total complexes. -/
def integralComplexTensorComparison :=
  IntegralTensorTransport.complexHom (etaleIntegralSheafEquivalence A) (integralMonoidalOrdinaryTensorComparison A)
variable [HasDerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [∀ G H I : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))), GradedObject.HasGoodTensor₁₂Tensor G H I]
variable [∀ G H I : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))), GradedObject.HasGoodTensorTensor₂₃ G H I]
variable [∀ G H I J : GradedObject ℤ (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))), GradedObject.HasTensor₄ObjExt G H I J]
variable [HomotopyCategory.Koszul.TensorDescends (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [HasDerivedCategory (Sheaf A.smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ G H I : GradedObject ℤ (Sheaf A.smallEtaleTopology AddCommGrpCat.{u}), GradedObject.HasGoodTensor₁₂Tensor G H I]
variable [∀ G H I : GradedObject ℤ (Sheaf A.smallEtaleTopology AddCommGrpCat.{u}), GradedObject.HasGoodTensorTensor₂₃ G H I]
variable [∀ G H I J : GradedObject ℤ (Sheaf A.smallEtaleTopology AddCommGrpCat.{u}), GradedObject.HasTensor₄ObjExt G H I J]
variable [HomotopyCategory.Koszul.TensorDescends (C := Sheaf A.smallEtaleTopology AddCommGrpCat.{u})]

/-- Integral coefficient exchange descended to homotopy objects. -/
def integralHomotopyTensorComparison :=
  IntegralTensorTransport.homotopyHom (etaleIntegralSheafEquivalence A) (integralMonoidalOrdinaryTensorComparison A)
variable [DerivedTensor.Bifunctor.Has (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]
variable [DerivedTensor.Bifunctor.Has (C := Sheaf A.smallEtaleTopology AddCommGrpCat.{u})]

/-- The specified two-variable derived coefficient exchange. -/
def integralDerivedTensorComparison :
    DerivedTensor.Bifunctor.functor ⋙ (etaleIntegralDerivedEquivalence A).functor ⟶
      (etaleIntegralDerivedEquivalence A).functor.prod
        (etaleIntegralDerivedEquivalence A).functor ⋙ DerivedTensor.Bifunctor.functor :=
  IntegralTensorTransport.derivedHom (etaleIntegralSheafEquivalence A) (integralMonoidalOrdinaryTensorComparison A)

/-- The two-variable counit normalization retains the ordinary coefficient map. -/
theorem integralDerivedTensorComparison_counit :
    whiskerLeft DerivedTensor.Bifunctor.localization (integralDerivedTensorComparison A) ≫
        IntegralTensorTransport.targetCounit (etaleIntegralSheafEquivalence A) =
      IntegralTensorTransport.sourceCounit (etaleIntegralSheafEquivalence A) ≫ integralHomotopyTensorComparison A :=
  IntegralTensorTransport.derivedHom_counit (etaleIntegralSheafEquivalence A) (integralMonoidalOrdinaryTensorComparison A)

/-- Invertibility is a separate property of the specified derived map. -/
theorem integralDerivedTensorComparison_isIso : IsIso (integralDerivedTensorComparison A) := by
  letI := integralMonoidalOrdinaryTensorComparison_isIso A
  exact IntegralTensorTransport.derivedHom_isIso (etaleIntegralSheafEquivalence A) (integralMonoidalOrdinaryTensorComparison A)

variable [DerivedTensor.Right.Has (C := Sheaf A.smallEtaleTopology AddCommGrpCat.{u})]

/-- Connect the coefficient exchange to the abelian fixed-right tensor. -/
def integralAbelianTensorComparison (K L : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :
    (etaleIntegralSheafEquivalence A).functor.mapDerivedCategory.obj (DerivedTensor.Bifunctor.obj K L) ⟶
      DerivedTensor.Right.obj ((etaleIntegralSheafEquivalence A).functor.mapDerivedCategory.obj K)
        ((etaleIntegralSheafEquivalence A).functor.mapDerivedCategory.obj L) :=
  (integralDerivedTensorComparison A).app (K, L) ≫
    (DerivedTensor.Bifunctor.Right.toFixedRight
      ((etaleIntegralSheafEquivalence A).functor.mapDerivedCategory.obj L)).app
        ((etaleIntegralSheafEquivalence A).functor.mapDerivedCategory.obj K)

variable [DerivedTensor.Right.Has (C := Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]

/-- The matching fixed-right coefficient exchange in both presentations.
Only the specified existing model comparison is inverted. -/
def integralFixedRightCoefficientComparison (K L : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :
    (etaleIntegralSheafEquivalence A).functor.mapDerivedCategory.obj (DerivedTensor.Right.obj K L) ⟶
      DerivedTensor.Right.obj ((etaleIntegralSheafEquivalence A).functor.mapDerivedCategory.obj K)
        ((etaleIntegralSheafEquivalence A).functor.mapDerivedCategory.obj L) :=
  letI := integralTensorComparison_isIso A L
  (etaleIntegralSheafEquivalence A).functor.mapDerivedCategory.map (inv ((integralTensorComparison A L).app K)) ≫
    integralAbelianTensorComparison A K L

/-- Compatibility with the pre-existing specified module tensor model comparison. -/
theorem integralFixedRightCoefficientComparison_fac (K L : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :
    (etaleIntegralSheafEquivalence A).functor.mapDerivedCategory.map ((integralTensorComparison A L).app K) ≫
        integralFixedRightCoefficientComparison A K L =
      integralAbelianTensorComparison A K L := by
  letI := integralTensorComparison_isIso A L
  simp [ integralFixedRightCoefficientComparison, ← Functor.map_comp, ← Category.assoc ]

variable [∀ U : A.Etale,
  HasWeakSheafify (A.smallEtaleTopology.over U) (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory AddCommGrpCat.{u}]
variable [((sheafSections A.smallEtaleTopology AddCommGrpCat.{u}).obj
  (op (globalEtale A))).Additive]

/-- Apply RΓ to the actual coefficient tensor bridge, using the existing
specified coefficient/global-sections comparison at its source. -/
def integralTensorCoefficientGammaComparison
    (K L : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :=
  (etaleIntegralDerivedGammaIso A).hom.app (DerivedTensor.Bifunctor.obj K L) ≫
    (RightDerived.Cochain.functor
      ((sheafSections A.smallEtaleTopology AddCommGrpCat.{u}).obj (op (globalEtale A)))).map
      (integralAbelianTensorComparison A K L)

/-- The same Γ bridge on the original fixed-right module model. -/
def integralFixedRightCoefficientGammaComparison
    (K L : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :=
  (etaleIntegralDerivedGammaIso A).hom.app (DerivedTensor.Right.obj K L) ≫
    (RightDerived.Cochain.functor
      ((sheafSections A.smallEtaleTopology AddCommGrpCat.{u}).obj (op (globalEtale A)))).map
      (integralFixedRightCoefficientComparison A K L)

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the Γ coefficient bridge with the existing module tensor
comparison, normalized by the existing Γ coefficient isomorphism. -/
theorem integralTensorCoefficientGammaComparison_fac
    (K L : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :
    AddCommGrpCat.integerModuleEquivalence.{u}.functor.mapDerivedCategory.map
        (integralTensorGammaComparison A L K) ≫
      integralFixedRightCoefficientGammaComparison A K L =
        integralTensorCoefficientGammaComparison A K L := by
  let G := RightDerived.Cochain.functor
    ((sheafSections A.smallEtaleTopology AddCommGrpCat.{u}).obj (op (globalEtale A)))
  have h := (etaleIntegralDerivedGammaIso A).hom.naturality
    ((integralTensorComparison A L).app K)
  have h' : AddCommGrpCat.integerModuleEquivalence.functor.mapDerivedCategory.map
        (integralTensorGammaComparison A L K) ≫
      (etaleIntegralDerivedGammaIso A).hom.app (DerivedTensor.Right.obj K L) =
    (etaleIntegralDerivedGammaIso A).hom.app (DerivedTensor.Bifunctor.obj K L) ≫
      G.map ((etaleIntegralSheafEquivalence A).functor.mapDerivedCategory.map
        ((integralTensorComparison A L).app K)) := h
  change _ ≫ (_ ≫ _) = _ ≫ _
  rw [← Category.assoc, h', Category.assoc, ← G.map_comp,
    integralFixedRightCoefficientComparison_fac]

variable {B : Scheme.{u}} (f : A ⟶ B)
variable [HasSheafify B.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ U : B.Etale,
  HasWeakSheafify (B.smallEtaleTopology.over U) (ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))]

local instance : IsGrothendieckAbelian.{u}
    (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :=
  Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology A (ModuleCat.{u} (ULift.{u} ℤ))

local instance : IsGrothendieckAbelian.{u}
    (Sheaf B.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) :=
  Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology B (ModuleCat.{u} (ULift.{u} ℤ))

local instance : HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived (etaleModulePushforward f (ULift.{u} ℤ)))
    (HomologicalComplex.quasiIso
      (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ))) (ComplexShape.up ℤ)) :=
  Functor.KInjectiveModel.hasRightDerived.{u} (etaleModulePushforward f (ULift.{u} ℤ))

/-- The already specified geometric Γ comparison respects the tensor-model
morphism used at the source of the coefficient/global-sections bridge. -/
theorem integralTensorGammaComparison_leray
    (K L : DerivedCategory (Sheaf A.smallEtaleTopology (ModuleCat.{u} (ULift.{u} ℤ)))) :
    integralTensorGammaComparison A L K ≫
        (integralGammaComparison f).app (DerivedTensor.Right.obj K L) =
      (integralGammaComparison f).app (DerivedTensor.Bifunctor.obj K L) ≫
        (RightDerived.Cochain.functor (etaleModulePushforward f (ULift.{u} ℤ)) ⋙
          RightDerived.Cochain.functor (Hom.etaleModuleGamma (ULift.{u} ℤ) B)).map
            ((integralTensorComparison A L).app K) :=
  (integralGammaComparison f).naturality ((integralTensorComparison A L).app K)

end IntegralSheafTensorCoefficients

section IntegralModuleTensorCoefficients

variable [MonoidalPreadditive (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ G H : GradedObject ℤ (ModuleCat.{u} (ULift.{u} ℤ)), GradedObject.HasTensor G H]
variable [MonoidalPreadditive (AddCommGrpCat.{u})]
variable [∀ G H : GradedObject ℤ (AddCommGrpCat.{u}), GradedObject.HasTensor G H]

/-- The coefficient tensor map with the actual monoidal bifunctors. -/
def integralMonoidalOrdinaryModuleTensorComparison :
    tensor (ModuleCat.{u} (ULift.{u} ℤ)) ⋙ AddCommGrpCat.integerModuleEquivalence.{u}.functor ⟶
      AddCommGrpCat.integerModuleEquivalence.{u}.functor.prod
        AddCommGrpCat.integerModuleEquivalence.{u}.functor ⋙ tensor AddCommGrpCat.{u} where
  app MN := AddCommGrpCat.integerTensorComparison MN.1 MN.2
  naturality MN MN' fg := by
    change AddCommGrpCat.integerModuleEquivalence.functor.map (fg.1 ⊗ₘ fg.2) ≫ _ =
      _ ≫ (AddCommGrpCat.integerModuleEquivalence.functor.map fg.1 ⊗ₘ
        AddCommGrpCat.integerModuleEquivalence.functor.map fg.2)
    exact AddCommGrpCat.integerTensorComparison_naturality fg.1 fg.2

/-- Compatibility with the previously specified ordinary coefficient comparison. -/
theorem integralMonoidalOrdinaryModuleTensorComparison_app
    (M N : ModuleCat.{u} (ULift.{u} ℤ)) :
    integralMonoidalOrdinaryModuleTensorComparison.app (M, N) =
      integralOrdinaryModuleTensorComparison.app (M, N) := rfl

/-- Invertibility of the specified ordinary monoidal coefficient map. -/
theorem integralModuleMonoidalOrdinaryTensorComparison_isIso : IsIso (integralMonoidalOrdinaryModuleTensorComparison) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro FG
  exact AddCommGrpCat.integerTensorComparison_isIso FG.1 FG.2

/-- Integral coefficient exchange on actual total complexes. -/
def integralModuleComplexTensorComparison :=
  IntegralTensorTransport.complexHom (AddCommGrpCat.integerModuleEquivalence.{u}) (integralMonoidalOrdinaryModuleTensorComparison)
variable [HasDerivedCategory (ModuleCat.{u} (ULift.{u} ℤ))]
variable [∀ G H I : GradedObject ℤ (ModuleCat.{u} (ULift.{u} ℤ)), GradedObject.HasGoodTensor₁₂Tensor G H I]
variable [∀ G H I : GradedObject ℤ (ModuleCat.{u} (ULift.{u} ℤ)), GradedObject.HasGoodTensorTensor₂₃ G H I]
variable [∀ G H I J : GradedObject ℤ (ModuleCat.{u} (ULift.{u} ℤ)), GradedObject.HasTensor₄ObjExt G H I J]
variable [HomotopyCategory.Koszul.TensorDescends (C := ModuleCat.{u} (ULift.{u} ℤ))]
variable [HasDerivedCategory (AddCommGrpCat.{u})]
variable [∀ G H I : GradedObject ℤ (AddCommGrpCat.{u}), GradedObject.HasGoodTensor₁₂Tensor G H I]
variable [∀ G H I : GradedObject ℤ (AddCommGrpCat.{u}), GradedObject.HasGoodTensorTensor₂₃ G H I]
variable [∀ G H I J : GradedObject ℤ (AddCommGrpCat.{u}), GradedObject.HasTensor₄ObjExt G H I J]
variable [HomotopyCategory.Koszul.TensorDescends (C := AddCommGrpCat.{u})]

/-- Integral coefficient exchange descended to homotopy objects. -/
def integralModuleHomotopyTensorComparison :=
  IntegralTensorTransport.homotopyHom (AddCommGrpCat.integerModuleEquivalence.{u}) (integralMonoidalOrdinaryModuleTensorComparison)
variable [DerivedTensor.Bifunctor.Has (C := ModuleCat.{u} (ULift.{u} ℤ))]
variable [DerivedTensor.Bifunctor.Has (C := AddCommGrpCat.{u})]

/-- The specified two-variable derived coefficient exchange. -/
def integralModuleDerivedTensorComparison :=
  IntegralTensorTransport.derivedHom (AddCommGrpCat.integerModuleEquivalence.{u}) (integralMonoidalOrdinaryModuleTensorComparison)

/-- The two-variable counit normalization retains the ordinary coefficient map. -/
theorem integralModuleDerivedTensorComparison_counit :
    whiskerLeft DerivedTensor.Bifunctor.localization (integralModuleDerivedTensorComparison) ≫
        IntegralTensorTransport.targetCounit (AddCommGrpCat.integerModuleEquivalence.{u}) =
      IntegralTensorTransport.sourceCounit (AddCommGrpCat.integerModuleEquivalence.{u}) ≫ integralModuleHomotopyTensorComparison :=
  IntegralTensorTransport.derivedHom_counit (AddCommGrpCat.integerModuleEquivalence.{u}) (integralMonoidalOrdinaryModuleTensorComparison)

/-- Invertibility is a separate property of the specified derived map. -/
theorem integralModuleDerivedTensorComparison_isIso : IsIso (integralModuleDerivedTensorComparison) := by
  letI := integralModuleMonoidalOrdinaryTensorComparison_isIso
  exact IntegralTensorTransport.derivedHom_isIso (AddCommGrpCat.integerModuleEquivalence.{u}) (integralMonoidalOrdinaryModuleTensorComparison)

variable [DerivedTensor.Right.Has (C := AddCommGrpCat.{u})]

/-- Connect the coefficient exchange to the abelian fixed-right tensor. -/
def integralModuleAbelianTensorComparison (K L : DerivedCategory (ModuleCat.{u} (ULift.{u} ℤ))) :
    (AddCommGrpCat.integerModuleEquivalence.{u}).functor.mapDerivedCategory.obj (DerivedTensor.Bifunctor.obj K L) ⟶
      DerivedTensor.Right.obj ((AddCommGrpCat.integerModuleEquivalence.{u}).functor.mapDerivedCategory.obj K)
        ((AddCommGrpCat.integerModuleEquivalence.{u}).functor.mapDerivedCategory.obj L) :=
  (integralModuleDerivedTensorComparison).app (K, L) ≫
    (DerivedTensor.Bifunctor.Right.toFixedRight
      ((AddCommGrpCat.integerModuleEquivalence.{u}).functor.mapDerivedCategory.obj L)).app
        ((AddCommGrpCat.integerModuleEquivalence.{u}).functor.mapDerivedCategory.obj K)

variable [DerivedTensor.Right.Has (C := ModuleCat.{u} (ULift.{u} ℤ))]

/-- The matching fixed-right coefficient exchange in both presentations.
Only the specified existing model comparison is inverted. -/
def integralModuleFixedRightCoefficientComparison (K L : DerivedCategory (ModuleCat.{u} (ULift.{u} ℤ))) :
    (AddCommGrpCat.integerModuleEquivalence.{u}).functor.mapDerivedCategory.obj (DerivedTensor.Right.obj K L) ⟶
      DerivedTensor.Right.obj ((AddCommGrpCat.integerModuleEquivalence.{u}).functor.mapDerivedCategory.obj K)
        ((AddCommGrpCat.integerModuleEquivalence.{u}).functor.mapDerivedCategory.obj L) :=
  letI := integralModuleTensorComparison_isIso L
  (AddCommGrpCat.integerModuleEquivalence.{u}).functor.mapDerivedCategory.map (inv ((integralModuleTensorComparison L).app K)) ≫
    integralModuleAbelianTensorComparison K L

/-- Compatibility with the pre-existing specified module tensor model comparison. -/
theorem integralModuleFixedRightCoefficientComparison_fac (K L : DerivedCategory (ModuleCat.{u} (ULift.{u} ℤ))) :
    (AddCommGrpCat.integerModuleEquivalence.{u}).functor.mapDerivedCategory.map ((integralModuleTensorComparison L).app K) ≫
        integralModuleFixedRightCoefficientComparison K L =
      integralModuleAbelianTensorComparison K L := by
  letI := integralModuleTensorComparison_isIso L
  simp [ integralModuleFixedRightCoefficientComparison, ← Functor.map_comp, ← Category.assoc ]

end IntegralModuleTensorCoefficients

end AlgebraicGeometry.Scheme.Etale.Kunneth
end
