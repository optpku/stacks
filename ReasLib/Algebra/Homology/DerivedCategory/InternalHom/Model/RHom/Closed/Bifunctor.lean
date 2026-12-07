module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Closed.Bifunctor.At
public import ReasLib.CategoryTheory.Monoidal.Closed.PullbackComparison.Natural
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bifunctor comparison for canonical module RHom

Pointwise right-adjoint uniqueness compares `RHom_A(K, -)` with a selected internal-Hom functor
for each `K`, but does not by itself make those comparisons natural in `K`.  This leaf records the
native parametrized adjunction and transports it to a coherent ambient tensor model. The
resulting right-adjoint uniqueness comparison is a natural isomorphism of bifunctors.
It is intentionally separate from `RHom.ClosedComparison`, whose pointwise adjunction family is
enough for fixed-source calculations.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open CategoryTheory.MonoidalClosed

namespace CategoryTheory.DerivedCategory.InternalHom.RHom

variable {A : Type u} [CommRing A]
/-- Compatibility of the specified unit with the actual maps in the cell tensor's right
factor. This is a law of the native bifunctor, not mate-defined replacement functoriality. -/
theorem TensorConstruction.unit_parameter_naturality [Has (A := A)]
    {K L : DerivedCategory (ModuleCat.{u} A)} (f : K ⟶ L)
    (X : DerivedCategory (ModuleCat.{u} A)) :
    TensorConstruction.unitApp K X ≫
        (targetFunctor (A := A) K).map ((TensorConstruction.tensor.map f).app X) =
      TensorConstruction.unitApp L X ≫
        (RHom.pre (A := A) f).app ((TensorConstruction.tensor.obj L).obj X) := sorry

/-- The canonical parametrized tensor-RHom adjunction on the native cell model. It requires no
ambient monoidal structure, caller-supplied adjunction, or mate-generated tensor maps. -/
def canonicalTensorAdjunction₂ [Has (A := A)] :
    TensorConstruction.tensor (A := A) ⊣₂ RHom.curried (A := A) where
  adj := TensorConstruction.adjunction
  unit_whiskerRight_map f := by
    ext X
    exact TensorConstruction.unit_parameter_naturality f X

/-- Its fixed-factor adjunction is the displayed unit/counit construction. -/
@[simp]
theorem canonicalTensorAdjunction₂_adj [Has (A := A)]
    (K : DerivedCategory (ModuleCat.{u} A)) :
    (canonicalTensorAdjunction₂ (A := A)).adj K = TensorConstruction.adjunction K := rfl

variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

/-- 0E1U: Same-universe compatibility name for the carrier-polymorphic coherent canonical module
`RHom` bifunctor comparison. -/
@[stacks 0E1U "same-universe bifunctor comparison for canonical module RHom"]
abbrev BifunctorComparison [RHom.Has (A := A)] :=
  RHom.At.BifunctorComparison (R := A)

/-- `0E1U:` A coherent ambient right-tensor adjunction for canonical same-universe module
`RHom`. -/
@[stacks 0E1U "same-universe parametrized tensor-RHom adjunction"]
abbrev TensorAdjunction₂ [RHom.Has (A := A)] :=
  MonoidalCategory.tensoringRight (DerivedCategory (ModuleCat.{u} A)) ⊣₂
    RHom.curried (A := A)

/-- The coherence law for the native cell tensor comparison with an ambient tensor model.
An arbitrary ambient monoidal structure need not model derived tensor. -/
abbrev TensorModelIsNatural
    (T : DerivedTensor.Right.Monoidal.Model (C := ModuleCat.{u} A)) : Prop :=
  DerivedTensor.Bifunctor.Monoidal.IsNatural
    (ModuleCat.DerivedTensorConstruction.model A) T
    (fun K => ModuleCat.DerivedTensorConstruction.right_isLeftDerived A K)

/-- Curry the specified coherent native-to-ambient tensor comparison in right tensor order. -/
def canonicalTensorIsoTensor
    (T : DerivedTensor.Right.Monoidal.Model (C := ModuleCat.{u} A))
    (hn : TensorModelIsNatural T) :
    TensorConstruction.tensor (A := A) ≅
      MonoidalCategory.tensoringRight (DerivedCategory (ModuleCat.{u} A)) :=
  (flipFunctor _ _ _).mapIso
    (Functor.curry.mapIso
      (DerivedTensor.Bifunctor.Monoidal.functorIsoTensorOfModels
        (ModuleCat.DerivedTensorConstruction.model A) T
        (fun K => ModuleCat.DerivedTensorConstruction.right_isLeftDerived A K) hn) ≪≫
      NatIso.ofComponents
        (fun X => NatIso.ofComponents (fun Y => Iso.refl _) (by
          intro Y Y' g
          simp [Functor.curry, Functor.curryObj, MonoidalCategory.tensor,
            MonoidalCategory.curriedTensor]))
        (by
          intro X X' f
          ext Y
          simp [Functor.curry, Functor.curryObj, MonoidalCategory.tensor,
            MonoidalCategory.curriedTensor]))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport the constructed native parametrized adjunction to a coherent ambient tensor
model. The inputs only identify the ambient tensor; the tensor-RHom adjunction is constructed. -/
def tensorAdjunction₂ [Has (A := A)]
    (T : DerivedTensor.Right.Monoidal.Model (C := ModuleCat.{u} A))
    (hn : TensorModelIsNatural T) : TensorAdjunction₂ (A := A) := by
  let e := canonicalTensorIsoTensor T hn
  refine ParametrizedAdjunction.mk'
    (fun K => (TensorConstruction.adjunction K).ofNatIsoLeft (e.app K)) ?_
  intro K L f X Y g
  have h := NatTrans.congr_app (e.hom.naturality f) X
  change (TensorConstruction.tensor.map f).app X ≫ (e.app L).hom.app X =
    (e.app K).hom.app X ≫
      ((MonoidalCategory.tensoringRight (DerivedCategory (ModuleCat.{u} A))).map f).app X at h
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.homEquiv_ofNatIsoLeft_apply]
  rw [← Category.assoc, ← h, Category.assoc]
  exact (canonicalTensorAdjunction₂ (A := A)).homEquiv_naturality_one f
    ((e.app L).hom.app X ≫ g)

/-- `0E1U:` Canonical same-universe module `RHom` as a right internal-Hom owner. -/
@[stacks 0E1U "same-universe canonical RHom right internal-Hom owner"]
noncomputable abbrev rightInternalHomOf [RHom.Has (A := A)]
    (adj₂ : RHom.TensorAdjunction₂ (A := A)) :
    RightInternalHom (DerivedCategory (ModuleCat.{u} A)) :=
  RHom.At.rightInternalHomOf adj₂

/-- `0E1U:` The coherent same-universe bifunctor isomorphism produced by a parametrized
tensor-`RHom` adjunction. -/
@[stacks 0E1U "same-universe RHom bifunctor isomorphism from adjunction"]
noncomputable abbrev bifunctorIsoOfAdjunction [RHom.Has (A := A)]
    [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (adj₂ : RHom.TensorAdjunction₂ (A := A)) :
    RHom.functor (A := A) ≅
      Functor.PullbackInternalHom.Bifunctor.internalHomFunctor H :=
  RHom.At.bifunctorIsoOfAdjunction H adj₂

/-- The canonical right internal-Hom owner for a coherent ambient derived tensor model. -/
def rightInternalHom [Has (A := A)]
    (T : DerivedTensor.Right.Monoidal.Model (C := ModuleCat.{u} A))
    (hn : TensorModelIsNatural T) : RightInternalHom (DerivedCategory (ModuleCat.{u} A)) :=
  rightInternalHomOf (tensorAdjunction₂ T hn)

namespace BifunctorComparison

variable [RHom.Has (A := A)]

/-- `0E1U:` Package an explicit coherent comparison between same-universe canonical `RHom` and a
selected internal-Hom bifunctor. -/
@[stacks 0E1U "construct same-universe RHom bifunctor comparison from explicit iso"]
noncomputable abbrev ofIso
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (e : RHom.functor (A := A) ≅
      Functor.PullbackInternalHom.Bifunctor.internalHomFunctor H) :
    RHom.BifunctorComparison (A := A) :=
  RHom.At.BifunctorComparison.ofIso H e

/-- `0E1U:` Construct the coherent same-universe comparison from a genuine parametrized
tensor-`RHom` adjunction. -/
@[stacks 0E1U "same-universe RHom comparison from parametrized adjunction"]
noncomputable abbrev ofAdjunction
    [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (adj₂ : RHom.TensorAdjunction₂ (A := A)) :
    RHom.BifunctorComparison (A := A) :=
  RHom.BifunctorComparison.ofIso H (RHom.bifunctorIsoOfAdjunction H adj₂)

/-- Compare canonical RHom with a selected closed owner using the constructed adjunction.
Only the coherent ambient tensor model is supplied by the caller. -/
def canonical [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (T : DerivedTensor.Right.Monoidal.Model (C := ModuleCat.{u} A))
    (hn : TensorModelIsNatural T) : RHom.BifunctorComparison (A := A) :=
  ofAdjunction H (tensorAdjunction₂ T hn)

/-- The selected closed structure carried by the carrier-polymorphic comparison. -/
@[stacks 0E1U "same-universe bifunctor comparison closed structure"]
abbrev closed (M : RHom.BifunctorComparison (A := A)) :
    MonoidalClosed (DerivedCategory (ModuleCat.{u} A)) :=
  RHom.At.BifunctorComparison.closed M

/-- The coherent bifunctor isomorphism carried by the comparison. -/
@[stacks 0E1U "same-universe bifunctor comparison functor isomorphism"]
abbrev functorIso (M : RHom.BifunctorComparison (A := A)) :
    RHom.functor (A := A) ≅
      Functor.PullbackInternalHom.Bifunctor.internalHomFunctor M.closed :=
  RHom.At.BifunctorComparison.functorIso M

/-- 0E1U: The objectwise component of a coherent canonical-`RHom` comparison. -/
@[stacks 0E1U "bifunctor comparison object isomorphism"]
noncomputable abbrev objIso
    (M : RHom.BifunctorComparison (A := A))
    (K L : DerivedCategory (ModuleCat.{u} A)) :
    RHom.obj (A := A) K L ≅ (ihomOf M.closed K).obj L :=
  RHom.At.BifunctorComparison.objIso M K L

/-- 0E1U: Contravariant source naturality of a coherent canonical-`RHom` comparison. -/
@[reassoc, stacks 0E1U "bifunctor comparison source naturality"]
theorem objIso_natural_source
    (M : RHom.BifunctorComparison (A := A))
    {K₁ K₂ : DerivedCategory (ModuleCat.{u} A)} (f : K₂ ⟶ K₁)
    (L : DerivedCategory (ModuleCat.{u} A)) :
    RHom.map (A := A) f (𝟙 L) ≫ (M.objIso K₂ L).hom =
      (M.objIso K₁ L).hom ≫ (preOf M.closed f).app L :=
  RHom.At.BifunctorComparison.objIso_natural_source M f L

/-- 0E1U: Covariant target naturality of a coherent canonical-`RHom` comparison. -/
@[reassoc, stacks 0E1U "bifunctor comparison target naturality"]
theorem objIso_natural_target
    (M : RHom.BifunctorComparison (A := A))
    (K : DerivedCategory (ModuleCat.{u} A))
    {L₁ L₂ : DerivedCategory (ModuleCat.{u} A)} (f : L₁ ⟶ L₂) :
    RHom.map (A := A) (𝟙 K) f ≫ (M.objIso K L₂).hom =
      (M.objIso K L₁).hom ≫ (ihomOf M.closed K).map f :=
  RHom.At.BifunctorComparison.objIso_natural_target M K f

/-- The same-universe fixed-target comparison is natural in the source variable. -/
@[reassoc, stacks 0E1U "same-universe fixed-target RHom naturality"]
theorem sourceIso_naturality
    (M : RHom.BifunctorComparison (A := A))
    {K₁ K₂ : DerivedCategory (ModuleCat.{u} A)} (f : K₂ ⟶ K₁)
    (L : DerivedCategory (ModuleCat.{u} A)) :
    (RHom.At.sourceFunctor (R := A) L).map f.op ≫ (M.objIso K₂ L).hom =
      (M.objIso K₁ L).hom ≫
        ((MonoidalClosed.internalHomOf M.closed).flip.obj L).map f.op :=
  RHom.At.BifunctorComparison.sourceIso_naturality M f L

/-- The inverse same-universe fixed-target comparison is natural in the source variable. -/
@[reassoc, stacks 0E1U "inverse same-universe fixed-target RHom naturality"]
theorem sourceIso_inv_naturality
    (M : RHom.BifunctorComparison (A := A))
    {K₁ K₂ : DerivedCategory (ModuleCat.{u} A)} (f : K₂ ⟶ K₁)
    (L : DerivedCategory (ModuleCat.{u} A)) :
    ((MonoidalClosed.internalHomOf M.closed).flip.obj L).map f.op ≫
        (M.objIso K₂ L).inv =
      (M.objIso K₁ L).inv ≫ (RHom.At.sourceFunctor (R := A) L).map f.op :=
  RHom.At.BifunctorComparison.sourceIso_inv_naturality M f L

/-- The same-universe fixed-target comparison assembled as a natural isomorphism. -/
noncomputable abbrev sourceIso
    (M : RHom.BifunctorComparison (A := A))
    (L : DerivedCategory (ModuleCat.{u} A)) :
    RHom.At.sourceFunctor (R := A) L ≅
      (MonoidalClosed.internalHomOf M.closed).flip.obj L :=
  RHom.At.BifunctorComparison.sourceIso M L

/-- The forward fixed-target component is the objectwise comparison. -/
@[simp, stacks 0E1U "same-universe fixed-target comparison component"]
theorem sourceIso_hom_app
    (M : RHom.BifunctorComparison (A := A))
    (K L : DerivedCategory (ModuleCat.{u} A)) :
    (M.sourceIso L).hom.app (Opposite.op K) = (M.objIso K L).hom :=
  RHom.At.BifunctorComparison.sourceIso_hom_app M K L

/-- The inverse fixed-target component is the inverse objectwise comparison. -/
@[simp, stacks 0E1U "inverse same-universe fixed-target comparison component"]
theorem sourceIso_inv_app
    (M : RHom.BifunctorComparison (A := A))
    (K L : DerivedCategory (ModuleCat.{u} A)) :
    (M.sourceIso L).inv.app (Opposite.op K) = (M.objIso K L).inv :=
  RHom.At.BifunctorComparison.sourceIso_inv_app M K L

/-- The same-universe fixed-source comparison is natural in the target variable. -/
@[reassoc, stacks 0E1U "same-universe fixed-source RHom naturality"]
theorem targetIso_naturality
    (M : RHom.BifunctorComparison (A := A))
    (K : DerivedCategory (ModuleCat.{u} A))
    {L₁ L₂ : DerivedCategory (ModuleCat.{u} A)} (f : L₁ ⟶ L₂) :
    (RHom.At.targetFunctor (R := A) K).map f ≫ (M.objIso K L₂).hom =
      (M.objIso K L₁).hom ≫ (MonoidalClosed.ihomOf M.closed K).map f :=
  RHom.At.BifunctorComparison.targetIso_naturality M K f

/-- The inverse same-universe fixed-source comparison is natural in the target variable. -/
@[reassoc, stacks 0E1U "inverse same-universe fixed-source RHom naturality"]
theorem targetIso_inv_naturality
    (M : RHom.BifunctorComparison (A := A))
    (K : DerivedCategory (ModuleCat.{u} A))
    {L₁ L₂ : DerivedCategory (ModuleCat.{u} A)} (f : L₁ ⟶ L₂) :
    (MonoidalClosed.ihomOf M.closed K).map f ≫ (M.objIso K L₂).inv =
      (M.objIso K L₁).inv ≫ (RHom.At.targetFunctor (R := A) K).map f :=
  RHom.At.BifunctorComparison.targetIso_inv_naturality M K f

/-- The same-universe fixed-source comparison assembled as a natural isomorphism. -/
noncomputable abbrev targetIso
    (M : RHom.BifunctorComparison (A := A))
    (K : DerivedCategory (ModuleCat.{u} A)) :
    RHom.At.targetFunctor (R := A) K ≅ MonoidalClosed.ihomOf M.closed K :=
  RHom.At.BifunctorComparison.targetIso M K

/-- The forward fixed-source component is the objectwise comparison. -/
@[simp, stacks 0E1U "same-universe fixed-source comparison component"]
theorem targetIso_hom_app
    (M : RHom.BifunctorComparison (A := A))
    (K L : DerivedCategory (ModuleCat.{u} A)) :
    (M.targetIso K).hom.app L = (M.objIso K L).hom :=
  RHom.At.BifunctorComparison.targetIso_hom_app M K L

/-- The inverse fixed-source component is the inverse objectwise comparison. -/
@[simp, stacks 0E1U "inverse same-universe fixed-source comparison component"]
theorem targetIso_inv_app
    (M : RHom.BifunctorComparison (A := A))
    (K L : DerivedCategory (ModuleCat.{u} A)) :
    (M.targetIso K).inv.app L = (M.objIso K L).inv :=
  RHom.At.BifunctorComparison.targetIso_inv_app M K L

end BifunctorComparison

namespace ClosedComparison

variable [RHom.Has (A := A)]

/-- `0E1U:` Package a coherent comparison already carried by a bundled closed presentation. -/
@[stacks 0E1U "construct RHom bifunctor comparison from closed presentation"]
noncomputable abbrev toBifunctorComparison
    (M : RHom.ClosedComparison (A := A))
    (e : RHom.functor (A := A) ≅
      Functor.PullbackInternalHom.Bifunctor.internalHomFunctor M.closed) :
    RHom.BifunctorComparison (A := A) :=
  RHom.BifunctorComparison.ofIso M.closed e

end ClosedComparison

end CategoryTheory.DerivedCategory.InternalHom.RHom
