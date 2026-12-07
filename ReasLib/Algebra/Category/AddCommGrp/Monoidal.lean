module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Monoidal.Preadditive

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe w

namespace AddCommGrpCat

/-- Modules over the universe-lifted integers are equivalent to additive commutative groups. -/
def integerModuleEquivalence : ModuleCat.{w} (ULift.{w} ℤ) ≌ AddCommGrpCat.{w} :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (ULift.ringEquiv : ULift.{w} ℤ ≃+* ℤ).symm).trans
      (forget₂ (ModuleCat.{w} ℤ) AddCommGrpCat.{w}).asEquivalence

/-- The integer tensor product on additive commutative groups, transported from modules. -/
instance tensorMonoidalCategory : MonoidalCategory AddCommGrpCat.{w} :=
  CategoryTheory.Monoidal.transport integerModuleEquivalence

/-- Integer tensor product is additive in each variable. -/
instance tensorMonoidalPreadditive : MonoidalPreadditive AddCommGrpCat.{w} :=
  sorry

/-- The tensor product of additive groups is the underlying additive group of module tensor. -/
def tensorObjIso (A B : AddCommGrpCat.{w}) :
    A ⊗ B ≅ integerModuleEquivalence.functor.obj
      (integerModuleEquivalence.inverse.obj A ⊗ integerModuleEquivalence.inverse.obj B) :=
  Iso.refl _

/-- The unit of integer tensor product is the additive group of universe-lifted integers. -/
def tensorUnitIsoInteger : 𝟙_ AddCommGrpCat.{w} ≅ AddCommGrpCat.of (ULift.{w} ℤ) :=
  Iso.refl _

/-- The specified integral coefficient comparison, directed from module tensor
 to the transported tensor of the underlying groups. -/
def integerTensorIso (M N : ModuleCat.{w} (ULift.{w} ℤ)) :
    integerModuleEquivalence.functor.obj (M ⊗ N) ≅
      integerModuleEquivalence.functor.obj M ⊗ integerModuleEquivalence.functor.obj N :=
  integerModuleEquivalence.functor.mapIso
    (integerModuleEquivalence.unitIso.app M ⊗ᵢ integerModuleEquivalence.unitIso.app N)

/-- Forward map of the specified coefficient comparison. -/
abbrev integerTensorComparison (M N : ModuleCat.{w} (ULift.{w} ℤ)) :=
  (integerTensorIso M N).hom

/-- Normalization on pure tensors, with the transported module actions exposed. -/
theorem integerTensorComparison_tmul (M N : ModuleCat.{w} (ULift.{w} ℤ))
    (m : M) (n : N) :
    (integerTensorComparison M N).hom (_root_.TensorProduct.tmul (ULift.{w} ℤ) m n) =
      _root_.TensorProduct.tmul (ULift.{w} ℤ)
        ((integerModuleEquivalence.unitIso.app M).hom m)
        ((integerModuleEquivalence.unitIso.app N).hom n) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality in both coefficient modules. -/
theorem integerTensorComparison_naturality
    {M M' N N' : ModuleCat.{w} (ULift.{w} ℤ)} (f : M ⟶ M') (g : N ⟶ N') :
    integerModuleEquivalence.functor.map (f ⊗ₘ g) ≫ integerTensorComparison M' N' =
      integerTensorComparison M N ≫
        (integerModuleEquivalence.functor.map f ⊗ₘ integerModuleEquivalence.functor.map g) := by
  change integerModuleEquivalence.functor.map (f ⊗ₘ g) ≫
      integerModuleEquivalence.functor.map
        ((integerModuleEquivalence.unitIso.app M').hom ⊗ₘ
          (integerModuleEquivalence.unitIso.app N').hom) =
    integerModuleEquivalence.functor.map
        ((integerModuleEquivalence.unitIso.app M).hom ⊗ₘ
          (integerModuleEquivalence.unitIso.app N).hom) ≫
      integerModuleEquivalence.functor.map
        (integerModuleEquivalence.inverse.map (integerModuleEquivalence.functor.map f) ⊗ₘ
          integerModuleEquivalence.inverse.map (integerModuleEquivalence.functor.map g))
  rw [← Functor.map_comp, ← Functor.map_comp,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  congr 1
  exact congrArg₂ (fun a b => a ⊗ₘ b)
    (integerModuleEquivalence.unitIso.hom.naturality f)
    (integerModuleEquivalence.unitIso.hom.naturality g)

/-- The equivalence unit fixes the comparison without any choice of an isomorphism. -/
theorem integerTensorComparison_unit (M N : ModuleCat.{w} (ULift.{w} ℤ)) :
    integerTensorComparison M N = integerModuleEquivalence.functor.map
      ((integerModuleEquivalence.unitIso.app M).hom ⊗ₘ
        (integerModuleEquivalence.unitIso.app N).hom) := rfl

/-- Invertibility uses the explicit inverses of the equivalence units. -/
theorem integerTensorComparison_isIso (M N : ModuleCat.{w} (ULift.{w} ℤ)) :
    IsIso (integerTensorComparison M N) := by
  unfold integerTensorComparison
  infer_instance

end AddCommGrpCat
