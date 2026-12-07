module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tensor products with locally constant cohomology

This leaf owns the tensor-closure statement for bounded-above derived sheaves whose cohomology
objects are finite-type locally constant modules.  The cohomology-in predicate is the canonical
derived-category owner. The tensor object is the canonical total left-derived tensor bifunctor,
independent of any monoidal structure on the derived category.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf.LocallyConstant.FiniteType.Cohomology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Λ : Type w} [CommRing Λ]
variable [HasWeakSheafify J (ModuleCat.{w} Λ)]
variable [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{w} Λ)]
variable [((J.W : MorphismProperty (Cᵒᵖ ⥤ ModuleCat.{w} Λ))).IsMonoidal]
variable [hAbelian : Abelian (Sheaf J (ModuleCat.{w} Λ))]

variable [CategoryWithHomology (Sheaf J (ModuleCat.{w} Λ))]
variable [HasDerivedCategory (Sheaf J (ModuleCat.{w} Λ))]
-- Match the additive structure used by the generic derived-tensor owner explicitly.
variable [hMonoidalPreadditive : @MonoidalPreadditive (Sheaf J (ModuleCat.{w} Λ)) _
  hAbelian.toPreadditive inferInstance]
variable [∀ G₁ G₂ : GradedObject ℤ (Sheaf J (ModuleCat.{w} Λ)),
  GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf J (ModuleCat.{w} Λ)),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf J (ModuleCat.{w} Λ)),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf J (ModuleCat.{w} Λ)),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [@HomotopyCategory.Koszul.TensorDescends (Sheaf J (ModuleCat.{w} Λ)) _
  hAbelian.toPreadditive (@Abelian.hasZeroObject _ _ hAbelian) inferInstance
  hMonoidalPreadditive inferInstance inferInstance inferInstance inferInstance]
variable [DerivedCategory.DerivedTensor.Bifunctor.Has (C := Sheaf J (ModuleCat.{w} Λ))]

/-- Lemma 21.53.4 (094H), with explicit upper bounds: finite-type locally constant cohomology is
preserved by the derived tensor product of two bounded-above derived sheaves. -/
@[stacks 094H "tensor closure of finite-type locally constant cohomology"]
theorem tensor_of_isLE [IsNoetherianRing Λ]
    {a b : ℤ}
    {K L : DerivedCategory (Sheaf J (ModuleCat.{w} Λ))}
    (hK : DerivedCategory.cohomologyIn
      (finiteTypeLocallyConstantModule J Λ) K)
    (hKboundedAbove : K.IsLE a)
    (hL : DerivedCategory.cohomologyIn
      (finiteTypeLocallyConstantModule J Λ) L)
    (hLboundedAbove : L.IsLE b) :
    DerivedCategory.cohomologyIn
      (finiteTypeLocallyConstantModule J Λ) (DerivedCategory.DerivedTensor.Bifunctor.obj K L) := sorry

/-- The source-facing bounded-above form of Lemma 21.53.4 (094H). -/
@[stacks 094H]
theorem tensor [IsNoetherianRing Λ]
    {K L : DerivedCategory (Sheaf J (ModuleCat.{w} Λ))}
    (hK : DerivedCategory.cohomologyIn
      (finiteTypeLocallyConstantModule J Λ) K)
    (hKboundedAbove : (t.minus : ObjectProperty (DerivedCategory (Sheaf J (ModuleCat.{w} Λ)))) K)
    (hL : DerivedCategory.cohomologyIn
      (finiteTypeLocallyConstantModule J Λ) L)
    (hLboundedAbove : (t.minus : ObjectProperty (DerivedCategory (Sheaf J (ModuleCat.{w} Λ)))) L) :
    DerivedCategory.cohomologyIn
      (finiteTypeLocallyConstantModule J Λ) (DerivedCategory.DerivedTensor.Bifunctor.obj K L) := by
  obtain ⟨a, ha⟩ := hKboundedAbove
  obtain ⟨b, hb⟩ := hLboundedAbove
  exact tensor_of_isLE hK ha hL hb

end CategoryTheory.Sheaf.LocallyConstant.FiniteType.Cohomology

end
