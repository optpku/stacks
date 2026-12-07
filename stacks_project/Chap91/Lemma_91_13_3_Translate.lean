module

public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Translate

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.NaiveCotangent
open HomologicalComplex DerivedCategory
open Opposite TrivSqZeroExt
open scoped DerivedExt SheafOfModules.RingedSite
open scoped CategoryTheory.Sheaf.FreeAlgebra

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.FirstOrderThickening
namespace Solution

attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory
attribute [local instance] HasDerivedCategory.standard

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O_B' O_B O : Sheaf J CommRingCat.{w}}
variable {π : O_B' ⟶ O_B} [Sheaf.IsLocallySurjective π]
variable {hπ : KernelIdeal.IsSquareZero π}
variable {fSharp : O_B ⟶ O}
variable {G : SheafOfModules (ringSheaf J O)}
variable {c :
    hπ.targetModule (KernelIdeal.quotientComparison_isIso π) ⟶
      (restrictionAlong fSharp).obj G}

section Of

variable (E : Sheaf J (Type w))
variable (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk fSharp))
variable (δ : (Presentation.ofGenerators E α).X (-1) ⟶ G)
variable [IsLocallySurjective (FreeAlgebra.evaluation (Under.mk fSharp) E α).right]

/-- Invert the specified coefficient inclusion. -/
def translateKernelIso (sol : Solution π hπ fSharp G c) :
    (translateProj_squareZero E α δ sol).targetModule
      (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
        (translateProj E α δ sol) _ (instIsLocallySurjective_translateProj E α δ sol)) ≅ G :=
  translateKernelIsoOf E α δ sol (translateKernelInclusion_isIso E α δ sol)

/-- Choice-free construction from an explicit conormal representative. -/
def translateOf (sol : Solution π hπ fSharp G c) :
    Solution π hπ fSharp G c :=
  translateOfWith E α δ sol (translateKernelInclusion_isIso E α δ sol)

theorem translateOf_spec (sol : Solution π hπ fSharp G c) :
    (translateOf E α δ sol).middle = translateSheaf E α δ sol ∧
      (translateOf E α δ sol).proj = translateProj E α δ sol ∧
        (translateOf E α δ sol).structureMap = translateStructureMap E α δ sol := by
  exact translateOfWith_spec E α δ sol (translateKernelInclusion_isIso E α δ sol)

end Of

/-- Pushout translation using the canonical presentation supplied by the owner. -/
def translate
    (ξ : Ext⁽(1 : ℤ)⁾((DerivedCategory.Q).obj (NaiveCotangent.obj O_B (Under.mk fSharp)),
      (DerivedCategory.Q).obj ((CochainComplex.singleFunctor _ 0).obj G)))
    (sol : Solution π hπ fSharp G c) :
    Solution π hπ fSharp G c :=
  translateWith (translationDataOf (π := π) (hπ := hπ) (c := c) ξ) sol

/-- The chapter facade forwards translation data to the canonical owner. -/
theorem translate_spec
    (ξ : Ext⁽(1 : ℤ)⁾((DerivedCategory.Q).obj (NaiveCotangent.obj O_B (Under.mk fSharp)),
      (DerivedCategory.Q).obj ((CochainComplex.singleFunctor _ 0).obj G)))
    (sol : Solution π hπ fSharp G c) :
    translate ξ sol =
      translateWith (translationDataOf (π := π) (hπ := hπ) (c := c) ξ) sol := rfl

end Solution
end SheafOfModules.RingedSite.FirstOrderThickening
