module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.GradedModule
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact

/-!
# Preadditive graded module categories

The additive structure is transported from degreewise maps in the ambient module category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

section


variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {𝒪 : Sheaf J CommRingCat.{w}}

namespace DifferentialGradedAlgebra.GradedModule

/-- The zero graded-module morphism is computed degreewise. -/
instance instZeroHom {𝒜 : DGA(𝒪)} (M N : GradedModule 𝒜) : Zero (Hom M N) where
  zero :=
    { hom := fun _ ↦ 0
      comm := by
        intro n m
        simp only [MonoidalPreadditive.zero_whiskerRight, CategoryTheory.Limits.comp_zero,
          CategoryTheory.Limits.zero_comp] }

/-- Addition of graded-module morphisms is computed degreewise. -/
instance instAddHom {𝒜 : DGA(𝒪)} (M N : GradedModule 𝒜) : Add (Hom M N) where
  add f g :=
    { hom := fun n ↦ f.hom n + g.hom n
      comm := by
        intro n m
        simp only [Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight,
          Preadditive.add_comp, f.comm, g.comm] }

/-- Negation of graded-module morphisms is computed degreewise. -/
instance instNegHom {𝒜 : DGA(𝒪)} (M N : GradedModule 𝒜) : Neg (Hom M N) where
  neg f :=
    { hom := fun n ↦ -f.hom n
      comm := by
        intro n m
        have h : (-f.hom n) ▷ 𝒜.toComplex.X m = -(f.hom n ▷ 𝒜.toComplex.X m) :=
          (tensorRight (𝒜.toComplex.X m)).map_neg
        simp only [Preadditive.comp_neg, h, Preadditive.neg_comp, f.comm] }

/-- Subtraction of graded-module morphisms is computed degreewise. -/
instance instSubHom {𝒜 : DGA(𝒪)} (M N : GradedModule 𝒜) : Sub (Hom M N) where
  sub f g :=
    { hom := fun n ↦ f.hom n - g.hom n
      comm := by
        intro n m
        have h : (f.hom n - g.hom n) ▷ 𝒜.toComplex.X m =
            (f.hom n ▷ 𝒜.toComplex.X m) - (g.hom n ▷ 𝒜.toComplex.X m) :=
          (tensorRight (𝒜.toComplex.X m)).map_sub
        simp only [Preadditive.comp_sub, h, Preadditive.sub_comp, f.comm, g.comm] }

/-- Natural-number scalar multiplication of graded-module morphisms is computed degreewise. -/
instance instSMulNatHom {𝒜 : DGA(𝒪)} (M N : GradedModule 𝒜) : SMul ℕ (Hom M N) where
  smul k f :=
    { hom := fun n ↦ k • f.hom n
      comm := by
        intro n m
        have h : (k • f.hom n) ▷ 𝒜.toComplex.X m = k • (f.hom n ▷ 𝒜.toComplex.X m) :=
          (tensorRight (𝒜.toComplex.X m)).map_nsmul
        simp only [Preadditive.comp_nsmul, h, Preadditive.nsmul_comp, f.comm] }

/-- Integer scalar multiplication of graded-module morphisms is computed degreewise. -/
instance instSMulIntHom {𝒜 : DGA(𝒪)} (M N : GradedModule 𝒜) : SMul ℤ (Hom M N) where
  smul k f :=
    { hom := fun n ↦ k • f.hom n
      comm := by
        intro n m
        have h : (k • f.hom n) ▷ 𝒜.toComplex.X m = k • (f.hom n ▷ 𝒜.toComplex.X m) :=
          (tensorRight (𝒜.toComplex.X m)).map_zsmul
        simp only [Preadditive.comp_zsmul, h, Preadditive.zsmul_comp, f.comm] }

/-- A sum of graded-module morphisms is computed degreewise. -/
@[simp]
theorem add_hom {𝒜 : DGA(𝒪)} {M N : GradedModule 𝒜} (f g : Hom M N) (n : ℤ) :
    (f + g).hom n = f.hom n + g.hom n := rfl

/-- The zero graded-module morphism is computed degreewise. -/
@[simp]
theorem zero_hom {𝒜 : DGA(𝒪)} (M N : GradedModule 𝒜) (n : ℤ) :
    (0 : Hom M N).hom n = 0 := rfl

/-- Negation of a graded-module morphism is computed degreewise. -/
@[simp]
theorem neg_hom {𝒜 : DGA(𝒪)} {M N : GradedModule 𝒜} (f : Hom M N) (n : ℤ) :
    (-f).hom n = -f.hom n := rfl

/-- Subtraction of graded-module morphisms is computed degreewise. -/
@[simp]
theorem sub_hom {𝒜 : DGA(𝒪)} {M N : GradedModule 𝒜}
    (f g : Hom M N) (n : ℤ) :
    (f - g).hom n = f.hom n - g.hom n := rfl

/-- Natural scalar multiplication of graded-module morphisms is computed degreewise. -/
@[simp]
theorem nsmul_hom {𝒜 : DGA(𝒪)} {M N : GradedModule 𝒜}
    (k : ℕ) (f : Hom M N) (n : ℤ) :
    (k • f).hom n = k • f.hom n := rfl

/-- Integer scalar multiplication of graded-module morphisms is computed degreewise. -/
@[simp]
theorem zsmul_hom {𝒜 : DGA(𝒪)} {M N : GradedModule 𝒜}
    (k : ℤ) (f : Hom M N) (n : ℤ) :
    (k • f).hom n = k • f.hom n := rfl

/-- Graded-module morphisms form an additive commutative group. -/
instance instAddCommGroupHom {𝒜 : DGA(𝒪)} (M N : GradedModule 𝒜) :
    AddCommGroup (Hom M N) :=
  Function.Injective.addCommGroup
    (fun f : Hom M N ↦ f.hom)
    hom_injective
    rfl
    (fun _ _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- Graded modules over a fixed differential graded algebra form a preadditive category. -/
instance instPreadditive (𝒜 : DGA(𝒪)) : Preadditive (GradedModule 𝒜) where
  homGroup M N := instAddCommGroupHom M N
  add_comp := by
    intro X Y Z f g h
    apply hom_injective
    funext n
    change (f.hom n + g.hom n) ≫ h.hom n = f.hom n ≫ h.hom n + g.hom n ≫ h.hom n
    exact Preadditive.add_comp _ _ _ (f.hom n) (g.hom n) (h.hom n)
  comp_add := by
    intro X Y Z f g h
    apply hom_injective
    funext n
    change f.hom n ≫ (g.hom n + h.hom n) = f.hom n ≫ g.hom n + f.hom n ≫ h.hom n
    exact Preadditive.comp_add _ _ _ (f.hom n) (g.hom n) (h.hom n)

end DifferentialGradedAlgebra.GradedModule

end


end SheafOfModules.RingedSite
