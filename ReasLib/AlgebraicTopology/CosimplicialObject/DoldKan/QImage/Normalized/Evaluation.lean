module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Evaluation of the canonical normalized image quotient

The default evaluation uses the same actual source image inclusion as the default quotient:
degree zero is unchanged, and positive degrees are its cokernels. The historical evaluation of
the cochain `QInfty` cokernel remains under `transported`.

@stack 019I
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.transported

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [HasImages (ChainComplex Aᵒᵖ ℕ)] [HasCokernels (CochainComplex A ℕ)]
variable (U : CosimplicialObject A) (n : ℕ)
variable [HasCokernel ((degenerate.ι U).f n)]
variable [PreservesColimit (parallelPair (degenerate.ι U) 0)
  (HomologicalComplex.eval A (ComplexShape.up ℕ) n)]

/-- Evaluation of the canonical normalized quotient is the cokernel of the evaluated degenerate
inclusion. -/
@[stacks 019I "degreewise canonical normalized cokernel comparison"]
noncomputable def evalCokernelIso :
    (obj U).X n ≅ cokernel ((degenerate.ι U).f n) :=
  PreservesCokernel.iso (HomologicalComplex.eval A (ComplexShape.up ℕ) n)
    (degenerate.ι U)

namespace evalCokernelIso

/-- The evaluated normalized quotient map followed by the comparison is the component cokernel
projection. -/
@[reassoc, stacks 019I "forward degreewise normalized quotient coordinate"]
theorem π_f_comp_hom :
    (π U).f n ≫ (evalCokernelIso U n).hom = cokernel.π ((degenerate.ι U).f n) := sorry

/-- The component cokernel projection followed by the inverse comparison is the evaluated
normalized quotient map. -/
@[reassoc, stacks 019I "inverse degreewise normalized quotient coordinate"]
theorem π_comp_inv :
    cokernel.π ((degenerate.ι U).f n) ≫ (evalCokernelIso U n).inv = (π U).f n := sorry

end evalCokernelIso

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.transported

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized

open scoped Simplicial

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [HasFiniteCoproducts A] [HasImages A] [HasCokernels A] [HasEqualizers A]

/-- The evaluation object of the default source quotient, using the same image inclusion. -/
def evalObject (U : CosimplicialObject A) : ℕ → A := sourceNormalized.obj U

/-- Evaluation is definitionally the object of the actual source owner. -/
def evalIso (U : CosimplicialObject A) (n : ℕ) : (obj U).X n ≅ evalObject U n := Iso.refl _

def evalZeroIso (U : CosimplicialObject A) : (obj U).X 0 ≅ U.obj ⦋0⦌ := Iso.refl _

def evalCokernelIso (U : CosimplicialObject A) (n : ℕ) :
    (obj U).X (n + 1) ≅ cokernel (sourceDegenerate.ι U n) := Iso.refl _

@[reassoc (attr := simp)] theorem π_f_comp_evalIso_hom (U : CosimplicialObject A) (n : ℕ) :
    (π U).f n ≫ (evalIso U n).hom = sourceNormalized.π U n := Category.comp_id _

@[reassoc (attr := simp)] theorem π_f_zero (U : CosimplicialObject A) :
    (π U).f 0 ≫ (evalZeroIso U).hom = 𝟙 _ := Category.comp_id _

@[reassoc (attr := simp)] theorem evalCokernelIso.π_f_comp_hom
    (U : CosimplicialObject A) (n : ℕ) :
    (π U).f (n + 1) ≫ (evalCokernelIso U n).hom = cokernel.π (sourceDegenerate.ι U n) :=
  Category.comp_id _

@[reassoc (attr := simp)] theorem evalCokernelIso.π_comp_inv
    (U : CosimplicialObject A) (n : ℕ) :
    cokernel.π (sourceDegenerate.ι U n) ≫ (evalCokernelIso U n).inv = (π U).f (n + 1) :=
  Category.comp_id _

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized
