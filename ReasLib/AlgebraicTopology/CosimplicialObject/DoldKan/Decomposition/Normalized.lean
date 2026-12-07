module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Quotient
public import ReasLib.Algebra.Homology.HomologicalComplex.Biproduct
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 019I

# Source-facing normalized--degenerate decomposition

This leaf owns the source-facing splitting of the alternating coface complex into the explicit
degenerate and normalized cochain complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A]

section Data

variable [Preadditive A] [HasZeroObject Aᵒᵖ] [HasBinaryCoproducts Aᵒᵖ] [HasImages Aᵒᵖ]
  [HasCokernels (CochainComplex A ℕ)] [HasBinaryBiproducts A]

namespace normalizedCochainComplex

/-- The natural comparison from the degenerate--normalized biproduct to the alternating coface
complex. -/
@[stacks 019I "normalized-degenerate comparison"]
def decomposition.toAlternating :
    (degenerateCochainComplex.functor (A := A)) ⊞ normalizedCochainComplex.functor (A := A) ⟶
      alternatingCofaceMapComplex A :=
  biprod.desc degenerateCochainComplex.ι.natTrans ι.natTrans

/-- The natural projection from the alternating coface complex to the degenerate--normalized
biproduct. -/
@[stacks 019I "normalized-degenerate projection"]
def decomposition.fromAlternating :
    alternatingCofaceMapComplex A ⟶
      (degenerateCochainComplex.functor (A := A)) ⊞ normalizedCochainComplex.functor (A := A) :=
  biprod.lift degenerateCochainComplex.ρ.natTrans π.natTrans

/-- The degenerate coordinate of the source-facing comparison. -/
@[reassoc, stacks 019I "degenerate coordinate of the normalized-degenerate comparison"]
theorem decomposition.toAlternating.inl_app (U : CosimplicialObject A) :
    ((biprod.inl : degenerateCochainComplex.functor (A := A) ⟶
        (degenerateCochainComplex.functor (A := A)) ⊞ normalizedCochainComplex.functor (A := A)).app U) ≫
      (decomposition.toAlternating (A := A)).app U = degenerateCochainComplex.ι U := by
  change ((biprod.inl ≫ biprod.desc degenerateCochainComplex.ι.natTrans
    ι.natTrans).app U) = degenerateCochainComplex.ι U
  rw [biprod.inl_desc]
  rfl

/-- The normalized coordinate of the source-facing comparison. -/
@[reassoc, stacks 019I "normalized coordinate of the normalized-degenerate comparison"]
theorem decomposition.toAlternating.inr_app (U : CosimplicialObject A) :
    ((biprod.inr : normalizedCochainComplex.functor (A := A) ⟶
        (degenerateCochainComplex.functor (A := A)) ⊞ normalizedCochainComplex.functor (A := A)).app U) ≫
      (decomposition.toAlternating (A := A)).app U = ι U := by
  change ((biprod.inr ≫ biprod.desc degenerateCochainComplex.ι.natTrans
    ι.natTrans).app U) = ι U
  rw [biprod.inr_desc]
  rfl

/-- The degenerate coordinate of the source-facing projection. -/
@[reassoc, stacks 019I "degenerate coordinate of the normalized-degenerate projection"]
theorem decomposition.fromAlternating.app_fst (U : CosimplicialObject A) :
    (decomposition.fromAlternating (A := A)).app U ≫
      ((biprod.fst :
        (degenerateCochainComplex.functor (A := A)) ⊞ normalizedCochainComplex.functor (A := A) ⟶
          degenerateCochainComplex.functor (A := A)).app U) = degenerateCochainComplex.ρ U := by
  change ((biprod.lift degenerateCochainComplex.ρ.natTrans π.natTrans ≫
    biprod.fst).app U) = degenerateCochainComplex.ρ U
  rw [biprod.lift_fst]
  rfl

/-- The normalized coordinate of the source-facing projection. -/
@[reassoc, stacks 019I "normalized coordinate of the normalized-degenerate projection"]
theorem decomposition.fromAlternating.app_snd (U : CosimplicialObject A) :
    (decomposition.fromAlternating (A := A)).app U ≫
      ((biprod.snd :
        (degenerateCochainComplex.functor (A := A)) ⊞ normalizedCochainComplex.functor (A := A) ⟶
          normalizedCochainComplex.functor (A := A)).app U) = π U := by
  change ((biprod.lift degenerateCochainComplex.ρ.natTrans π.natTrans ≫
    biprod.snd).app U) = π U
  rw [biprod.lift_snd]
  rfl

/- The degenerate projection annihilates the normalized inclusion. -/
@[reassoc, stacks 019I "degenerate projection annihilates normalized cochains"]
theorem inclusion_comp_degenerateProjection (U : CosimplicialObject A) :
    ι U ≫ degenerateCochainComplex.ρ U = 0 := by
  apply (cancel_epi (π U)).1
  rw [← Category.assoc]
  rw [π_comp_ι]
  simp only [complement, Preadditive.sub_comp, Category.id_comp, Category.assoc,
    degenerateCochainComplex.ι_comp_ρ, Category.comp_id, sub_self, comp_zero]

/- The degenerate and normalized projectors sum to the identity. -/
@[stacks 019I "degenerate-normalized projector decomposition"]
theorem projector_sum (U : CosimplicialObject A) :
    degenerateCochainComplex.ρ U ≫ degenerateCochainComplex.ι U + π U ≫ ι U = 𝟙 _ := by
  rw [π_comp_ι]
  simp [complement, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- The source-facing comparison followed by projection is the identity. -/
@[stacks 019I "normalized-degenerate comparison inverse law"]
theorem decomposition.to_comp_from :
    decomposition.toAlternating (A := A) ≫ decomposition.fromAlternating (A := A) = 𝟙 _ := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  all_goals
    simp only [decomposition.toAlternating, decomposition.fromAlternating,
      biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc,
      biprod.lift_fst, biprod.lift_snd, Category.id_comp,
      biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd]
    apply NatTrans.ext
    funext U
  · exact degenerateCochainComplex.ι_comp_ρ U
  · exact degenerate_ι_comp_π U
  · exact inclusion_comp_degenerateProjection U
  · exact ι_comp_π U

/-- The source-facing projection followed by comparison is the identity. -/
@[stacks 019I "normalized-degenerate comparison inverse law"]
theorem decomposition.from_comp_to :
    decomposition.fromAlternating (A := A) ≫ decomposition.toAlternating (A := A) = 𝟙 _ := by
  rw [decomposition.fromAlternating, decomposition.toAlternating, biprod.lift_desc]
  apply NatTrans.ext
  funext U
  exact projector_sum U

/-- The alternating coface complex splits into source-facing degenerate and normalized cochain
summands. -/
@[stacks 019I "normalized-degenerate decomposition"]
def decomposition :
    (degenerateCochainComplex.functor (A := A)) ⊞ normalizedCochainComplex.functor (A := A) ≅
      alternatingCofaceMapComplex A where
  hom := decomposition.toAlternating (A := A)
  inv := decomposition.fromAlternating (A := A)
  hom_inv_id := decomposition.to_comp_from (A := A)
  inv_hom_id := decomposition.from_comp_to (A := A)

/-- The forward map of the source-facing decomposition. -/
@[simp, stacks 019I "normalized-degenerate decomposition forward map"]
theorem decomposition.hom_eq :
    (decomposition (A := A)).hom = decomposition.toAlternating (A := A) := rfl

/-- The inverse map of the source-facing decomposition. -/
@[simp, stacks 019I "normalized-degenerate decomposition inverse map"]
theorem decomposition.inv_eq :
    (decomposition (A := A)).inv = decomposition.fromAlternating (A := A) := rfl

/-- The source-oriented splitting of the alternating coface complex. -/
@[stacks 019I "source-oriented normalized-degenerate splitting"]
def splitting : alternatingCofaceMapComplex A ≅
    (degenerateCochainComplex.functor (A := A)) ⊞ normalizedCochainComplex.functor (A := A) :=
  (decomposition (A := A)).symm

/-- The forward map of the source-oriented splitting. -/
@[simp, stacks 019I "normalized-degenerate splitting forward map"]
theorem splitting.hom_eq :
    (splitting (A := A)).hom = decomposition.fromAlternating (A := A) := rfl

/-- The inverse map of the source-oriented splitting. -/
@[simp, stacks 019I "normalized-degenerate splitting inverse map"]
theorem splitting.inv_eq :
    (splitting (A := A)).inv = decomposition.toAlternating (A := A) := rfl

end normalizedCochainComplex

end Data

section QuasiIso

variable [Abelian A]

namespace normalizedCochainComplex

namespace π

set_option backward.isDefEq.respectTransparency false in
/-- The normalized projection is a quasi-isomorphism in an Abelian target. -/
@[stacks 019I "normalized cochain quasi-isomorphism"]
instance quasiIso (U : CosimplicialObject A) : QuasiIso (π U) := by
  let e := DoldKan.alternatingCoface.opposite.appIso U
  let F := HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)
  have hQ : degenerateCochainComplex.ρ U ≫ degenerateCochainComplex.ι U =
      e.hom ≫ F.map (QInfty : (alternatingFaceMapComplex Aᵒᵖ).obj U.op ⟶ _).op ≫
        e.inv := by
    dsimp only [degenerateCochainComplex.ρ, degenerateCochainComplex.ι,
      degenerateCochainComplex.opposite.ρ, degenerateCochainComplex.opposite.ι]
    rw [Category.assoc, ← Category.assoc (F.map (degenerateComplex.ι U.op).op),
      ← F.map_comp, ← op_comp, degenerateComplex.π_comp_ι]
  have hP : π U ≫ ι U =
      e.hom ≫ F.map (PInfty : (alternatingFaceMapComplex Aᵒᵖ).obj U.op ⟶ _).op ≫
        e.inv := by
    rw [π_comp_ι, complement, hQ]
    rw [QInfty, op_sub, op_id, F.map_sub]
    erw [F.map_id]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp]
    erw [Category.id_comp, e.hom_inv_id]
    exact sub_sub_cancel _ _
  let hEquiv : HomotopyEquiv ((alternatingCofaceMapComplex A).obj U)
      (normalizedCochainComplex U) :=
    { hom := π U
      inv := ι U
      homotopyHomInvId := by
        rw [hP]
        simpa only [op_id, Functor.map_id, Category.id_comp, Category.assoc,
          e.hom_inv_id, F] using
          (((homotopyPInftyToId U.op).unop.compLeft e.hom).compRight e.inv)
      homotopyInvHomId := Homotopy.ofEq (ι_comp_π U) }
  exact hEquiv.quasiIso_hom

end π

end normalizedCochainComplex

end QuasiIso

end CategoryTheory.CosimplicialObject
