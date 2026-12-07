module

public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat.Relative
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative K-flat homological complexes

This file exposes cochain-complex and homotopy-category specializations of the shape-general
notion in `HomologicalComplex.KFlat.Relative`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u₁ v₁ u₂ v₂ u₃ v₃

namespace CochainComplex

variable {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} D]
  [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [Preadditive D]

/-- Relative K-flatness of a cochain complex for a bifunctor. -/
abbrev IsKFlatFor (K : CochainComplex C₂ ℤ) (F : C₁ ⥤ C₂ ⥤ D)
    [F.PreservesZeroMorphisms] [∀ X : C₁, (F.obj X).PreservesZeroMorphisms] : Prop :=
  HomologicalComplex.IsKFlatFor K F (ComplexShape.up ℤ) (ComplexShape.up ℤ)

/-- An acyclic input remains acyclic after totalized application of a bifunctor to a cochain
complex that is K-flat for that bifunctor. -/
lemma IsKFlatFor.acyclic_mapBifunctor {K : CochainComplex C₂ ℤ}
    {F : C₁ ⥤ C₂ ⥤ D} [F.PreservesZeroMorphisms]
    [∀ X : C₁, (F.obj X).PreservesZeroMorphisms] (hK : K.IsKFlatFor F)
    {M : CochainComplex C₁ ℤ}
    [HomologicalComplex.HasMapBifunctor M K F (ComplexShape.up ℤ)]
    (hM : M.Acyclic) :
    (HomologicalComplex.mapBifunctor M K F (ComplexShape.up ℤ)).Acyclic := hK hM

/-- Relative K-flatness of a cochain complex is preservation of acyclicity by the associated
totalized bifunctor. -/
theorem isKFlatFor_iff (K : CochainComplex C₂ ℤ) (F : C₁ ⥤ C₂ ⥤ D)
    [F.PreservesZeroMorphisms] [∀ X : C₁, (F.obj X).PreservesZeroMorphisms] :
    K.IsKFlatFor F ↔
      ∀ ⦃M : CochainComplex C₁ ℤ⦄
        [HomologicalComplex.HasMapBifunctor M K F (ComplexShape.up ℤ)],
          M.Acyclic →
            (HomologicalComplex.mapBifunctor M K F (ComplexShape.up ℤ)).Acyclic := Iff.rfl

end CochainComplex

namespace CochainComplex.IsKFlatFor

/-- The acyclic-cone criterion used by relative tensor arguments. It only requires an
abelian category, and in particular does not assume a commutative tensor structure. -/
theorem quasiIso_iff_acyclic_mappingCone
    {C : Type*} [Category* C] [Abelian C] [CategoryWithHomology C]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    QuasiIso f ↔ (CochainComplex.mappingCone f).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff,
    ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).trans
      (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _)

end CochainComplex.IsKFlatFor
