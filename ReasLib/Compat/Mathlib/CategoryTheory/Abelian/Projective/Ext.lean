/-
Copyright (c) 2025 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import ReasLib.Compat.Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Compatibility: linear projective-resolution computation of Ext

Vendored from `Mathlib.CategoryTheory.Abelian.Projective.Ext`, introduced upstream
in commit `d0207795ac79`; copied from snapshot
`e75a902d370b7bc0953464cb6894422ab4b4da86`.
The declarations and binders, and the data definition below agree with upstream.
The scalar-linearity proof expands component formulas missing from the pinned simp API.
At the next mathlib bump, replace this compatibility module by the upstream import;
the full name `extLinearEquivCohomologyClass` belongs to the upstream construction.
-/

@[expose] public section

universe w v u

open CategoryTheory CochainComplex HomComplex Abelian Localization

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y : C} (R : ProjectiveResolution X) {n : ℕ}

@[simp]
lemma extEquivCohomologyClass_symm_smul
    {R₀ : Type*} [Ring R₀] [Linear R₀ C] (r : R₀)
    (x : CohomologyClass R.cochainComplex ((singleFunctor C 0).obj Y) n) :
    R.extEquivCohomologyClass.symm (r • x) =
      r • R.extEquivCohomologyClass.symm x := by
  have := HasDerivedCategory.standard C
  obtain ⟨x, rfl⟩ := x.mk_surjective
  have hsmul : Cocycle.equivHomShift.symm (r • x) =
      r • Cocycle.equivHomShift.symm x := by
    ext i
    simp [Cocycle.equivHomShift_symm_apply, Cocycle.homOf,
      Cocycle.rightShift, Cochain.rightShift_smul]
  ext
  simp [← CohomologyClass.mk_smul, extEquivCohomologyClass_symm_mk_hom, ShiftedHom.map,
    hsmul, ShiftedHom.comp_smul, ShiftedHom.smul_comp]

section

variable {R₀ : Type*} [Ring R₀] [Linear R₀ C]

/-- If `R` is a projective resolution of `X` in a `R₀`-linear category,
then `Ext X Y n` identifies to the `R₀`-module of cohomology classes
of degree `n` from `R.cochainComplex` to `(singleFunctor C 0).obj Y`. -/
@[simps!]
noncomputable def extLinearEquivCohomologyClass :
    Ext X Y n ≃ₗ[R₀] CohomologyClass R.cochainComplex ((singleFunctor C 0).obj Y) n :=
  LinearEquiv.symm
    { toAddEquiv := R.extAddEquivCohomologyClass.symm
      map_smul' r x := by simp }

-- Retain the source references of the existing ReasLib API in the defining module.
attribute [stacks 0EH2 "linear Ext computation from a projective resolution"]
  extLinearEquivCohomologyClass
attribute [stacks 0EH2 "linear projective-resolution Ext comparison on classes"]
  extLinearEquivCohomologyClass_apply
attribute [stacks 0EH2 "inverse linear projective-resolution Ext comparison on classes"]
  extLinearEquivCohomologyClass_symm_apply

end

end CategoryTheory.ProjectiveResolution
