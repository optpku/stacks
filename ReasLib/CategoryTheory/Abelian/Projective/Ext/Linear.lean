module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.Linear
public import ReasLib.Compat.Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Comparison

@[expose] public section

/-!
# Linear projective-resolution computations of Ext

This file uses the upstream-compatible scalar action on Hom-complex cohomology classes
and linear projective-resolution computation of `Ext`, and compares them with the
enriched module-valued Hom complex.
@stack 0EH2
-/

open CategoryTheory CategoryTheory.Abelian ComplexShape HomotopyCategory

noncomputable section

universe w v u

namespace CochainComplex.HomComplex.CohomologyClass

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The canonical quotient module structure on Hom-complex cohomology classes.
This compatibility name refers to the upstream instance. -/
@[stacks 0EH2 "scalar action on Hom-complex cohomology classes"]
abbrev module (R : Type w) [Ring R] [Linear R C]
    (K L : CochainComplex C ℤ) (n : ℤ) : Module R (CohomologyClass K L n) :=
  inferInstance

/-- Hom-complex cohomology classes, bundled with the canonical quotient module structure. -/
@[stacks 0EH2 "module of Hom-complex cohomology classes"]
noncomputable def moduleCat (R : Type w) [Ring R] [Linear R C]
    (K L : CochainComplex C ℤ) (n : ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R (CohomologyClass K L n)

/-- Hom-complex cohomology classes identify linearly with shifted morphisms in the homotopy
category. -/
@[stacks 0EH2 "linear Hom-complex cohomology comparison"]
noncomputable def homLinearEquiv (R : Type w) [Ring R] [Linear R C]
    (K L : CochainComplex C ℤ) (n : ℤ) :
    CohomologyClass K L n ≃ₗ[R]
      ((HomotopyCategory.quotient C (up ℤ)).obj K ⟶
        (HomotopyCategory.quotient C (up ℤ)).obj (L⟦n⟧)) :=
  { toAddEquiv := homAddEquiv
    map_smul' r x := by
      obtain ⟨x, rfl⟩ := x.mk_surjective
      rw [← mk_smul]
      change (HomotopyCategory.quotient C (up ℤ)).map
          (Cocycle.equivHomShift.symm (r • x)) =
        r • (HomotopyCategory.quotient C (up ℤ)).map (Cocycle.equivHomShift.symm x)
      rw [← Functor.map_smul]
      congr 1
      ext i
      simp [Cocycle.equivHomShift_symm_apply, Cocycle.homOf,
        Cocycle.rightShift, Cochain.rightShift_smul] }

end CochainComplex.HomComplex.CohomologyClass

namespace CategoryTheory.ProjectiveResolution

variable {R : Type u} [CommRing R] [Small.{v} R]
  {X Y : ModuleCat.{v} R} (P : ProjectiveResolution X) {n : ℕ}

/-- The degree-`n` three-term window in the enriched Hom complex associated to a projective
resolution and a target module. -/
@[stacks 0EH2 "degree window in a projective-resolution Hom complex"]
abbrev extHomWindow (Y : ModuleCat.{v} R) (n : ℕ) :
    ShortComplex (ModuleCat.{v} R) :=
  (CochainComplex.HomComplex.moduleComplex R P.cochainComplex
    ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj Y)).sc (n : ℤ)

/-- Mathlib's additive projective-resolution computation of `Ext` respects the canonical scalar
action on Hom-complex cohomology classes. -/
@[stacks 0EH2 "linearity of the projective-resolution Ext comparison"]
theorem extAddEquivCohomologyClass_map_smul (r : R) (x : Ext X Y n) :
    P.extAddEquivCohomologyClass (r • x) =
      (r • P.extAddEquivCohomologyClass x :
        (CochainComplex.HomComplex.CohomologyClass.moduleCat R
          P.cochainComplex ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj Y)
          (n : ℤ) : Type v)) :=
  (P.extLinearEquivCohomologyClass (R₀ := R)).map_smul r x

/-- The linear equivalence computing `Ext` as the homology of the enriched module-valued Hom
complex associated to any projective resolution in `ModuleCat`. -/
@[stacks 0EH2 "linear Ext computation as enriched Hom-complex homology"]
noncomputable def extLinearEquivHomology :
    Ext X Y n ≃ₗ[R]
      (CochainComplex.HomComplex.moduleComplex R P.cochainComplex
        ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj Y)).homology (n : ℤ) :=
  P.extLinearEquivCohomologyClass |>.trans
    ((CochainComplex.HomComplex.CohomologyClass.homLinearEquiv R
      P.cochainComplex ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj Y)
      (n : ℤ)).trans
        (CochainComplex.HomComplex.Module.homologyHomLinearEquiv R
          P.cochainComplex ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj Y)
          (n : ℤ)).symm)

/-- The canonical linear computation of `Ext` as homology of the degree-`n` three-term window in
the enriched Hom complex. -/
@[stacks 0EH2 "linear Ext computation from a Hom-complex degree window"]
noncomputable def extLinearEquivWindowHomology :
    Ext X Y n ≃ₗ[R] (P.extHomWindow Y n).homology :=
  P.extLinearEquivHomology

/-- Evaluation of the enriched Hom-complex homology computation through the canonical
cohomology-class and shifted-Hom identifications. -/
@[simp, stacks 0EH2 "linear Ext-to-Hom-complex homology formula"]
theorem extLinearEquivHomology_apply (x : Ext X Y n) :
    P.extLinearEquivHomology x =
      (CochainComplex.HomComplex.Module.homologyHomLinearEquiv R
        P.cochainComplex ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj Y)
        (n : ℤ)).symm
          (CochainComplex.HomComplex.CohomologyClass.homLinearEquiv R
            P.cochainComplex ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj Y)
            (n : ℤ) (P.extAddEquivCohomologyClass x)) := sorry

/-- Evaluation of the inverse enriched Hom-complex homology computation through the canonical
shifted-Hom and cohomology-class identifications. -/
@[simp, stacks 0EH2 "inverse Hom-complex homology-to-Ext formula"]
theorem extLinearEquivHomology_symm_apply
    (x : (CochainComplex.HomComplex.moduleComplex R P.cochainComplex
      ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj Y)).homology (n : ℤ)) :
    P.extLinearEquivHomology.symm x =
      P.extAddEquivCohomologyClass.symm
        ((CochainComplex.HomComplex.CohomologyClass.homLinearEquiv R
          P.cochainComplex ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj Y)
          (n : ℤ)).symm
            (CochainComplex.HomComplex.Module.homologyHomLinearEquiv R
              P.cochainComplex ((CochainComplex.singleFunctor (ModuleCat.{v} R) 0).obj Y)
              (n : ℤ) x)) := sorry

end CategoryTheory.ProjectiveResolution
