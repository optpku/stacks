module

public import ReasLib.CategoryTheory.Filtration.Strict.Abelian
public import ReasLib.CategoryTheory.Filtration.Strict.MonoEpi
public import ReasLib.CategoryTheory.Subobject.Quotient
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict Subquotients of Filtered Objects

This file lifts the canonical subquotient API from
`ReasLib.CategoryTheory.Subobject.Quotient` to filtered objects.  The underlying object and map
remain the shared categorical constructions; this layer owns only the induced filtrations and
their strictness comparison.
-/

@[expose] public section

open CategoryTheory Limits

universe v u

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject

variable {C : Type u} [Category.{v} C] [Abelian C]
namespace Subobject.Subquotient

variable (A : DecreasingFilteredObject C) {X Y : CategoryTheory.Subobject A.obj}

/-- The subquotient `Y / X`, equipped with the filtration induced from `A / X`. -/
abbrev object (hXY : X ≤ Y) : DecreasingFilteredObject C :=
  (DecreasingFilteredObject.Subobject.quotient A X).subobject
    (CategoryTheory.subobjectSubquotientSubobject hXY)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map `Y ⟶ Y / X` preserves the induced and subquotient filtrations. -/
theorem map_preserves (hXY : X ≤ Y) (i : ℤ) :
    ((object A hXY).filtration i).Factors
      (((A.subobject Y).filtration i).arrow ≫
        CategoryTheory.subobjectToSubquotient hXY) := by
  apply (pullback_factors_iff (subobjectSubquotientSubobject hXY).arrow
    ((DecreasingFilteredObject.Subobject.quotient A X).filtration i) _).2
  change ((DecreasingFilteredObject.Subobject.quotient A X).filtration.stage i).Factors
    ((((A.subobject Y).filtration.stage i).arrow ≫ subobjectToSubquotient hXY) ≫
      (subobjectSubquotientSubobject hXY).arrow)
  rw [Category.assoc, subobjectToSubquotient_comp_subobjectSubquotientInclusion,
    ← Category.assoc]
  have h := A.subobjectι_preserves Y i
  change (A.filtration.stage i).Factors
    (((A.subobject Y).filtration.stage i).arrow ≫ Y.arrow) at h
  obtain ⟨t, ht⟩ := (Subobject.factors_iff _ _).1 h
  rw [← ht, Category.assoc]
  exact Subobject.factors_of_factors_right t (A.toPushforward_preserves (cokernel.π X.arrow) i)

/-- The canonical quotient morphism from the induced filtration on `Y` to the filtered
subquotient `Y / X`. -/
def map (hXY : X ≤ Y) :
    A.subobject Y ⟶ object A hXY where
  hom := CategoryTheory.subobjectToSubquotient hXY
  preserves := map_preserves A hXY

/-- Forgetting filtrations identifies the filtered subquotient morphism with the canonical
categorical map `Y ⟶ Y / X`. -/
theorem map_hom (hXY : X ≤ Y) :
    (map A hXY).hom = CategoryTheory.subobjectToSubquotient hXY := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Each stage of the canonical subquotient projection is epic.  Lifting along the
quotient stage and then through the induced subobject gives the required refinement. -/
theorem stageMap_epi (hXY : X ≤ Y) (i : ℤ) : Epi ((map A hXY).stageMap i) := by
  let Q := DecreasingFilteredObject.Subobject.quotient A X
  let J := CategoryTheory.subobjectSubquotientSubobject hXY
  let F := CategoryTheory.Subobject.imageFactorisation (cokernel.π X.arrow)
    (A.filtration.stage i)
  haveI : Epi F.F.e := by
    change Epi (factorThruImage ((A.filtration.stage i).arrow ≫ cokernel.π X.arrow) ≫
      (CategoryTheory.Subobject.existsIsoImage (cokernel.π X.arrow)
        (A.filtration.stage i)).inv)
    infer_instance
  apply (epi_iff_surjective_up_to_refinements _).2
  intro T z
  let q : (object A hXY).stage i ⟶ Q.stage i := CategoryTheory.Subobject.pullbackπ
    J.arrow (Q.filtration.stage i)
  have hq : q ≫ (Q.filtration.stage i).arrow =
      ((object A hXY).filtration.stage i).arrow ≫ J.arrow :=
    (CategoryTheory.Subobject.isPullback J.arrow (Q.filtration.stage i)).w
  obtain ⟨T', e, he, x, hx⟩ := surjective_up_to_refinements_of_epi F.F.e (z ≫ q)
  have hxπ : (x ≫ (A.filtration.stage i).arrow) ≫ cokernel.π X.arrow =
      (e ≫ z ≫ ((object A hXY).filtration.stage i).arrow) ≫ J.arrow := by
    rw [Category.assoc, ← F.F.fac, ← Category.assoc x, ← hx]
    change (e ≫ z ≫ q) ≫ (Q.filtration.stage i).arrow = _
    simpa only [Category.assoc] using e ≫= z ≫= hq
  have hxY : (x ≫ (A.filtration.stage i).arrow) ≫ cokernel.π Y.arrow = 0 := by
    rw [← CategoryTheory.subobjectQuotientMap_π hXY, ← Category.assoc, hxπ]
    simp only [Category.assoc, J, kernelSubobject_arrow_comp, comp_zero]
  let y := (ShortComplex.exact_cokernel Y.arrow).lift
    (x ≫ (A.filtration.stage i).arrow) hxY
  have hy : y ≫ Y.arrow = x ≫ (A.filtration.stage i).arrow :=
    (ShortComplex.exact_cokernel Y.arrow).lift_f _ _
  let t := (CategoryTheory.Subobject.isPullback Y.arrow (A.filtration.stage i)).lift x y
    hy.symm
  refine ⟨T', e, he, t, ?_⟩
  apply (cancel_mono ((object A hXY).filtration.stage i).arrow).1
  apply (cancel_mono J.arrow).1
  simp only [Category.assoc]
  rw [← Category.assoc ((map A hXY).stageMap i) _ J.arrow,
    Hom.stageMap_arrow (map A hXY) i]
  simp only [Category.assoc]
  change e ≫ z ≫ ((object A hXY).filtration.stage i).arrow ≫ J.arrow =
    t ≫ ((A.subobject Y).filtration.stage i).arrow ≫
      CategoryTheory.subobjectToSubquotient hXY ≫ J.arrow
  dsimp only [J]
  erw [CategoryTheory.subobjectToSubquotient_comp_subobjectSubquotientInclusion]
  rw [← Category.assoc t]
  erw [(CategoryTheory.Subobject.isPullback Y.arrow (A.filtration.stage i)).lift_snd]
  rw [← Category.assoc y Y.arrow, hy]
  simpa only [Category.assoc] using hxπ.symm

set_option backward.isDefEq.respectTransparency false in
/-- After embedding `Y / X` into `A / X`, its `i`-th filtered stage is the image of the
`i`-th induced stage of `Y` under the ambient quotient map. -/
@[stacks 0129]
theorem stageMap_eq_image (hXY : X ≤ Y) (i : ℤ) :
    (Subobject.map (CategoryTheory.subobjectSubquotientSubobject hXY).arrow).obj
        ((object A hXY).filtration i) =
      imageSubobject
        ((((A.subobject Y).filtration i).arrow ≫ Y.arrow) ≫
          cokernel.π X.arrow) := by
  let J : CategoryTheory.Subobject (cokernel X.arrow) := subobjectSubquotientSubobject hXY
  let R : CategoryTheory.Subobject (J : C) := (object A hXY).filtration.stage i
  letI := stageMap_epi A hXY i
  have hw : ((A.subobject Y).filtration.stage i).arrow ≫ Y.arrow ≫ cokernel.π X.arrow =
      (map A hXY).stageMap i ≫ R.arrow ≫ J.arrow := by
    rw [← Category.assoc ((map A hXY).stageMap i) R.arrow J.arrow]
    erw [Hom.stageMap_arrow (map A hXY) i]
    rw [Category.assoc]
    change _ = ((A.subobject Y).filtration.stage i).arrow ≫
      subobjectToSubquotient hXY ≫ (subobjectSubquotientSubobject hXY).arrow
    rw [subobjectToSubquotient_comp_subobjectSubquotientInclusion]
  simp only [Category.assoc]
  change (CategoryTheory.Subobject.map J.arrow).obj R =
    imageSubobject (((A.subobject Y).filtration.stage i).arrow ≫ Y.arrow ≫
      cokernel.π X.arrow)
  simpa only [Category.assoc, hw, imageSubobject_comp_eq_of_epi_left,
    imageSubobject_mono, ← CategoryTheory.Subobject.map_mk,
    CategoryTheory.Subobject.mk_arrow]

/-- The quotient filtration on `Y / X` obtained from the induced filtration on `Y` agrees with
the filtration induced from the ambient quotient `A / X`. -/
@[stacks 0129]
theorem quotientFiltration_eq_induced (hXY : X ≤ Y) :
    (A.subobject Y).filtration.quotient
        (map A hXY).hom =
      (object A hXY).filtration := by
  apply DFunLike.ext
  intro i
  letI := stageMap_epi A hXY (OrderDual.ofDual i)
  change ((A.subobject Y).filtration.quotient (map A hXY).hom).stage
    (OrderDual.ofDual i) = (object A hXY).filtration.stage (OrderDual.ofDual i)
  rw [IndexedFiltration.quotient_eq_image, ← Hom.stageMap_arrow,
    imageSubobject_comp_eq_of_epi_left, imageSubobject_mono,
    CategoryTheory.Subobject.mk_arrow]

/-- The canonical morphism from an induced subobject filtration to its subquotient is strict. -/
@[stacks 0129]
theorem map_strict (hXY : X ≤ Y) :
    Hom.Strict (map A hXY) := by
  letI : Epi (map A hXY).hom := CategoryTheory.subobjectToSubquotient_epi hXY
  exact (Hom.strict_iff_quotient_filtration_of_epi (map A hXY)).2
    (quotientFiltration_eq_induced A hXY).symm

end Subobject.Subquotient

end CategoryTheory.DecreasingFilteredObject
