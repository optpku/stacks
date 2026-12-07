module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import ReasLib.CategoryTheory.Preadditive.Projective.Preserves
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.CategoryTheory.Sites.Presheaf.InverseImage
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived-colimit category homology

This leaf owns category homology as the left derived functors of colimit and its functorial maps.
It does not import the explicit bar construction; clients needing the comparison import
`CategoryHomology.Computation`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v u' v' u'' v'' w

namespace CategoryTheory.CategoryHomology

variable {C : Type u} [Category.{v} C]

section Basic

variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]
variable [HasProjectiveResolutions (Cᵒᵖ ⥤ AddCommGrpCat.{w})]

/-- Example 21.39.1: category homology is the left-derived colimit of an additive presheaf. -/
@[stacks 08PF "category homology as a derived colimit"]
abbrev categoryHomology (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    AddCommGrpCat.{w} :=
  ((colim : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}).leftDerived n).obj ℱ

/-- The degree-`n` derived-colimit homology functor in the coefficient presheaf. -/
@[stacks 08PF "derived category homology coefficient functor"]
noncomputable abbrev coefficientFunctor (n : ℕ) :
    (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w} :=
  (colim : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}).leftDerived n

/-- Derived-colimit category homology is additive in the coefficient presheaf. -/
@[stacks 08PF "additivity of derived category homology"]
instance coefficientFunctor.additive (n : ℕ) :
    (coefficientFunctor (C := C) n).Additive := sorry

/-- Evaluation of the derived-colimit coefficient functor on an object. -/
@[simp, stacks 08PF "derived category homology coefficient functor object formula"]
theorem coefficientFunctor_obj (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    (coefficientFunctor (C := C) n).obj ℱ = categoryHomology ℱ n := rfl

/-- Evaluation of the derived-colimit coefficient functor on a morphism. -/
@[simp, stacks 08PF "derived category homology coefficient functor map formula"]
theorem coefficientFunctor_map
    {ℱ ℱ' : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (t : ℱ ⟶ ℱ') (n : ℕ) :
    (coefficientFunctor (C := C) n).map t =
      ((colim : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}).leftDerived n).map t := rfl

end Basic

section Functoriality

variable {C' : Type u'} [Category.{v'} C']

variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]
variable [HasColimitsOfShape C'ᵒᵖ AddCommGrpCat.{w}]
variable [HasProjectiveResolutions (Cᵒᵖ ⥤ AddCommGrpCat.{w})]
variable [HasProjectiveResolutions (C'ᵒᵖ ⥤ AddCommGrpCat.{w})]

variable (u : C' ⥤ C)

/-- The canonical left-derived comparison for precomposition with `u.op`. -/
@[stacks 08PH "category homology precomposition left-derived comparison"]
noncomputable abbrev precompLeftDerivedIso
    [((Functor.whiskeringLeft C'ᵒᵖ Cᵒᵖ
      AddCommGrpCat.{w}).obj u.op).PreservesProjectiveObjects]
    (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    categoryHomology ((Functor.presheafInverseImage u AddCommGrpCat.{w}).obj ℱ) n ≅
      (((Functor.presheafInverseImage u AddCommGrpCat.{w}) ⋙
          (colim : (C'ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w})).leftDerived
        n).obj ℱ :=
  (((Functor.presheafInverseImage u AddCommGrpCat.{w}).mapProjectiveResolution
        (projectiveResolution ℱ)).isoLeftDerivedObj
      (colim : (C'ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}) n) ≪≫
    ((projectiveResolution ℱ).isoLeftDerivedObj
      ((Functor.presheafInverseImage u AddCommGrpCat.{w}) ⋙
        (colim : (C'ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w})) n).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Lift a coefficient map to a pulled-back resolution. Only the source resolution
needs projective terms; precomposition preserves exactness of the target. -/
noncomputable def resolutionMap
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) :
    (projectiveResolution ℱ').complex ⟶
      ((Functor.presheafInverseImage u AddCommGrpCat.{w}).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (projectiveResolution ℱ).complex := by
  let R := Functor.presheafInverseImage u AddCommGrpCat.{w}
  let P := projectiveResolution ℱ'
  let Q := projectiveResolution ℱ
  letI : Epi (R.map (Q.π.f 0)) := by
    apply NatTrans.epi_of_epi_app
  let z := Projective.factorThru (P.π.f 0 ≫ t) (R.map (Q.π.f 0))
  have hz : z ≫ R.map (Q.π.f 0) = P.π.f 0 ≫ t :=
    Projective.factorThru_comp _ _
  let e := Q.exact₀.map R
  let o := e.liftFromProjective (P.complex.d 1 0 ≫ z) (by
    change (P.complex.d 1 0 ≫ z) ≫ R.map (Q.π.f 0) = 0
    erw [Category.assoc, hz, ← Category.assoc, P.complex_d_comp_π_f_zero,
      zero_comp])
  have ho : o ≫ R.map (Q.complex.d 1 0) = P.complex.d 1 0 ≫ z :=
    e.liftFromProjective_comp _ _
  refine ChainComplex.mkHom _ _ z o ho ?_
  intro n data
  rcases data with ⟨g, g', h⟩
  change g' ≫ R.map (Q.complex.d (n + 1) n) = P.complex.d (n + 1) n ≫ g at h
  let e' := (Q.exact_succ n).map R
  exact ⟨e'.liftFromProjective (P.complex.d (n + 2) (n + 1) ≫ g') (by
    change (P.complex.d (n + 2) (n + 1) ≫ g') ≫ R.map (Q.complex.d (n + 1) n) = 0
    erw [Category.assoc, h, ← Category.assoc, HomologicalComplex.d_comp_d,
      zero_comp]), e'.liftFromProjective_comp _ _⟩

set_option backward.isDefEq.respectTransparency false in
/-- The lifted resolution map covers the given coefficient map in degree zero. -/
theorem resolutionMap_zero_comp
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) :
    (resolutionMap u t).f 0 ≫
        (Functor.presheafInverseImage u AddCommGrpCat.{w}).map
          ((projectiveResolution ℱ).π.f 0) =
      (projectiveResolution ℱ').π.f 0 ≫ t := by
  letI : Epi ((Functor.presheafInverseImage u AddCommGrpCat.{w}).map
      ((projectiveResolution ℱ).π.f 0)) := by
    apply NatTrans.epi_of_epi_app
  simp only [resolutionMap, ChainComplex.mkHom_f_0]
  exact Projective.factorThru_comp _ _

/-- The derived-colimit map for an arbitrary indexing functor and coefficient map.
It is obtained by lifting from a projective resolution into the exact pulled-back
resolution, then applying the colimit comparison degree by degree.  In particular,
the indexing functor has no projective-preservation hypothesis. -/
@[stacks 08PH "category homology functorial map"]
abbrev map (u : C' ⥤ C)
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) (n : ℕ) :
    categoryHomology ℱ' n ⟶ categoryHomology ℱ n :=
  ((projectiveResolution ℱ').isoLeftDerivedObj colim n).hom ≫
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{w} (ComplexShape.down ℕ) n).map
      (((colim : (C'ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}).mapHomologicalComplex
          (ComplexShape.down ℕ)).map (resolutionMap u t) ≫
        (NatTrans.mapHomologicalComplex (colimitPreNat u.op)
          (ComplexShape.down ℕ)).app (projectiveResolution ℱ).complex) ≫
    ((projectiveResolution ℱ).isoLeftDerivedObj colim n).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- When restriction preserves projectives, the resolution construction agrees with
 the comparison computed using the pulled-back projective resolution. -/
theorem map_eq_precompLeftDerived
    (u : C' ⥤ C)
    [((Functor.whiskeringLeft C'ᵒᵖ Cᵒᵖ
      AddCommGrpCat.{w}).obj u.op).PreservesProjectiveObjects]
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) (n : ℕ) :
    map u t n =
      ((colim : (C'ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}).leftDerived n).map t ≫
        (precompLeftDerivedIso u ℱ n).hom ≫
          (NatTrans.leftDerived (Limits.colimitPreNat u.op) n).app ℱ := by
  let H : (C'ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w} := colim
  let F : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w} := colim
  let R := Functor.presheafInverseImage u AddCommGrpCat.{w}
  let P := projectiveResolution ℱ
  let Q := projectiveResolution ℱ'
  let P' := R.mapProjectiveResolution P
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    t Q P' (resolutionMap u t) (by
      change (resolutionMap u t).f 0 ≫ R.map (P.π.f 0) = Q.π.f 0 ≫ t
      exact resolutionMap_zero_comp u t) H n
  rw [P.leftDerived_app_eq (colimitPreNat u.op) n]
  change _ = (H.leftDerived n).map t ≫
    ((P'.isoLeftDerivedObj H n).hom ≫ (P.isoLeftDerivedObj (R ⋙ H) n).inv) ≫ _
  simp only [Category.assoc]
  erw [← Category.assoc ((H.leftDerived n).map t) (P'.isoLeftDerivedObj H n).hom, h]
  simp only [map, Functor.comp_map, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_assoc]
  dsimp only [R, H, P, Q]
  erw [Iso.inv_hom_id_assoc]

end Functoriality

section Laws

variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]
variable [HasProjectiveResolutions (Cᵒᵖ ⥤ AddCommGrpCat.{w})]

/-- The category-homology map attached to identities is the identity. -/
@[simp, stacks 08PH "category homology identity map"]
theorem map_id (ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    map (C := C) (C' := C) (𝟭 C) (𝟙 ℱ) n = 𝟙 (categoryHomology ℱ n) := sorry

variable {C' : Type u'} [Category.{v'} C']
variable {C'' : Type u''} [Category.{v''} C'']
variable [HasColimitsOfShape C'ᵒᵖ AddCommGrpCat.{w}]
variable [HasColimitsOfShape C''ᵒᵖ AddCommGrpCat.{w}]
variable [HasProjectiveResolutions (C'ᵒᵖ ⥤ AddCommGrpCat.{w})]
variable [HasProjectiveResolutions (C''ᵒᵖ ⥤ AddCommGrpCat.{w})]

/-- Category-homology maps compose with indexing functors and coefficient morphisms,
without projective-preservation hypotheses on either indexing functor. -/
@[simp, stacks 08PH "category homology map composition"]
theorem map_comp
    (u : C' ⥤ C) (v : C'' ⥤ C')
    {ℱ : Cᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ' : C'ᵒᵖ ⥤ AddCommGrpCat.{w}}
    {ℱ'' : C''ᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : ℱ' ⟶ u.op ⋙ ℱ) (s : ℱ'' ⟶ v.op ⋙ ℱ') (n : ℕ) :
    map (C := C) (C' := C'') (v ⋙ u)
        (s ≫ ((Functor.whiskeringLeft C''ᵒᵖ C'ᵒᵖ AddCommGrpCat.{w}).obj v.op).map t) n =
      map (C := C') (C' := C'') v s n ≫ map (C := C) (C' := C') u t n := sorry

end Laws

end CategoryTheory.CategoryHomology
