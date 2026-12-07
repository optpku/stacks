module

public import ReasLib.Algebra.Category.CommRingCat.FilteredColimit.Algebra
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Étale algebras over filtered colimits

Finite coefficients and a standard smooth presentation of relative dimension
zero give actual étale stage models. The comparison uses the algebra structure
of the specified cocone leg, provided by
`CommRingCat.FilteredColimit.stageAlgebra`.

This module also owns the coefficient interfaces
`CommRingCat.FilteredColimit.exists_rep` and `CommRingCat.FilteredColimit.exists_coefficients`,
and the presentation interfaces `Algebra.PreSubmersivePresentation.etale_localization_jacobian`
and `Algebra.SubmersivePresentation.exists_etale_model_of_hasCoeffs`. The coefficient
interfaces use the specified ring-valued cocone, with independent indexing universes.
-/

open CategoryTheory Limits
open scoped TensorProduct

universe u w uJ vJ

namespace Algebra.PreSubmersivePresentation
open Algebra.PreSubmersivePresentation
variable {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [Finite ι] [Finite σ]
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Inverting the Jacobian of a finite pre-submersive presentation of
relative dimension zero produces an étale algebra. The presentation of the
localization is the composite of the given presentation with the one-generator
presentation of a principal localization. -/
theorem etale_localization_jacobian (P : PreSubmersivePresentation R S ι σ)
    (hP : P.dimension = 0) : Algebra.Etale R (Localization.Away P.jacobian) := by
  let L := Localization.Away P.jacobian
  let Q := (PreSubmersivePresentation.localizationAway L P.jacobian).comp P
  have hu : IsUnit (algebraMap S L P.jacobian) := IsLocalization.Away.algebraMap_isUnit _
  let Q' : SubmersivePresentation R L (Unit ⊕ ι) (Unit ⊕ σ) :=
    { __ := Q
      jacobian_isUnit := by
        rw [comp_jacobian_eq_jacobian_smul_jacobian, localizationAway_jacobian,
          Algebra.smul_def]
        exact hu.mul hu }
  apply Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr
  apply Q'.isStandardSmoothOfRelativeDimension
  change Q.dimension = 0
  rw [dimension_comp_eq_dimension_add_dimension]
  have hl : (PreSubmersivePresentation.localizationAway L P.jacobian).dimension = 0 := by
    simp [Presentation.dimension]
  rw [hl, hP]
end Algebra.PreSubmersivePresentation

namespace Algebra.SubmersivePresentation
universe uR uS ui us uR0
variable {R : Type uR} {S : Type uS} {ι : Type ui} {σ : Type us} [CommRing R] [CommRing S] [Algebra R S]
variable [Finite ι] [Finite σ]
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- An étale presentation has an étale model over any coefficient ring
mapping to the base. The coefficient map need not be injective: localizing
its polynomial-quotient model at the lifted Jacobian makes the model étale.
The comparison is the presentation's tensor comparison followed by the
canonical localization and tensor-product equivalences. -/
theorem exists_etale_model_of_hasCoeffs (P : SubmersivePresentation R S ι σ)
    (hP : P.dimension = 0) (R₀ : Type uR0) [CommRing R₀] [Algebra R₀ R] [Algebra R₀ S]
    [IsScalarTower R₀ R S] [P.HasCoeffs R₀] :
    ∃ (S₀ : Type (max ui uR0)) (_ : CommRing S₀) (_ : Algebra R₀ S₀),
      Algebra.Etale R₀ S₀ ∧ Nonempty (S ≃ₐ[R] R ⊗[R₀] S₀) := by
  classical
  letI : Fintype σ := Fintype.ofFinite σ
  let Q := P.toPreSubmersivePresentation.ofHasCoeffs R₀
  let M := P.ModelOfHasCoeffs R₀
  let L := Localization.Away Q.jacobian
  let e := P.tensorModelOfHasCoeffsEquiv R₀
  have he : e (1 ⊗ₜ[R₀] Q.jacobian) = P.jacobian := by
    rw [Q.jacobian_eq_jacobiMatrix_det]
    change P.tensorModelOfHasCoeffsEquiv R₀
      (1 ⊗ₜ[R₀] (Ideal.Quotient.mk _ Q.jacobiMatrix.det)) = P.jacobian
    rw [Presentation.tensorModelOfHasCoeffsEquiv_tmul]
    simp only [map_one, one_mul]
    exact P.aeval_jacobianOfHasCoeffs R₀
  have hu : IsUnit ((1 : R) ⊗ₜ[R₀] Q.jacobian) := by
    have h : IsUnit (e (1 ⊗ₜ[R₀] Q.jacobian)) := he.symm ▸ P.jacobian_isUnit
    have h' := h.map e.symm.toRingEquiv.toRingHom
    change IsUnit (e.symm (e (1 ⊗ₜ[R₀] Q.jacobian))) at h'
    simpa only [AlgEquiv.symm_apply_apply] using h'
  let e₁ := IsLocalization.atUnits (R ⊗[R₀] M)
    (Submonoid.powers ((1 : R) ⊗ₜ[R₀] Q.jacobian)) (S := Localization.Away
      ((1 : R) ⊗ₜ[R₀] Q.jacobian)) (by
        apply Submonoid.powers_le.mpr
        change IsUnit _
        exact hu)
  let e₂ := IsLocalization.Away.tensorProductEquivTMulRight R₀ R Q.jacobian L
  exact ⟨L, inferInstance, inferInstance,
    Q.etale_localization_jacobian hP,
    ⟨e.symm.trans ((e₁.restrictScalars R).trans e₂.symm)⟩⟩
end Algebra.SubmersivePresentation


namespace CommRingCat.FilteredColimit

variable {J : Type vJ} [Category.{uJ} J] [IsFiltered J]

omit [IsFiltered J] in
/-- A representative keeps the same image in the specified cocone after
any diagram transition. No colimit or filteredness assumption is needed. -/
theorem rep_map (F : J ⥤ CommRingCat.{u}) (c : Cocone F) {i j : J} (f : i ⟶ j)
    (y : F.obj i) {x : c.pt} (hy : c.ι.app i y = x) :
    c.ι.app j (F.map f y) = x := by
  exact (congrArg (fun g : F.obj i ⟶ c.pt ↦ g y) (c.w f)).trans hy

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Every element of a filtered colimit of rings comes from one stage.
This uses only the ring-valued universal property, in arbitrary indexing
universes: the directed union of the images of the cocone legs is a subring,
and the colimit property forces this subring to be the entire cocone point. -/
theorem exists_rep (F : J ⥤ CommRingCat.{u}) (c : Cocone F) (hc : IsColimit c) (x : c.pt) :
    ∃ (j : J) (y : F.obj j), c.ι.app j y = x := by
  letI : Nonempty J := IsFiltered.nonempty
  let s : J → Subring c.pt := fun j ↦ (c.ι.app j).hom.range
  have hs : Directed (· ≤ ·) s := by
    intro i j
    refine ⟨IsFiltered.max i j, ?_, ?_⟩
    · rintro z ⟨y, rfl⟩
      refine ⟨F.map (IsFiltered.leftToMax i j) y, ?_⟩
      exact rep_map F c _ y rfl
    · rintro z ⟨y, rfl⟩
      refine ⟨F.map (IsFiltered.rightToMax i j) y, ?_⟩
      exact rep_map F c _ y rfl
  let T : Subring c.pt := ⨆ j, s j
  let t : Cocone F :=
    { pt := .of T
      ι :=
        { app j := CommRingCat.ofHom ((c.ι.app j).hom.codRestrict T
            (fun y ↦ le_iSup s j ⟨y, rfl⟩))
          naturality i j f := by
            ext y
            apply Subtype.ext
            exact congrArg (fun g : F.obj i ⟶ c.pt ↦ g y) (c.w f) } }
  have he : hc.desc t ≫ CommRingCat.ofHom T.subtype = 𝟙 c.pt := by
    apply hc.hom_ext
    intro j
    rw [← Category.assoc, hc.fac]
    ext y
    rfl
  have hx : (hc.desc t x : c.pt) = x := congrArg (fun f : c.pt ⟶ c.pt ↦ f x) he
  have hmem : x ∈ T := hx ▸ (hc.desc t x).property
  obtain ⟨j, y, hy⟩ := (Subring.mem_iSup_of_directed hs).mp hmem
  exact ⟨j, y, hy⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Finitely many elements of a filtered colimit of rings have
representatives at one common stage, including an empty family. -/
theorem exists_coefficients (F : J ⥤ CommRingCat.{u}) (c : Cocone F) (hc : IsColimit c)
    {α : Type*} [Finite α] (x : α → c.pt) :
    ∃ (j : J) (y : α → F.obj j), ∀ a, c.ι.app j (y a) = x a := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  choose j y hy using fun a ↦ exists_rep F c hc (x a)
  obtain ⟨i, hi⟩ : ∃ i, ∀ a, Nonempty (j a ⟶ i) := by
    simpa using! IsFiltered.sup_objs_exists (Finset.univ.image j)
  let f : ∀ a, j a ⟶ i := fun a ↦ Classical.choice (hi a)
  refine ⟨i, fun a ↦ F.map (f a) (y a), fun a ↦ ?_⟩
  exact rep_map F c (f a) (y a) (hy a)

namespace Etale

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Lemma 10.143.3 (00U2), clause (9): an étale algebra over a filtered
colimit is obtained by base change from an étale algebra at one stage. The
scalar structure in the tensor product is the specified cocone leg.

Choose a finite submersive presentation of relative dimension zero, lift its
finite set of coefficients to one stage, and invert the lifted Jacobian in
the resulting polynomial quotient. This proves the assertion without a
universe bound on the diagram or a forgetful-functor preservation hypothesis.
The stage model's universe accommodates base rings larger than `B`. -/
@[stacks 00U2 "etale filtered-colimit descent"]
theorem exists_stage
    (F : J ⥤ CommRingCat.{u}) (c : Cocone F) (hc : IsColimit c)
    (B : Type w) [CommRing B] [Algebra c.pt B] [Algebra.Etale c.pt B] :
    ∃ (j : J) (B_j : Type (max u w)) (_ : CommRing B_j) (_ : Algebra (F.obj j) B_j),
      letI : Algebra (F.obj j) c.pt := CommRingCat.FilteredColimit.stageAlgebra F c j
      Algebra.Etale (F.obj j) B_j ∧
        Nonempty (B ≃ₐ[c.pt] c.pt ⊗[F.obj j] B_j) := by
  classical
  letI : Algebra.IsStandardSmoothOfRelativeDimension 0 c.pt B :=
    Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp inferInstance
  obtain ⟨ι, σ, _, _, P, hP⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := 0) (R := c.pt) (S := B)
  letI : Fintype P.coeffs := P.finite_coeffs.fintype
  obtain ⟨j, y, hy⟩ := exists_coefficients F c hc (fun x : P.coeffs ↦ (x : c.pt))
  letI : Algebra (F.obj j) c.pt := CommRingCat.FilteredColimit.stageAlgebra F c j
  letI : Algebra (F.obj j) B :=
    ((algebraMap c.pt B).comp (c.ι.app j).hom).toAlgebra
  letI : IsScalarTower (F.obj j) c.pt B :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : P.HasCoeffs (F.obj j) := ⟨fun x hx ↦ ⟨y ⟨x, hx⟩, hy ⟨x, hx⟩⟩⟩
  obtain ⟨S₀, _, _, het, ⟨e⟩⟩ := P.exists_etale_model_of_hasCoeffs hP (F.obj j)
  letI : Algebra.Etale (F.obj j) S₀ := het
  refine ⟨j, ULift.{w} S₀, inferInstance, inferInstance,
    Algebra.Etale.of_equiv (ULift.algEquiv (R := F.obj j)).symm, ?_⟩
  exact ⟨e.trans (Algebra.TensorProduct.congr (.refl : c.pt ≃ₐ[c.pt] c.pt)
    (ULift.algEquiv (R := F.obj j)).symm)⟩

end Etale

end CommRingCat.FilteredColimit
