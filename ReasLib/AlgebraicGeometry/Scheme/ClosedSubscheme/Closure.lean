module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

@[expose] public section

namespace AlgebraicGeometry

noncomputable section

open CategoryTheory Scheme

universe u

variable {X : Scheme.{u}}

/-- The ideal sheaf defining the scheme-theoretic closure of an open subscheme
`U ⊆ X`. -/
def schemeTheoreticClosureIdeal (U : X.Opens) : X.IdealSheafData :=
  U.ι.ker

/-- The defining ideal of the scheme-theoretic closure is the kernel of the
open immersion. -/
@[simp]
theorem schemeTheoreticClosureIdeal_eq_ker (U : X.Opens) :
    schemeTheoreticClosureIdeal U = U.ι.ker := by
  rfl

/-- The scheme associated to the ideal sheaf defining the scheme-theoretic
closure of an open subscheme `U ⊆ X`. -/
def schemeTheoreticClosure (U : X.Opens) : Scheme :=
  (schemeTheoreticClosureIdeal U).subscheme

/-- The canonical closed immersion of the scheme-theoretic closure into `X`. -/
def schemeTheoreticClosureι (U : X.Opens) : schemeTheoreticClosure U ⟶ X :=
  (schemeTheoreticClosureIdeal U).subschemeι

/-- The scheme-theoretic closure is the image of the open inclusion. -/
@[simp]
theorem schemeTheoreticClosure_eq_image (U : X.Opens) :
    schemeTheoreticClosure U = Scheme.Hom.image U.ι := by
  rfl

/-- The closure immersion is the canonical image immersion. -/
@[simp]
theorem schemeTheoreticClosureι_eq_imageι (U : X.Opens) :
    schemeTheoreticClosureι U = Scheme.Hom.imageι U.ι := by
  rfl

/-- The ideal sheaf defining the scheme-theoretic closure of `U ∩ V` inside
an open subscheme `V ⊆ X`. -/
def schemeTheoreticClosureInIdeal (U V : X.Opens) : V.toScheme.IdealSheafData :=
  (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).ker

/-- The ideal defining the relative scheme-theoretic closure is the kernel of
the inclusion `U ⊓ V ⟶ V`. -/
@[simp]
theorem schemeTheoreticClosureInIdeal_eq_ker (U V : X.Opens) :
    schemeTheoreticClosureInIdeal U V =
      (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).ker := by
  rfl

/-- The scheme associated to the ideal sheaf defining the scheme-theoretic
closure of `U ∩ V` inside an open subscheme `V ⊆ X`. -/
def schemeTheoreticClosureIn (U V : X.Opens) : Scheme :=
  (schemeTheoreticClosureInIdeal U V).subscheme

/-- The canonical closed immersion of the relative scheme-theoretic closure
into `V`. -/
def schemeTheoreticClosureInι (U V : X.Opens) : schemeTheoreticClosureIn U V ⟶ V :=
  (schemeTheoreticClosureInIdeal U V).subschemeι

/-- The relative closure is the image of the inclusion `U ⊓ V ⟶ V`. -/
@[simp]
theorem schemeTheoreticClosureIn_eq_image (U V : X.Opens) :
    schemeTheoreticClosureIn U V =
      Scheme.Hom.image (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) := by
  rfl

/-- The relative closure immersion is the canonical image immersion. -/
@[simp]
theorem schemeTheoreticClosureInι_eq_imageι (U V : X.Opens) :
    schemeTheoreticClosureInι U V =
      Scheme.Hom.imageι (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) := by
  rfl

/-- An open subscheme is scheme-theoretically dense when every relative
scheme-theoretic closure has bottom defining ideal. -/
def schemeTheoreticallyDense (U : X.Opens) : Prop :=
  ∀ V : X.Opens, schemeTheoreticClosureInIdeal U V = ⊥

/-- Scheme-theoretic density means that every relative closure has bottom
defining ideal. -/
@[simp]
theorem schemeTheoreticallyDense_iff (U : X.Opens) :
    schemeTheoreticallyDense U ↔
      ∀ V : X.Opens, schemeTheoreticClosureInIdeal U V = ⊥ := by
  rfl

/-- Scheme-theoretic density is equivalent to scheme-theoretic dominance of
every inclusion `U ⊓ V ⟶ V`. -/
theorem schemeTheoreticallyDense_iff_forall_isSchemeTheoreticallyDominant
    (U : X.Opens) :
    schemeTheoreticallyDense U ↔
      ∀ V : X.Opens,
        IsSchemeTheoreticallyDominant
          (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) := by
  constructor
  · intro h V
    exact ⟨h V⟩
  · intro h V
    exact (h V).ker_eq_bot

/-- The intersection of two scheme-theoretically dense open subschemes is
scheme-theoretically dense. -/
theorem schemeTheoreticallyDense_inf {U V : X.Opens}
    (hU : schemeTheoreticallyDense U) (hV : schemeTheoreticallyDense V) :
    schemeTheoreticallyDense (U ⊓ V) := by
  rw [schemeTheoreticallyDense_iff_forall_isSchemeTheoreticallyDominant] at hU hV ⊢
  intro W
  letI := hU (V ⊓ W)
  letI := hV W
  have h : IsSchemeTheoreticallyDominant
      (X.homOfLE (inf_le_right : U ⊓ (V ⊓ W) ≤ V ⊓ W) ≫
        X.homOfLE (inf_le_right : V ⊓ W ≤ W)) := inferInstance
  letI := h
  have h' : IsSchemeTheoreticallyDominant
      ((X.isoOfEq (inf_assoc U V W)).hom ≫
        (X.homOfLE (inf_le_right : U ⊓ (V ⊓ W) ≤ V ⊓ W) ≫
          X.homOfLE (inf_le_right : V ⊓ W ≤ W))) := inferInstance
  simpa only [Scheme.isoOfEq_hom, Scheme.homOfLE_homOfLE] using h'

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem mono_restriction_of_schemeTheoreticClosureInIdeal_eq_bot
    (U V : X.Opens) (hV : IsAffineOpen V)
    (h : schemeTheoreticClosureInIdeal U V = ⊥) :
    Mono (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) := by
  letI : IsAffine V.toScheme := hV
  have hker : RingHom.ker (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).appTop.hom = ⊥ := by
    change (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).ker = ⊥ at h
    rw [Scheme.ker_of_isAffine] at h
    apply (Scheme.IdealSheafData.equivOfIsAffine (X := V.toScheme)).symm.injective
    change Scheme.IdealSheafData.ofIdealTop _ = Scheme.IdealSheafData.ofIdealTop ⊥
    refine h.trans ?_
    ext W
    simp [Scheme.IdealSheafData.ofIdealTop_ideal]
  haveI := ConcreteCategory.mono_of_injective
    (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).appTop
    ((RingHom.injective_iff_ker_eq_bot _).mpr hker)
  rw [← NatIso.naturality_1 X.restrictFunctorΓ (homOfLE (inf_le_right : U ⊓ V ≤ V)).op]
  change Mono (X.restrictFunctorΓ.inv.app (Opposite.op V) ≫
    (X.homOfLE (inf_le_right : U ⊓ V ≤ V)).appTop ≫
    X.restrictFunctorΓ.hom.app (Opposite.op (U ⊓ V)))
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The open range of an open immersion is scheme-theoretically dense exactly
when its canonical structure-sheaf morphism is monic. -/
theorem schemeTheoreticallyDense_opensRange_iff_mono
    {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    schemeTheoreticallyDense j.opensRange ↔ Mono j.c := by
  constructor
  · intro h
    have hinj (V : X.Opens) (hV : IsAffineOpen V) : Function.Injective (j.app V) := by
      haveI : Mono (j.app V ≫ (IsOpenImmersion.ΓIso j V).hom) := by
        rw [IsOpenImmersion.app_ΓIso_hom]
        exact mono_restriction_of_schemeTheoreticClosureInIdeal_eq_bot j.opensRange V hV (h V)
      haveI := mono_of_mono (j.app V) (IsOpenImmersion.ΓIso j V).hom
      exact ConcreteCategory.injective_of_mono_of_preservesPullback _
    rw [NatTrans.mono_iff_mono_app]
    intro V
    apply ConcreteCategory.mono_of_injective
    change Function.Injective (j.app V.unop)
    rw [injective_iff_map_eq_zero]
    intro s hs
    refine X.IsSheaf.section_ext fun x hx ↦ ?_
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV : W ≤ V.unop⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx V.unop.isOpen
    refine ⟨W, hWV, hxW, hinj W hW ?_⟩
    rw [← ConcreteCategory.comp_apply, j.naturality]
    simp [hs]
  · intro h
    letI := h
    have hres (W : X.Opens) :
        Mono (X.presheaf.map (homOfLE (inf_le_right : j.opensRange ⊓ W ≤ W)).op) := by
      rw [← IsOpenImmersion.app_ΓIso_hom j W]
      infer_instance
    intro V
    apply le_antisymm _ bot_le
    intro W s hs
    have hm : Mono ((X.homOfLE (inf_le_right : j.opensRange ⊓ V ≤ V)).app W) := by
      let e : j.opensRange ⊓ (V.ι ''ᵁ W) ≤
          (j.opensRange ⊓ V).ι ''ᵁ
            (X.homOfLE (inf_le_right : j.opensRange ⊓ V ≤ V)) ⁻¹ᵁ W := by
        rw [Scheme.ι_image_homOfLE_eq_ι_image_inf]
        exact le_inf inf_le_right (le_inf inf_le_left
          (inf_le_right.trans (V.ι_image_le W)))
      have heq : (X.homOfLE (inf_le_right : j.opensRange ⊓ V ≤ V)).app W ≫
          X.presheaf.map (homOfLE e).op =
          X.presheaf.map (homOfLE (inf_le_right :
            j.opensRange ⊓ (V.ι ''ᵁ W) ≤ V.ι ''ᵁ W)).op := by
        rw [Scheme.homOfLE_app, ← Functor.map_comp]
        rfl
      haveI : Mono ((X.homOfLE (inf_le_right : j.opensRange ⊓ V ≤ V)).app W ≫
          X.presheaf.map (homOfLE e).op) := by
        rw [heq]
        exact hres _
      exact mono_of_mono _ (X.presheaf.map (homOfLE e).op)
    have hker : RingHom.ker
        ((X.homOfLE (inf_le_right : j.opensRange ⊓ V ≤ V)).app W).hom = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp
        ((ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp hm)
    exact ((X.homOfLE (inf_le_right : j.opensRange ⊓ V ≤ V)).ideal_ker_le W).trans
      hker.le hs

/-- A quasi-compact open subscheme is scheme-theoretically dense exactly when
its scheme-theoretic closure immersion is an isomorphism. -/
theorem schemeTheoreticallyDense_iff_isIso_schemeTheoreticClosureι
    (U : X.Opens) [QuasiCompact U.ι] :
    schemeTheoreticallyDense U ↔ IsIso (schemeTheoreticClosureι U) := by
  change schemeTheoreticallyDense U ↔ IsIso (U.ι.ker.subschemeι)
  rw [Scheme.isIso_subschemeι_iff_eq_bot,
    schemeTheoreticallyDense_iff_forall_isSchemeTheoreticallyDominant]
  constructor
  · intro h
    letI : IsSchemeTheoreticallyDominant
        (X.homOfLE (inf_le_right : U ⊓ ⊤ ≤ ⊤)) := h ⊤
    have hd : IsSchemeTheoreticallyDominant
        ((X.isoOfEq (inf_top_eq U)).inv ≫
          X.homOfLE (inf_le_right : U ⊓ ⊤ ≤ ⊤) ≫ X.topIso.hom) := inferInstance
    have hd' : IsSchemeTheoreticallyDominant U.ι := by
      simpa only [Scheme.isoOfEq_inv, Scheme.topIso_hom,
        Scheme.homOfLE_homOfLE, Scheme.homOfLE_ι] using hd
    exact hd'.ker_eq_bot
  · intro h V
    letI : IsSchemeTheoreticallyDominant U.ι := ⟨h⟩
    exact IsSchemeTheoreticallyDominant.of_isPullback (isPullback_opens_inf U V)

end

end AlgebraicGeometry
