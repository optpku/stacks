module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Descent
public import ReasLib.RingTheory.RingHom.FinitePresentation.FaithfullyFlat

/-!
# Descent of étale morphisms

This file records descent of étaleness along surjective étale morphisms of schemes and under
fppf precomposition.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Etale

/-- Use the affine ring-map certificate directly, independently of other
instances deriving flatness through regularity. -/
private theorem flat_from_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] : Flat f where
  flat_appLE {_} hU {_} hV e :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp (f.etale_appLE hU hV e)).1

private theorem affine_of_surjective_etale_comp
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    [IsAffine Y] [IsAffine S] [Surjective f] [Etale f] [Etale (f ≫ q)] : Etale q := by
  classical
  letI : Flat f := flat_from_etale f
  have hcover : (Set.univ : Set Y) ⊆ Set.range f := fun y _ ↦ f.surjective y
  obtain ⟨W : X.Opens, hW, hImage⟩ :=
    IsOpenMap.exists_opens_image_eq_of_prespectralSpace f.continuous f.isOpenMap
      hcover isOpen_univ isCompact_univ
  letI : CompactSpace W := isCompact_iff_compactSpace.mp hW
  obtain ⟨Z, r, hr, hrLocal, hZ⟩ :=
    W.toScheme.exists_hom_isAffine_of_isZariskiLocalAtSource @IsLocalIso
  letI : IsAffine Z := hZ
  letI : Surjective r := hr
  letI : IsLocalIso r := hrLocal
  letI : Etale r := IsLocalIso.le_of_isZariskiLocalAtSource @Etale _ _ r hrLocal
  haveI : Surjective (W.ι ≫ f) := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨x, hx, hxy⟩ := hImage.symm ▸ Set.mem_univ y
    exact ⟨⟨x, hx⟩, hxy⟩
  let c : Z ⟶ Y := r ≫ W.ι ≫ f
  letI : Surjective c := by dsimp [c]; infer_instance
  letI : Etale c := by dsimp [c]; infer_instance
  letI : Flat c := flat_from_etale c
  letI : Etale (c ≫ q) := by
    simpa only [c, CategoryTheory.Category.assoc] using
      (inferInstance : Etale (r ≫ W.ι ≫ (f ≫ q)))
  have hcomp : (c.appTop.hom.comp q.appTop.hom).Etale := by
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      (HasRingHomProperty.appTop @Etale (c ≫ q) inferInstance)
  have hff : c.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := c)).mp
      ⟨inferInstance, inferInstance⟩
  have het : c.appTop.hom.Etale := HasRingHomProperty.appTop @Etale c inferInstance
  exact (HasRingHomProperty.iff_of_isAffine (P := @Etale)).mpr
    (RingHom.Etale.of_comp_of_faithfullyFlat_of_etale hcomp hff het)

private theorem of_surjective_etale_comp
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    [Surjective f] [Etale f] [Etale (f ≫ q)] : Etale q := by
  constructor
  intro U hU V hV e
  letI : IsAffine U := hU
  letI : IsAffine V := hV
  let fV : (f ⁻¹ᵁ V).toScheme ⟶ V.toScheme := f ∣_ V
  let g : V.toScheme ⟶ U.toScheme := q.resLE U V e
  letI : Etale fV := by dsimp [fV]; infer_instance
  letI : Surjective fV :=
    IsZariskiLocalAtTarget.restrict (P := @Surjective) inferInstance V
  letI : Etale (fV ≫ g) := by
    dsimp [fV, g]
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_comp_resLE]
    infer_instance
  haveI : Etale g := affine_of_surjective_etale_comp fV g
  exact (RingHom.Etale.respectsIso.arrow_mk_iso_iff
    (arrowResLEAppIso q U V e)).mp (HasRingHomProperty.appTop @Etale g inferInstance)

/-- Étaleness descends under precomposition by a surjective, flat, locally finitely
presented morphism. -/
instance hasOfPrecompFppf :
    MorphismProperty.HasOfPrecompProperty
      (@Etale : MorphismProperty Scheme.{u})
      ((@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :
        MorphismProperty Scheme.{u}) := sorry

/-- In a commutative triangle `f ≫ q = p`, étaleness descends from `p` to `q` when `f` is
surjective, flat, and locally of finite presentation. -/
theorem of_comp_eq_of_fppf {X Y S : Scheme.{u}} (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ S)
    [Surjective f] [Flat f] [LocallyOfFinitePresentation f] [Etale p]
    (hcomm : f ≫ q = p) : Etale q := sorry

/-- If `f` is a surjective étale morphism, `f ≫ q` is étale, and `q` is locally of finite
presentation, then `q` is étale. -/
theorem of_comp_surjective {X Y S : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    [Surjective f] (hf : Etale f) (hfq : Etale (f ≫ q))
    (hq : LocallyOfFinitePresentation q) : Etale q := by
  letI := hf
  letI := hfq
  exact of_surjective_etale_comp f q

/-- In a commutative triangle `f ≫ q = p`, étaleness descends from `p` to `q`
along a surjective étale morphism `f`. -/
theorem of_comp_eq_of_surjective {X Y S : Scheme.{u}} (f : X ⟶ Y) (p : X ⟶ S)
    (q : Y ⟶ S) [Surjective f] [Etale f] [Etale p] (hcomm : f ≫ q = p) :
    Etale q := by
  haveI : Etale (f ≫ q) := hcomm.symm ▸ inferInstanceAs (Etale p)
  exact of_surjective_etale_comp f q

end AlgebraicGeometry.Etale
