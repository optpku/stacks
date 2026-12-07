module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic

/-!
# Smooth morphisms at a point

This module gives affine-neighborhood and smooth-locus criteria for a scheme
morphism to be smooth at a point.
-/

@[expose] public section

open scoped AlgebraicGeometry
open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A smooth coordinate-ring map becomes standard smooth after shrinking the
source around a prescribed point, without changing the affine target. -/
theorem exists_standardSmooth_affineChart_of_smooth_appLE
    (x : X) (V : S.affineOpens) (U : X.affineOpens)
    (hxU : x ∈ (U : X.Opens)) (e : U ≤ f ⁻¹ᵁ V)
    (hf : (f.appLE V U e).hom.Smooth) :
    ∃ W : X.affineOpens, x ∈ (W : X.Opens) ∧
      ∃ e' : W ≤ f ⁻¹ᵁ V, StandardSmooth (f.resLE V W e') := by
  obtain ⟨s, hs, hstd⟩ :=
    (RingHom.locally_iff_isLocalization RingHom.isStandardSmooth_respectsIso _).mp
      hf.locally_isStandardSmooth
  have hx : x ∈ (⨆ r ∈ s, X.basicOpen r) :=
    (iSup_basicOpen_of_span_eq_top (X := X) U.1 (s : Set Γ(X, U)) hs).symm ▸ hxU
  obtain ⟨r, hr, hxr⟩ : ∃ r ∈ s, x ∈ X.basicOpen r := by simpa using hx
  let e' : X.basicOpen r ≤ f ⁻¹ᵁ V := (X.basicOpen_le r).trans e
  refine ⟨⟨X.basicOpen r, U.2.basicOpen r⟩, hxr, e', ?_⟩
  haveI := U.2.isLocalization_basicOpen r
  have hring : (f.appLE V (X.basicOpen r) e').hom.IsStandardSmooth := by
    rw [← f.appLE_map e (homOfLE (X.basicOpen_le r)).op]
    exact hstd r hr _
  letI : (RingHom.toMorphismProperty @RingHom.IsStandardSmooth).RespectsIso :=
    RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.isStandardSmooth_respectsIso
  exact (MorphismProperty.arrow_mk_iso_iff
    (RingHom.toMorphismProperty @RingHom.IsStandardSmooth)
    (arrowResLEAppIso f V (X.basicOpen r) e')).mpr hring

/-- Given an affine neighborhood `V` of `f x`, a morphism is smooth at `x`
exactly when some affine neighborhood of `x` restricts to a standard smooth
morphism over `V`. -/
theorem smoothAt_iff_exists_standardSmooth_affineChart_over
    (x : X) (V : S.affineOpens) (hxV : f x ∈ (V : S.Opens)) :
    f.SmoothAt x ↔
      ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧
        ∃ e : U ≤ f ⁻¹ᵁ V,
          StandardSmooth (f.resLE V U e) := by
  constructor
  · rintro ⟨V₀, U₀, hxU₀, e₀, hf⟩
    obtain ⟨r, s, hxs, e, hsmooth⟩ :=
      exists_basicOpen_le_appLE_of_appLE_of_isAffine
        (P := @RingHom.Smooth)
        RingHom.Smooth.propertyIsLocal.StableUnderCompositionWithLocalizationAwayTarget
        RingHom.Smooth.propertyIsLocal.localizationAwayPreserves
        x V V₀ U₀ U₀ hxU₀ hxU₀ e₀ hf hxV
    let e' : X.basicOpen s ≤ f ⁻¹ᵁ V :=
      e.trans (f.preimage_mono (S.basicOpen_le r))
    haveI := V.2.isLocalization_basicOpen r
    have hbase : (algebraMap Γ(S, V) Γ(S, S.basicOpen r)).Smooth :=
      RingHom.Smooth.holdsForLocalizationAway _ r
    have hsmooth' : (f.appLE V (X.basicOpen s) e').hom.Smooth := by
      rw [← f.map_appLE e (homOfLE (S.basicOpen_le r)).op]
      exact hbase.comp hsmooth
    exact f.exists_standardSmooth_affineChart_of_smooth_appLE x V
      ⟨X.basicOpen s, U₀.2.basicOpen s⟩ hxs e' hsmooth'
  · rintro ⟨U, hxU, e, hstd⟩
    refine ⟨V, U, hxU, e, ?_⟩
    letI : (RingHom.toMorphismProperty @RingHom.IsStandardSmooth).RespectsIso :=
      RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.isStandardSmooth_respectsIso
    exact ((MorphismProperty.arrow_mk_iso_iff
      (RingHom.toMorphismProperty @RingHom.IsStandardSmooth)
      (arrowResLEAppIso f V U e)).mp hstd).smooth

/-- Over an affine target, a smooth morphism has a standard smooth affine
open chart through every point. The chart map is the actual open inclusion
followed by the original morphism. -/
theorem exists_standardSmooth_affineChart [IsAffine S] [Smooth f] (x : X) :
    ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ StandardSmooth (U.1.ι ≫ f) := by
  let V : S.affineOpens := ⟨⊤, isAffineOpen_top S⟩
  obtain ⟨U₀, hU₀, hxU₀, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    X.isBasis_affineOpens (TopologicalSpace.Opens.mem_top x)
  obtain ⟨U, hxU, e, hstd⟩ :=
    f.exists_standardSmooth_affineChart_of_smooth_appLE x
      V ⟨U₀, hU₀⟩ hxU₀ (by simp [V])
      (f.smooth_appLE (isAffineOpen_top S) hU₀ (by simp))
  refine ⟨U, hxU, ?_⟩
  change (f.resLE V U e).appTop.hom.IsStandardSmooth at hstd
  change (U.1.ι ≫ f).appTop.hom.IsStandardSmooth
  rw [← f.resLE_comp_ι e, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
  letI : IsIso V.1.ι := inferInstanceAs (IsIso S.topIso.hom)
  letI : IsIso V.1.ι.appTop := Scheme.Γ.map_isIso V.1.ι.op
  exact (RingHom.isStandardSmooth_respectsIso.cancel_left_isIso _ _).mpr hstd

/-- For a locally finitely presented morphism, smoothness at a point is
equivalent to membership in its smooth locus. -/
theorem smoothAt_iff_mem_smoothLocus [LocallyOfFinitePresentation f] (x : X) :
    f.SmoothAt x ↔ x ∈ f.smoothLocus := sorry

/-- Given an affine neighborhood `V` of `f x`, a point belongs to the smooth
locus exactly when some affine neighborhood of it restricts to a standard
smooth morphism over `V`. -/
theorem mem_smoothLocus_iff_exists_standardSmooth_affineChart_over
    [LocallyOfFinitePresentation f]
    (x : X) (V : S.affineOpens) (hxV : f x ∈ (V : S.Opens)) :
    x ∈ f.smoothLocus ↔
      ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧
        ∃ e : U ≤ f ⁻¹ᵁ V,
          StandardSmooth (f.resLE V U e) := by
  rw [← f.smoothAt_iff_mem_smoothLocus x]
  exact f.smoothAt_iff_exists_standardSmooth_affineChart_over x V hxV

end AlgebraicGeometry.Scheme.Hom
