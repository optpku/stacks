module

public import Mathlib.AlgebraicGeometry.Cover.Sigma
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocallyOfType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtSource.AffineDescent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic
public import ReasLib.RingTheory.Unramified.Locality

/-!
# Locality of unramified scheme morphisms

This file relates unramifiedness and G-unramifiedness to local properties of
the induced ring homomorphisms and records affine, cover, and restriction
criteria, including locality on the source for the étale precoverage.
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

private theorem unramified_ring_iff {R T : Type u} [CommRing R] [CommRing T]
    (φ : R →+* T) :
    φ.FormallyUnramified ∧ φ.FiniteType ↔ φ.Unramified := by
  letI := φ.toAlgebra
  change (Algebra.FormallyUnramified R T ∧ Algebra.FiniteType R T) ↔
    Algebra.Unramified R T
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.formallyUnramified, h.finiteType⟩⟩

private theorem gUnramified_ring_iff {R T : Type u} [CommRing R] [CommRing T]
    (φ : R →+* T) :
    φ.FormallyUnramified ∧ φ.FinitePresentation ↔ φ.GUnramified := by
  letI := φ.toAlgebra
  change (Algebra.FormallyUnramified R T ∧ Algebra.FinitePresentation R T) ↔
    Algebra.GUnramified R T
  constructor
  · rintro ⟨h₁, h₂⟩
    letI := h₁
    letI := h₂
    exact { toUnramified := {}, toFinitePresentation := h₂ }
  · intro h
    exact ⟨h.toUnramified.formallyUnramified, h.toFinitePresentation⟩

local instance : HasRingHomProperty (@Unramified : MorphismProperty Scheme.{u})
    RingHom.Unramified := by
  letI := HasRingHomProperty.inf (P := @FormallyUnramified) (P' := @LocallyOfFiniteType)
  apply HasRingHomProperty.copy (P := (@FormallyUnramified ⊓ @LocallyOfFiniteType))
    (Q := fun φ ↦ φ.FormallyUnramified ∧ φ.FiniteType)
  · ext X S f
    constructor
    · rintro ⟨h₁, h₂⟩
      exact { toFormallyUnramified := h₁, toLocallyOfFiniteType := h₂ }
    · intro h
      exact ⟨h.toFormallyUnramified, h.toLocallyOfFiniteType⟩
  · exact unramified_ring_iff

local instance : HasRingHomProperty (@GUnramified : MorphismProperty Scheme.{u})
    RingHom.GUnramified := by
  letI := HasRingHomProperty.inf (P := @FormallyUnramified) (P' := @LocallyOfFinitePresentation)
  apply HasRingHomProperty.copy (P := (@FormallyUnramified ⊓ @LocallyOfFinitePresentation))
    (Q := fun φ ↦ φ.FormallyUnramified ∧ φ.FinitePresentation)
  · ext X S f
    constructor
    · rintro ⟨h₁, h₂⟩
      exact { toFormallyUnramified := h₁, toLocallyOfFinitePresentation := h₂ }
    · intro h
      exact ⟨h.toFormallyUnramified, h.toLocallyOfFinitePresentation⟩
  · exact gUnramified_ring_iff

private theorem unramified_source :
    RingHom.StableUnderCompositionWithLocalizationAwaySource RingHom.Unramified := by
  intro R T A _ _ _ _ r _ φ h
  apply (unramified_ring_iff _).mp
  have h' := (unramified_ring_iff φ).mpr h
  exact ⟨(RingHom.FormallyUnramified.stableUnderComposition.stableUnderCompositionWithLocalizationAway
    RingHom.FormallyUnramified.holdsForLocalizationAway).1 T r φ h'.1,
    (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
    RingHom.finiteType_holdsForLocalizationAway).1 T r φ h'.2⟩

private theorem gUnramified_source :
    RingHom.StableUnderCompositionWithLocalizationAwaySource RingHom.GUnramified := by
  intro R T A _ _ _ _ r _ φ h
  apply (gUnramified_ring_iff _).mp
  have h' := (gUnramified_ring_iff φ).mpr h
  exact ⟨(RingHom.FormallyUnramified.stableUnderComposition.stableUnderCompositionWithLocalizationAway
    RingHom.FormallyUnramified.holdsForLocalizationAway).1 T r φ h'.1,
    (RingHom.finitePresentation_stableUnderComposition.stableUnderCompositionWithLocalizationAway
    RingHom.finitePresentation_holdsForLocalizationAway).1 T r φ h'.2⟩

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- A scheme morphism is unramified exactly when it is locally of type
`RingHom.Unramified`. -/
theorem unramified_iff_locallyOfType :
    Unramified f ↔ LocallyOfType RingHom.Unramified f := by
  rw [locallyOfType_iff_affineLocally RingHom.Unramified f
    (HasRingHomProperty.isLocal_ringHomProperty (@Unramified)) unramified_source]
  rw [← HasRingHomProperty.eq_affineLocally (@Unramified)]

/-- A scheme morphism is G-unramified exactly when it is locally of type
`RingHom.GUnramified`. -/
theorem gUnramified_iff_locallyOfType :
    GUnramified f ↔ LocallyOfType RingHom.GUnramified f := by
  rw [locallyOfType_iff_affineLocally RingHom.GUnramified f
    (HasRingHomProperty.isLocal_ringHomProperty (@GUnramified)) gUnramified_source]
  rw [← HasRingHomProperty.eq_affineLocally (@GUnramified)]

/-- Unramifiedness is detected on every map of sections induced by compatible
affine opens. -/
theorem unramified_iff_affineOpen_appLE_unramified :
    Unramified f ↔
      ∀ ⦃V : S.Opens⦄, IsAffineOpen V →
        ∀ ⦃U : X.Opens⦄, IsAffineOpen U → ∀ e : U ≤ f ⁻¹ᵁ V,
          RingHom.Unramified (f.appLE V U e).hom := by
  rw [HasRingHomProperty.eq_affineLocally (@Unramified),
    affineLocally_iff_forall_isAffineOpen]

/-- A scheme morphism is unramified exactly when it is unramified on open
covers of the target and the corresponding pullbacks. -/
theorem unramified_iff_exists_openCover :
    Unramified f ↔
      ∃ 𝒱 : S.OpenCover, ∀ j : 𝒱.I₀,
        ∃ 𝒰 : ((𝒱.pullback₁ f).X j).OpenCover,
          ∀ i : 𝒰.I₀, Unramified (𝒰.f i ≫ 𝒱.pullbackHom f j) := by
  constructor
  · intro hf
    refine ⟨Scheme.coverOfIsIso (P := @IsOpenImmersion) (𝟙 S), fun j ↦
      ⟨Scheme.coverOfIsIso (P := @IsOpenImmersion) (𝟙 _), fun i ↦ ?_⟩⟩
    exact IsZariskiLocalAtSource.comp
      ((IsZariskiLocalAtTarget.iff_of_openCover (P := @Unramified)
        (Scheme.coverOfIsIso (P := @IsOpenImmersion) (𝟙 S))).mp hf j) _
  · rintro ⟨𝒱, h⟩
    apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Unramified) 𝒱).mpr
    intro j
    obtain ⟨𝒰, h𝒰⟩ := h j
    exact (IsZariskiLocalAtSource.iff_of_openCover (P := @Unramified) 𝒰).mpr h𝒰

/-- A scheme morphism is unramified exactly when the induced section maps on
affine covers of the target and the corresponding pullbacks are unramified. -/
theorem unramified_iff_exists_affineOpenCover :
    Unramified f ↔
      ∃ 𝒱 : S.AffineOpenCover, ∀ j : 𝒱.I₀,
        ∃ 𝒰 : ((𝒱.openCover.pullback₁ f).X j).AffineOpenCover,
          ∀ i : 𝒰.I₀,
            RingHom.Unramified
              (((𝒰.f i ≫ 𝒱.openCover.pullbackHom f j).appTop).hom) := sorry

/-- Restriction to compatible open subschemes preserves unramifiedness. -/
instance unramified_resLE
    (U : X.Opens) (V : S.Opens) (e : U ≤ f ⁻¹ᵁ V) [Unramified f] :
    Unramified (f.resLE V U e) :=
  IsZariskiLocalAtSource.resLE e (inferInstanceAs (Unramified f))

/-- G-unramifiedness is detected on every map of sections induced by
compatible affine opens. -/
theorem gUnramified_iff_affineOpen_appLE_gUnramified :
    GUnramified f ↔
      ∀ ⦃V : S.Opens⦄, IsAffineOpen V →
        ∀ ⦃U : X.Opens⦄, IsAffineOpen U → ∀ e : U ≤ f ⁻¹ᵁ V,
          RingHom.GUnramified (f.appLE V U e).hom := by
  rw [HasRingHomProperty.eq_affineLocally (@GUnramified),
    affineLocally_iff_forall_isAffineOpen]

/-- A scheme morphism is G-unramified exactly when it is G-unramified on open
covers of the target and the corresponding pullbacks. -/
theorem gUnramified_iff_exists_openCover :
    GUnramified f ↔
      ∃ 𝒱 : S.OpenCover, ∀ j : 𝒱.I₀,
        ∃ 𝒰 : ((𝒱.pullback₁ f).X j).OpenCover,
          ∀ i : 𝒰.I₀, GUnramified (𝒰.f i ≫ 𝒱.pullbackHom f j) := by
  constructor
  · intro hf
    refine ⟨Scheme.coverOfIsIso (P := @IsOpenImmersion) (𝟙 S), fun j ↦
      ⟨Scheme.coverOfIsIso (P := @IsOpenImmersion) (𝟙 _), fun i ↦ ?_⟩⟩
    exact IsZariskiLocalAtSource.comp
      ((IsZariskiLocalAtTarget.iff_of_openCover (P := @GUnramified)
        (Scheme.coverOfIsIso (P := @IsOpenImmersion) (𝟙 S))).mp hf j) _
  · rintro ⟨𝒱, h⟩
    apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @GUnramified) 𝒱).mpr
    intro j
    obtain ⟨𝒰, h𝒰⟩ := h j
    exact (IsZariskiLocalAtSource.iff_of_openCover (P := @GUnramified) 𝒰).mpr h𝒰

/-- A scheme morphism is G-unramified exactly when the induced section maps on
affine covers of the target and the corresponding pullbacks are G-unramified. -/
theorem gUnramified_iff_exists_affineOpenCover :
    GUnramified f ↔
      ∃ 𝒱 : S.AffineOpenCover, ∀ j : 𝒱.I₀,
        ∃ 𝒰 : ((𝒱.openCover.pullback₁ f).X j).AffineOpenCover,
          ∀ i : 𝒰.I₀,
            RingHom.GUnramified
              (((𝒰.f i ≫ 𝒱.openCover.pullbackHom f j).appTop).hom) := sorry

/-- Restriction to compatible open subschemes preserves G-unramifiedness. -/
instance gUnramified_resLE
    (U : X.Opens) (V : S.Opens) (e : U ≤ f ⁻¹ᵁ V) [GUnramified f] :
    GUnramified (f.resLE V U e) :=
  IsZariskiLocalAtSource.resLE e (inferInstanceAs (GUnramified f))

-- Étale source descent reduces to affine faithfully flat descent of differentials,
-- then to a single surjective morphism obtained from the covering family.
private theorem formal_ring_descent {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    {φ : R →+* A} {ψ : A →+* B}
    (hc : (ψ.comp φ).FormallyUnramified) (hff : ψ.FaithfullyFlat) (het : ψ.Etale) :
    φ.FormallyUnramified := by
  algebraize [φ, ψ, ψ.comp φ]
  letI : Subsingleton (B ⊗[A] KaehlerDifferential R A) :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B).injective.subsingleton
  exact ⟨Module.FaithfullyFlat.lTensor_reflects_triviality A B _⟩

private theorem formal_affine_descent
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    [IsAffine Y] [IsAffine S] [Surjective f] [Etale f]
    [FormallyUnramified (f ≫ q)] : FormallyUnramified q := by
  classical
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
    have hy : y ∈ f '' (W : Set X) := hImage.symm ▸ Set.mem_univ y
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, hxy⟩
  let c : Z ⟶ Y := r ≫ W.ι ≫ f
  letI : Surjective c := by dsimp [c]; infer_instance
  letI : Etale c := by dsimp [c]; infer_instance
  letI : FormallyUnramified (c ≫ q) := by
    simpa only [c, Category.assoc] using
      (MorphismProperty.comp_mem (@FormallyUnramified) r (W.ι ≫ (f ≫ q))
        inferInstance (IsZariskiLocalAtSource.comp
          (inferInstanceAs (FormallyUnramified (f ≫ q))) W.ι))
  have hcomp : (c.appTop.hom.comp q.appTop.hom).FormallyUnramified := by
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] using
      (HasRingHomProperty.appTop @FormallyUnramified (c ≫ q) inferInstance)
  have hff : c.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := c)).mp
      ⟨inferInstance, inferInstance⟩
  have het : c.appTop.hom.Etale := HasRingHomProperty.appTop @Etale c inferInstance
  exact (HasRingHomProperty.iff_of_isAffine (P := @FormallyUnramified)).mpr
    (formal_ring_descent hcomp hff het)

private theorem formal_descent
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    [Surjective f] [Etale f] [FormallyUnramified (f ≫ q)] :
    FormallyUnramified q := by
  constructor
  intro U hU V hV e
  letI : IsAffine U := hU
  letI : IsAffine V := hV
  let fV : (f ⁻¹ᵁ V).toScheme ⟶ V.toScheme := f ∣_ V
  let g : V.toScheme ⟶ U.toScheme := q.resLE U V e
  letI : Etale fV := by dsimp [fV]; infer_instance
  letI : Surjective fV :=
    IsZariskiLocalAtTarget.restrict (P := @Surjective) inferInstance V
  letI : FormallyUnramified (fV ≫ g) := by
    dsimp [fV, g]
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_comp_resLE]
    exact IsZariskiLocalAtSource.resLE _ (inferInstanceAs (FormallyUnramified (f ≫ q)))
  haveI : FormallyUnramified g := formal_affine_descent fV g
  exact (RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
    (arrowResLEAppIso q U V e)).mp
    (HasRingHomProperty.appTop @FormallyUnramified g inferInstance)

private theorem formal_source_local :
    MorphismProperty.IsLocalAtSource (@FormallyUnramified : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage := by
  letI : Precoverage.Small.{u} Scheme.etalePrecoverage :=
    inferInstanceAs (Precoverage.Small.{u} (Scheme.precoverage @Etale))
  apply MorphismProperty.IsLocalAtSource.mk_of_small.{u, u, u + 1}
  · intro X Y f 𝒰 hf i
    letI : Etale (𝒰.f i) := Scheme.Cover.map_prop (P := @Etale) 𝒰 i
    exact MorphismProperty.comp_mem (@FormallyUnramified) _ _ inferInstance hf
  · intro X Y f 𝒰 h
    let c : (∐ 𝒰.X) ⟶ X := Sigma.desc 𝒰.f
    letI : Etale c := IsZariskiLocalAtSource.sigmaDesc (fun i ↦ Scheme.Cover.map_prop (P := @Etale) 𝒰 i)
    letI : Surjective c := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨i, y, rfl⟩ := Scheme.Cover.exists_eq (K := Scheme.precoverage @Etale) 𝒰 x
      exact ⟨Sigma.ι 𝒰.X i y, by
        rw [← Scheme.Hom.comp_apply]
        simp only [c, Sigma.ι_desc]⟩
    letI : FormallyUnramified (c ≫ f) := by
      rw [IsZariskiLocalAtSource.iff_of_openCover (P := @FormallyUnramified)
        (sigmaOpenCover 𝒰.X)]
      intro i
      change 𝒰.I₀ at i
      change FormallyUnramified (Sigma.ι 𝒰.X i ≫ (c ≫ f))
      rw [← Category.assoc]
      rw [show Sigma.ι 𝒰.X i ≫ c = 𝒰.f i from Sigma.ι_desc 𝒰.f i]
      exact h i
    exact formal_descent c f
private theorem presentation_source_local :
    MorphismProperty.IsLocalAtSource
      (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage := by
  letI : Precoverage.Small.{u} Scheme.etalePrecoverage :=
    inferInstanceAs (Precoverage.Small.{u} (Scheme.precoverage @Etale))
  apply MorphismProperty.IsLocalAtSource.mk_of_small.{u, u, u + 1}
  · intro X Y f 𝒰 hf i
    letI : Etale (𝒰.f i) := Scheme.Cover.map_prop (P := @Etale) 𝒰 i
    exact MorphismProperty.comp_mem (@LocallyOfFinitePresentation) _ _ inferInstance hf
  · intro X Y f 𝒰 h
    let c : (∐ 𝒰.X) ⟶ X := Sigma.desc 𝒰.f
    letI : Etale c := IsZariskiLocalAtSource.sigmaDesc (fun i ↦ Scheme.Cover.map_prop (P := @Etale) 𝒰 i)
    letI : Surjective c := by
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨i, y, rfl⟩ := Scheme.Cover.exists_eq (K := Scheme.precoverage @Etale) 𝒰 x
      exact ⟨Sigma.ι 𝒰.X i y, by
        rw [← Scheme.Hom.comp_apply]
        simp only [c, Sigma.ι_desc]⟩
    letI : LocallyOfFinitePresentation (c ≫ f) := by
      rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation)
        (sigmaOpenCover 𝒰.X)]
      intro i
      change 𝒰.I₀ at i
      change LocallyOfFinitePresentation (Sigma.ι 𝒰.X i ≫ (c ≫ f))
      rw [← Category.assoc]
      rw [show Sigma.ι 𝒰.X i ≫ c = 𝒰.f i from Sigma.ι_desc 𝒰.f i]
      exact h i
    exact LocallyOfFinitePresentation.of_comp_eq_of_surjective_etale c (c ≫ f) f rfl

private theorem g_source_local :
    MorphismProperty.IsLocalAtSource (@GUnramified : MorphismProperty Scheme.{u})
      Scheme.etalePrecoverage := by
  have heq : (@GUnramified : MorphismProperty Scheme.{u}) =
      ((@FormallyUnramified ⊓ @LocallyOfFinitePresentation) :
        MorphismProperty Scheme.{u}) := by
    ext X Y f
    exact ⟨fun h ↦ ⟨h.toFormallyUnramified, h.toLocallyOfFinitePresentation⟩,
      fun h ↦ { toFormallyUnramified := h.1, toLocallyOfFinitePresentation := h.2 }⟩
  rw [heq]
  letI := formal_source_local
  letI := presentation_source_local
  infer_instance
end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Unramified

/-- Unramifiedness of scheme morphisms is local on the source for the étale precoverage. -/
instance isLocalAtSourceEtale :
    CategoryTheory.MorphismProperty.IsLocalAtSource
      (@AlgebraicGeometry.Unramified :
        CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{u})
      AlgebraicGeometry.Scheme.etalePrecoverage := sorry

end AlgebraicGeometry.Unramified

namespace AlgebraicGeometry.GUnramified

/-- G-unramifiedness of scheme morphisms is local on the source for the étale precoverage. -/
instance isLocalAtSourceEtale :
    CategoryTheory.MorphismProperty.IsLocalAtSource
      (@AlgebraicGeometry.GUnramified :
        CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{u})
      AlgebraicGeometry.Scheme.etalePrecoverage :=
  Scheme.Hom.g_source_local

end AlgebraicGeometry.GUnramified
