module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation.SupportedKoszul
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Characterization

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.OpenSubspace.BaseChange
open RingedSpace.ModuleDerived.Koszul
open RingedSpace.OpenSubspace.Pushforward
open KoszulComplex.PowerTower
open AlgebraicGeometry.Scheme.PrincipalOpenCech
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

open SupportedKoszul

attribute [local instance] RingedSpace.OpenSubspace.Restriction.additive
  RingedSpace.OpenSubspace.Restriction.preservesFiniteLimits
  RingedSpace.OpenSubspace.Restriction.preservesFiniteColimits

/-- Reindexing all source shifts through the canonical shift adjunction. -/
theorem localization_shift_hom_subsingleton_of_target
    {C : Type u} [Category.{u, u} C] [HasShift C ℤ]
    {K E : C} (h : ∀ n : ℤ, Subsingleton (K ⟶ E⟦n⟧)) :
    ∀ n : ℤ, Subsingleton (K⟦n⟧ ⟶ E) := by
  intro n
  let e := (shiftEquiv' C n (-n) (add_neg_cancel n)).toAdjunction.homEquiv K E
  exact e.subsingleton_congr.mpr (h (-n))

/-- Reindexing target shifts through the same canonical shift adjunction. -/
theorem localization_shift_hom_subsingleton_of_source
    {C : Type u} [Category.{u, u} C] [HasShift C ℤ]
    {K E : C} (h : ∀ n : ℤ, Subsingleton (K⟦n⟧ ⟶ E)) :
    ∀ n : ℤ, Subsingleton (K ⟶ E⟦n⟧) := by
  intro n
  let e := (shiftEquiv' C (-n) n (neg_add_cancel n)).toAdjunction.homEquiv K E
  exact e.subsingleton_congr.mp (h (-n))

/-- The specified extension-by-zero comparison transports all source-shift Hom
subsingleton conditions from the supported Koszul direct image to its chart restriction. -/
theorem localization_chart_hom_subsingleton_of_supported
    {X : Scheme.{u}} (U V : X.Opens) [IsAffine V.toScheme]
    (hcover : U ⊔ V = ⊤) {r : ℕ} (f : Fin r → Γ(V.toScheme, ⊤))
    (hf : openSubset f = V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U))
    (E : ModuleDerived X.toRingedSpace)
    (horth : ∀ n : ℤ, Subsingleton
      (((RingedSpace.modulePushforwardFromOpenDerived V).obj
        (chartKoszul V.toScheme f))⟦n⟧ ⟶ E)) :
    ∀ n : ℤ, Subsingleton
      ((chartKoszul V.toScheme f)⟦n⟧ ⟶
        (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).obj E) := by
  intro n
  exact (hom_subsingleton_iff U V hcover f hf E n).mp (horth n)

/-- The canonical affine chart adjunction transports the supported Koszul
orthogonality to all shifts of the actual affine Koszul object. This only uses
ambient derived modules; no quasicoherent preimage is selected. -/
theorem localization_affine_hom_subsingleton_of_supported
    {X : Scheme.{u}} (U V : X.Opens) [IsAffine V.toScheme]
    (hcover : U ⊔ V = ⊤) {r : ℕ} (f : Fin r → Γ(V.toScheme, ⊤))
    (hf : openSubset f = V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U))
    (E : ModuleDerived X.toRingedSpace)
    (horth : ∀ n : ℤ, Subsingleton
      (((RingedSpace.modulePushforwardFromOpenDerived V).obj
        (chartKoszul V.toScheme f))⟦n⟧ ⟶ E)) :
    ∀ n : ℤ, Subsingleton
      (((affineDerivedTilde Γ(V.toScheme, ⊤)).obj (derivedStage f 0))⟦n⟧ ⟶
        (moduleDerivedPushforward V.toScheme.isoSpec.hom.toShHom).obj
          ((moduleRestrictionToOpenDerived X.toRingedSpace V).obj E)) := by
  let K := (affineDerivedTilde Γ(V.toScheme, ⊤)).obj (derivedStage f 0)
  let F := modulePullbackDerived V.toScheme.isoSpec.hom.toShHom
  letI : F.CommShift ℤ := modulePullbackDerived.commShift V.toScheme.isoSpec.hom.toShHom
  let EV := (moduleRestrictionToOpenDerived X.toRingedSpace V).obj E
  have hchart := localization_chart_hom_subsingleton_of_supported U V hcover f hf E horth
  intro n
  have hshift : Subsingleton (F.obj (K⟦n⟧) ⟶ EV) :=
    (Iso.homCongr ((F.commShiftIso n).app K) (Iso.refl EV)).subsingleton_congr.mpr
      (hchart n)
  exact ((moduleDerivedAdjunction V.toScheme.isoSpec.hom.toShHom).homEquiv
    (K⟦n⟧) EV).subsingleton_congr.mp hshift

/-- The affine unit calculation, for the specified direct image along
`isoSpec`. Quasicoherence only fills the property field of the displayed
object; its underlying derived module is the canonical direct image. -/
theorem localization_affine_pushforward_unit_isIso_of_supported
    {X : Scheme.{u}} (U V : X.Opens) [IsAffine V.toScheme]
    (hcover : U ⊔ V = ⊤) {r : ℕ} (f : Fin r → Γ(V.toScheme, ⊤))
    (hf : openSubset f = V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U))
    (E : ModuleDerived.Quasicoherent X)
    (horth : ∀ n : ℤ, Subsingleton
      ((RingedSpace.modulePushforwardFromOpenDerived V).obj
        (chartKoszul V.toScheme f) ⟶ E.obj⟦n⟧)) :
    IsIso ((derivedAdjunction (Spec (CommRingCat.of Γ(V.toScheme, ⊤))).toRingedSpace
      (openSubset f)).unit.app
        ((moduleDerivedPushforward V.toScheme.isoSpec.hom.toShHom).obj
          ((moduleRestrictionToOpenDerived X.toRingedSpace V).obj E.obj))) := by
  let Eaff : ModuleDerived.Quasicoherent (Spec (CommRingCat.of Γ(V.toScheme, ⊤))) :=
    ⟨(moduleDerivedPushforward V.toScheme.isoSpec.hom.toShHom).obj
        ((moduleRestrictionToOpenDerived X.toRingedSpace V).obj E.obj), by
      apply pushforwardCohomologyIn.mapsTo_of_isIso V.toScheme.isoSpec.hom
      exact openRestriction_quasicoherent X V E.obj E.property⟩
  apply (openUnit_isIso_iff_koszulHom_subsingleton f Eaff).mpr
  exact localization_affine_hom_subsingleton_of_supported U V hcover f hf E.obj
    (localization_shift_hom_subsingleton_of_target horth)

/-- The ambient restriction unit is recovered from the specified base-change equation.
The comparison and the square are the canonical maps from `BaseChange.Derived`; no arbitrary
isomorphism is supplied. -/
theorem localization_affine_restriction_unit_isIso_of_comparisons
    {X : Scheme.{u}} (U V : X.Opens)
    (E : ModuleDerived.Quasicoherent X)
    (hlocal : IsIso
      ((moduleDerivedAdjunction
        (restrictedMorphismToOpen (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V)).unit.app
        ((moduleRestrictionToOpenDerived X.toRingedSpace V).obj E.obj)))
    (hcomparison : IsIso ((derivedCanonicalComparison
      (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V).app
        ((modulePullbackDerived (X.toRingedSpace.ofRestrict U.isOpenEmbedding)).obj E.obj)))
    (hsquare : IsIso ((derivedPullbackSquare
      (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V).app E.obj)) :
    IsIso ((moduleRestrictionToOpenDerived X.toRingedSpace V).map
      ((moduleDerivedAdjunction
        (X.toRingedSpace.ofRestrict U.isOpenEmbedding)).unit.app E.obj)) := by
  haveI : IsIso ((moduleDerivedAdjunction
      (restrictedMorphismToOpen (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V)).unit.app
      ((moduleRestrictionToOpenDerived X.toRingedSpace V).obj E.obj)) := hlocal
  haveI : IsIso ((derivedCanonicalComparison
      (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V).app
        ((modulePullbackDerived (X.toRingedSpace.ofRestrict U.isOpenEmbedding)).obj E.obj)) :=
    hcomparison
  haveI : IsIso ((derivedPullbackSquare
      (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V).app E.obj) := hsquare
  have hlocalMap : IsIso ((moduleDerivedPushforward
      (restrictedMorphismToOpen (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V)).map
        ((derivedPullbackSquare
          (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V).app E.obj)) :=
    Functor.map_isIso _ _
  letI : IsIso ((moduleDerivedPushforward
      (restrictedMorphismToOpen (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V)).map
        ((derivedPullbackSquare
          (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V).app E.obj)) := hlocalMap
  have hlocalComp : IsIso ((moduleDerivedAdjunction
      (restrictedMorphismToOpen (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V)).unit.app
      ((moduleRestrictionToOpenDerived X.toRingedSpace V).obj E.obj) ≫
      (moduleDerivedPushforward
        (restrictedMorphismToOpen (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V)).map
        ((derivedPullbackSquare
          (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V).app E.obj)) :=
    IsIso.comp_isIso' hlocal hlocalMap
  haveI : IsIso ((moduleRestrictionToOpenDerived X.toRingedSpace V).map
      ((moduleDerivedAdjunction
        (X.toRingedSpace.ofRestrict U.isOpenEmbedding)).unit.app E.obj) ≫
      (derivedCanonicalComparison
        (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V).app
        ((modulePullbackDerived
          (X.toRingedSpace.ofRestrict U.isOpenEmbedding)).obj E.obj)) := by
    rw [derivedOpenCanonicalComparison_unit X.toRingedSpace U V E.obj]
    exact hlocalComp
  have hfc0 : IsIso ((moduleRestrictionToOpenDerived X.toRingedSpace V).map
      ((moduleDerivedAdjunction
        (X.toRingedSpace.ofRestrict U.isOpenEmbedding)).unit.app E.obj) ≫
      (derivedCanonicalComparison
        (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V).app
        ((modulePullbackDerived
          (X.toRingedSpace.ofRestrict U.isOpenEmbedding)).obj E.obj)) := by
    infer_instance
  let f := (moduleRestrictionToOpenDerived X.toRingedSpace V).map
      ((moduleDerivedAdjunction
        (X.toRingedSpace.ofRestrict U.isOpenEmbedding)).unit.app E.obj)
  let c := (derivedCanonicalComparison
      (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V).app
        ((modulePullbackDerived
          (X.toRingedSpace.ofRestrict U.isOpenEmbedding)).obj E.obj)
  have hc : IsIso c := by
    simpa only [c] using hcomparison
  have hfc : IsIso (f ≫ c) := by
    simpa only [f, c] using hfc0
  letI : IsIso c := hc
  letI : IsIso (f ≫ c) := hfc
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ f c hc hfc

set_option backward.isDefEq.respectTransparency false in
/-- For an open immersion the two specified base-change maps are already
invertible. Thus the ambient conclusion needs only the local unit calculation. -/
theorem localization_ambient_unit_isIso_of_local
    {X : Scheme.{u}} (U V : X.Opens)
    (E : ModuleDerived.Quasicoherent X)
    (hlocal : IsIso
      ((moduleDerivedAdjunction
        (restrictedMorphismToOpen (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V)).unit.app
        ((moduleRestrictionToOpenDerived X.toRingedSpace V).obj E.obj))) :
    IsIso ((moduleRestrictionToOpenDerived X.toRingedSpace V).map
      ((moduleDerivedAdjunction
        (X.toRingedSpace.ofRestrict U.isOpenEmbedding)).unit.app E.obj)) := by
  letI := derivedCanonicalComparison_isIso
    (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V
  letI : IsIso (derivedPullbackSquare
      (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V) :=
    openImmersion_derivedPullbackSquare_isIso U.ι V
  exact localization_affine_restriction_unit_isIso_of_comparisons U V E hlocal
    (by infer_instance)
    (NatIso.isIso_app_of_isIso
      (derivedPullbackSquare (X.toRingedSpace.ofRestrict U.isOpenEmbedding) V) E.obj)

set_option backward.isDefEq.respectTransparency false in
/-- Supported Koszul orthogonality implies invertibility of the restriction
of the specified ambient unit. All chart and base-change comparisons are the
canonical ones. -/
theorem localization_affine_restriction_unit_isIso
    {X : Scheme.{u}} (U V : X.Opens) [IsAffine V.toScheme]
    (hcover : U ⊔ V = ⊤) {r : ℕ} (f : Fin r → Γ(V.toScheme, ⊤))
    (hf : openSubset f = V.toScheme.isoSpec.inv ⁻¹ᵁ (V.ι ⁻¹ᵁ U))
    (E : ModuleDerived.Quasicoherent X)
    (horth : ∀ n : ℤ, Subsingleton
      ((RingedSpace.modulePushforwardFromOpenDerived V).obj
        (chartKoszul V.toScheme f) ⟶ E.obj⟦n⟧)) :
    IsIso ((moduleRestrictionToOpenDerived X.toRingedSpace V).map
      ((moduleDerivedAdjunction
        (X.toRingedSpace.ofRestrict U.isOpenEmbedding)).unit.app E.obj)) := by
  let EV := (moduleRestrictionToOpenDerived X.toRingedSpace V).obj E.obj
  have hSpec := localization_affine_pushforward_unit_isIso_of_supported
    U V hcover f hf E horth
  have hV := openUnit_isIso_of_isoPushforward V.toScheme.isoSpec (openSubset f) EV hSpec
  have hpre : V.toScheme.isoSpec.hom ⁻¹ᵁ openSubset f = V.ι ⁻¹ᵁ U := by
    rw [hf]
    ext x
    change (V.toScheme.isoSpec.inv (V.toScheme.isoSpec.hom x) ∈ V.ι ⁻¹ᵁ U) ↔ _
    simp
  rw [hpre] at hV
  have hrange : (U.ι ∣_ V).opensRange = V.ι ⁻¹ᵁ U := by
    ext x
    change (∃ y : U.ι ⁻¹ᵁ V, (U.ι ∣_ V) y = x) ↔ x.val ∈ U
    constructor
    · rintro ⟨y, rfl⟩
      rw [morphismRestrict_base_coe]
      exact y.val.property
    · intro hx
      refine ⟨⟨⟨x.val, hx⟩, x.property⟩, ?_⟩
      apply Subtype.ext
      exact morphismRestrict_base_coe U.ι V _
  rw [← hrange] at hV
  have hlocal := openImmersion_unit_isIso_of_openUnit (U.ι ∣_ V) EV hV
  rw [morphismRestrict_toShHom] at hlocal
  exact localization_ambient_unit_isIso_of_local U V E hlocal


set_option backward.isDefEq.respectTransparency false in
/-- The specified ambient open-immersion unit is invertible after restriction
back to its domain. -/
theorem localization_restriction_unit_isIso
    {X : Scheme.{u}} (U : X.Opens) (E : ModuleDerived X.toRingedSpace) :
    IsIso ((moduleRestrictionToOpenDerived X.toRingedSpace U).map
      ((moduleDerivedAdjunction U.ι.toShHom).unit.app E)) := by
  letI := OpenImmersion.exactPullback_preservesFiniteLimits U.ι
  let b := moduleDerivedAdjunction U.ι.toShHom
  let β : modulePullbackDerived U.ι.toShHom ≅
      moduleRestrictionToOpenDerived X.toRingedSpace U :=
    (exactPullbackComparison U.ι.toShHom).symm
  let a := derivedAdjunction X.toRingedSpace U
  letI : (modulePushforwardFromOpenDerived U).Full :=
    a.fullyFaithfulROfIsIsoCounit.full
  letI : (modulePushforwardFromOpenDerived U).Faithful :=
    a.fullyFaithfulROfIsIsoCounit.faithful
  let d := (b.ofNatIsoLeft β).rightAdjointUniq a
  letI : (moduleDerivedPushforward U.ι.toShHom).Full := Functor.Full.of_iso d.symm
  letI : (moduleDerivedPushforward U.ι.toShHom).Faithful := Functor.Faithful.of_iso d.symm
  haveI : IsIso ((modulePullbackDerived U.ι.toShHom).map (b.unit.app E)) :=
    by infer_instance
  haveI : IsIso ((moduleRestrictionToOpenDerived X.toRingedSpace U).map
      (b.unit.app E) ≫ β.inv.app _) := by
    rw [β.inv.naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (β.inv.app _)

set_option backward.isDefEq.respectTransparency false in
/-- The actual supported Koszul direct image tests whether the specified
localization unit is invertible for a two-open cover. -/
theorem exists_perfect_localization_generator_of_affine_cover
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (U V : X.Opens) [QuasiCompact U.ι] (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) :
    ∃ K' : ModuleDerived.Quasicoherent X,
      RingedSpace.ModuleDerived.IsPerfect K'.obj ∧
      ∀ E : ModuleDerived.Quasicoherent X,
        (∀ n : ℤ, Subsingleton (K' ⟶ E⟦n⟧)) →
        IsIso ((pullbackPushforwardAdjunction U.ι).unit.app E) := by
  letI : IsAffine V.toScheme := hV
  have hU : IsCompact (U : Set X) := by
    have hc : IsCompact (Set.univ : Set U) := by
      simpa using U.ι.isCompact_preimage (U := ⊤) isCompact_univ
    exact isCompact_iff_compactSpace.mpr ⟨hc⟩
  obtain ⟨r, f, hf, K, K', hK, hK', _hs, hp, _hh⟩ :=
    exists_supportedKoszul U V hU hcover
  subst K
  subst K'
  let P : ModuleDerived.Quasicoherent X := ⟨_,
    ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty hp.isPseudoCoherent⟩
  refine ⟨P, hp, ?_⟩
  intro E horth
  have hamb : ∀ n : ℤ, Subsingleton (P.obj ⟶ E.obj⟦n⟧) := by
    intro n
    let e : (P ⟶ E⟦n⟧) ≃ (P.obj ⟶ (E⟦n⟧).obj) :=
      (ModuleDerived.quasicoherentProperty X).fullyFaithfulι.homEquiv
    have h := e.subsingleton_congr.mp (horth n)
    exact ((Iso.refl P.obj).homCongr
      (((inclusion X).commShiftIso n).app E)).subsingleton_congr.mp h
  have hVunit := localization_affine_restriction_unit_isIso U V hcover f hf E hamb
  have hUunit := localization_restriction_unit_isIso U E.obj
  let O : Bool → X.Opens := fun i ↦ if i then U else V
  have hO : IsOpenCover O := by
    apply top_le_iff.mp
    intro x _
    have hx : x ∈ U ⊔ V := by rw [hcover]; trivial
    rcases hx with hx | hx
    · exact Opens.mem_iSup.mpr ⟨true, hx⟩
    · exact Opens.mem_iSup.mpr ⟨false, hx⟩
  have hi : IsIso ((moduleDerivedAdjunction U.ι.toShHom).unit.app E.obj) :=
    RingedSpace.ModuleDerived.isIso_of_restrict_isIso O hO _
      (fun i ↦ by cases i <;> assumption)
  haveI : IsIso ((inclusion X).map
      ((pullbackPushforwardAdjunction U.ι).unit.app E)) := by
    change IsIso (((pullbackPushforwardAdjunction U.ι).unit.app E).hom)
    rw [pullbackPushforwardAdjunction_unit_hom]
    exact hi
  exact isIso_of_reflects_iso _ (inclusion X)

end AlgebraicGeometry.Scheme.DerivedQCoh
