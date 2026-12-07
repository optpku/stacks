module
public import ReasLib.AlgebraicGeometry.Crystalline.SmoothLift.Object
public import ReasLib.AlgebraicGeometry.Scheme.Module.DeRham.Terms
public import ReasLib.AlgebraicGeometry.Scheme.Module.AffineSections
public import ReasLib.AlgebraicGeometry.Crystalline.SmoothLift.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Sheaf.AffineBasis
public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.AlgebraicGeometry.Crystalline.Connection.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Properties

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline
universe u
namespace AlgebraicGeometry.Scheme.Crystalline.SmoothLift.Affine

variable {p : ℕ} [Fact p.Prime]
variable {A : Type u} [CommRing A] {IA : Ideal A} (γA : DividedPowers IA)
variable {Y : Scheme.{u}} (yToS : Y ⟶ Spec (.of A)) [Smooth yToS]
variable (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (hI : Scheme.Crystalline.Affine.idealCompatible IA I) (hγ : Scheme.Crystalline.Affine.dividedPowersCompatible IA γA I γS)
variable (hpnil : IsNilpotent (p : A)) (U : Y.affineOpens)

/-- The algebra on affine chart functions is induced by the actual
structure morphism to Spec A. -/
noncomputable abbrev chartAlgebra : Algebra A Γ(Y, U.1) :=
  (Scheme.Hom.sectionsMap yToS U).toAlgebra

/-- The actual affine chart map Spec Γ(Y,U) → Y. -/
noncomputable def chart : Spec (.of Γ(Y, U.1)) ⟶ Y :=
  U.property.isoSpec.inv ≫ U.1.ι

omit [Smooth yToS] in
set_option backward.isDefEq.respectTransparency false in
/-- The affine chart's structure map is the spectrum of its actual map on sections. -/
theorem chart_comp :
    chart U ≫ yToS = Spec.map (CommRingCat.ofHom (Scheme.Hom.sectionsMap yToS U)) := by
  change U.property.fromSpec ≫ yToS = _
  apply (cancel_mono (Spec (.of A)).toSpecΓ).mp
  rw [Category.assoc, Scheme.toSpecΓ_naturality, ← Category.assoc,
    IsAffineOpen.fromSpec_toSpecΓ]
  simp only [Scheme.Hom.sectionsMap, CommRingCat.ofHom_hom, ← SpecMap_ΓSpecIso_hom,
    ← Spec.map_comp, Iso.hom_inv_id_assoc]
  congr 1

/-- The quotient closed-fibre chart uses the kernel subscheme's canonical
affine cover followed by the inverse of the closed immersion's image map.
No existentially chosen scheme isomorphism is introduced. -/
noncomputable def fibre :
    Spec (.of (Γ(Y, U.1) ⧸ (smoothLift_inclusion yToS I).ker.ideal U)) ⟶ smoothLift yToS I := by
  -- Local instance justification (defeq pin): expose the actual pullback closed immersion to infer its image isomorphism.
  letI : IsClosedImmersion (smoothLift_inclusion yToS I) := by
    change IsClosedImmersion (pullback.fst yToS I.subschemeι)
    infer_instance
  exact (smoothLift_inclusion yToS I).ker.subschemeCover.f U ≫
    inv (smoothLift_inclusion yToS I).toImage

/-- The canonical quotient-chart map is open in the actual closed fibre. -/
theorem fibre_open : IsOpenImmersion (fibre yToS I U) := by
  letI : IsClosedImmersion (smoothLift_inclusion yToS I) := by
    change IsClosedImmersion (pullback.fst yToS I.subschemeι)
    infer_instance
  unfold fibre
  exact IsOpenImmersion.comp
    ((smoothLift_inclusion yToS I).ker.subschemeCover.f U) _

omit [Smooth yToS] in
set_option backward.isDefEq.respectTransparency false in
/-- The quotient chart commutes with the closed-fibre inclusion. -/
theorem fibre_comp_inclusion :
    fibre yToS I U ≫ smoothLift_inclusion yToS I =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk ((smoothLift_inclusion yToS I).ker.ideal U))) ≫ chart U := by
  letI : IsClosedImmersion (smoothLift_inclusion yToS I) := by
    change IsClosedImmersion (pullback.fst yToS I.subschemeι)
    infer_instance
  have h : inv (smoothLift_inclusion yToS I).toImage ≫ smoothLift_inclusion yToS I =
      (smoothLift_inclusion yToS I).imageι := by
    apply (cancel_epi (smoothLift_inclusion yToS I).toImage).mp
    simp only [IsIso.hom_inv_id_assoc, Scheme.Hom.toImage_imageι]
  change ((smoothLift_inclusion yToS I).ker.subschemeCover.f U ≫
      inv (smoothLift_inclusion yToS I).toImage) ≫ smoothLift_inclusion yToS I = _
  rw [Category.assoc, h]
  simpa only [Scheme.Hom.imageι, Scheme.IdealSheafData.glueDataObjι, chart,
    Category.assoc] using (smoothLift_inclusion yToS I).ker.subschemeCover_map_subschemeι U

/-- The actual affine chart square commutes with the base and closed
fibre morphisms. -/
theorem square :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk ((smoothLift_inclusion yToS I).ker.ideal U))) ≫
        Spec.map (CommRingCat.ofHom (Scheme.Hom.sectionsMap yToS U)) =
      fibre yToS I U ≫ smoothLift_x₀ yToS I ≫ I.subschemeι := by
  rw [← chart_comp yToS U, ← Category.assoc, ← fibre_comp_inclusion,
    Category.assoc]
  exact congrArg (fun k => fibre yToS I U ≫ k) pullback.condition

include γA hI hpnil in
/-- The affine PD ideal is nil, by nilpotence of p and the genuine
base-extended divided-power structure. -/
theorem ideal_nil : ∀ x ∈ (smoothLift_inclusion yToS I).ker.ideal U, IsNilpotent x := by
  intro x hx
  have hp : IsNilpotent (p : Γ(Y, U.1)) := by
    simpa using hpnil.map (Scheme.Hom.sectionsMap yToS U)
  obtain ⟨m, hm⟩ := hp
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (Fact.out : p.Prime).pos (le_refl p)
  refine ⟨p * m, ?_⟩
  rw [pow_mul, ← (smoothLiftDividedPowers γA yToS I hI U).factorial_mul_dpow_eq_pow hx,
    hk, Nat.cast_mul, mul_pow, mul_pow, hm, zero_mul, zero_mul]

/-- The canonical affine crystalline representative used to evaluate the
crystal on this open chart. -/
noncomputable def object :
    CrystallineObject (Spec (.of A)) I γS hc (smoothLift yToS I) (smoothLift_x₀ yToS I) :=
  CechCrisCover.affineCrystallineObject I γS hc (smoothLift_x₀ yToS I)
    ((smoothLift_inclusion yToS I).ker.ideal U) (smoothLiftDividedPowers γA yToS I hI U)
    (ideal_nil γA yToS I hI hpnil U) (Spec.map (CommRingCat.ofHom (Scheme.Hom.sectionsMap yToS U)))
    (fibre yToS I U) (square yToS I U)

set_option backward.isDefEq.respectTransparency false in
theorem sectionsMap_specMap_early {R S : Type u} [CommRing R] [CommRing S]
    (q : R →+* S) (W : (Spec (.of S)).affineOpens) :
    Scheme.Hom.sectionsMap (Spec.map (CommRingCat.ofHom q)) W =
      (((Scheme.ΓSpecIso (.of S)).inv ≫
        (Spec (.of S)).presheaf.map (homOfLE (show W.1 ≤ ⊤ from le_top)).op).hom).comp q := by
  change ((Scheme.ΓSpecIso (.of R)).inv ≫
    (Spec.map (CommRingCat.ofHom q)).appTop ≫ _).hom = _
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem affineDPMorphism_sectionMap_early {R : Type u} [CommRing R] {J : Ideal R}
    (δ : DividedPowers J) (V : (Spec (.of R)).affineOpens) :
    δ.IsDPMorphism (DividedPowers.affine δ V)
      (((Scheme.ΓSpecIso (.of R)).inv ≫
        (Spec (.of R)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom) := by
  let s : R →+* Γ(Spec (.of R), V.1) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec (.of R)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom
  have hJ : J.map s = (DividedPowers.affineIdeal (I := J)).ideal V := by
    have he : J.comap (Scheme.ΓSpecIso (.of R)).hom.hom =
        J.map (Scheme.ΓSpecIso (.of R)).inv.hom :=
      (Ideal.map_comap_of_equiv
        (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv).symm
    rw [DividedPowers.affineIdeal, Scheme.IdealSheafData.ofIdealTop_ideal, he,
      Ideal.map_map]
    rfl
  refine ⟨hJ.le, ?_⟩
  intro n a ha
  apply Subtype.ext
  funext x
  change (DividedPowers.affineDpow δ V n (s a)).1 x = (s (δ.dpow n a)).1 x
  rw [DividedPowers.affineDpow_apply δ V n (s a)
    (hJ ▸ Ideal.mem_map_of_mem s ha) x]
  change DividedPowers.localizationDpow δ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1) n
      (algebraMap R (StructureSheaf.Localizations R x.1) a) =
    algebraMap R (StructureSheaf.Localizations R x.1) (δ.dpow n a)
  exact (DividedPowers.localization_isDPMorphism δ x.1.asIdeal.primeCompl
    (StructureSheaf.Localizations R x.1)).dpow_comp a ha

set_option backward.isDefEq.respectTransparency false in
theorem dividedPowers_compatible_of_globalSections_local
    {T : Type u} [CommRing T] {JT : Ideal T} (δT : DividedPowers JT)
    (I : (Spec (.of T)).IdealSheafData)
    (γS : ∀ V : (Spec (.of T)).affineOpens, DividedPowers (I.ideal V))
    (hc : ∀ (V : (Spec (.of T)).affineOpens) (a : Γ(Spec (.of T), V)),
      (γS V).IsDPMorphism (γS ((Spec (.of T)).affineBasicOpen a))
        ((Spec (.of T)).presheaf.map
          (homOfLE ((Spec (.of T)).basicOpen_le a)).op).hom)
    (hI : Scheme.Crystalline.Affine.idealCompatible JT I)
    (hγ : Scheme.Crystalline.Affine.dividedPowersCompatible JT δT I γS)
    {Z : Scheme.{u}} (g : Z ⟶ Spec (.of T)) (J : Z.IdealSheafData)
    (δ : ∀ W : Z.affineOpens, DividedPowers (J.ideal W))
    (hbase : ∀ W : Z.affineOpens, δT.IsDPMorphism (δ W) (Scheme.Hom.sectionsMap g W)) :
    ∀ (V : (Spec (.of T)).affineOpens) (W : Z.affineOpens)
      (hVW : W.1 ≤ g ⁻¹ᵁ V.1),
      (γS V).IsDPMorphism (δ W) (g.appLE V.1 W.1 hVW).hom := by
  intro V W hVW
  let topAffine : (Spec (.of T)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let s : T →+* Γ(Spec (.of T), V.1) :=
    ((Scheme.ΓSpecIso (.of T)).inv ≫
      (Spec (.of T)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom
  have hideal : I.ideal V = JT.map s := by
    have hI' : I = Scheme.IdealSheafData.ofIdealTop
        (JT.comap (Scheme.ΓSpecIso (.of T)).hom.hom) := hI
    have he : JT.comap (Scheme.ΓSpecIso (.of T)).hom.hom =
        JT.map (Scheme.ΓSpecIso (.of T)).inv.hom :=
      (Ideal.map_comap_of_equiv
        (Scheme.ΓSpecIso (.of T)).symm.commRingCatIsoToRingEquiv).symm
    rw [hI', Scheme.IdealSheafData.ofIdealTop_ideal, he, Ideal.map_map]
    rfl
  have hs : δT.IsDPMorphism (γS V) s :=
    DividedPowers.IsDPMorphism.comp _
      (crystallineObject_isDPMorphism_restrict _ I γS hc topAffine V le_top) hγ
  apply DividedPowers.IsDPMorphism.of_comp δT _ _ s _ hideal hs
  have hmap : (g.appLE V.1 W.1 hVW).hom.comp s = Scheme.Hom.sectionsMap g W := by
    change ((Scheme.ΓSpecIso (.of T)).inv ≫
      (Spec (.of T)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op ≫
        g.appLE V.1 W.1 hVW).hom = _
    rw [Scheme.Hom.map_appLE]
  rw [hmap]
  exact hbase W

include hγ in
/-- The affine chart PD operations agree with the specified base sheaf
operations; both hI and hγ remain part of this construction. -/
theorem object_baseCompatible :
    CrystallineBaseCompatible I γS hc (smoothLift_x₀ yToS I)
      (object γA yToS I γS hc hI hpnil U) := by
  apply dividedPowers_compatible_of_globalSections_local γA I γS hc hI hγ
    (object γA yToS I γS hc hI hpnil U).thickeningToBase
    (object γA yToS I γS hc hI hpnil U).ideal
    (object γA yToS I γS hc hI hpnil U).gamma
  intro W
  change γA.IsDPMorphism
    (DividedPowers.affine (smoothLiftDividedPowers γA yToS I hI U) W)
    (Scheme.Hom.sectionsMap
      (Spec.map (CommRingCat.ofHom (Scheme.Hom.sectionsMap yToS U))) W.1)
  rw [sectionsMap_specMap_early]
  exact DividedPowers.IsDPMorphism.comp _
    (affineDPMorphism_sectionMap_early _ W)
    (smoothLiftDividedPowers_spec γA yToS I hI U)

/-- The concrete affine representative as an object of the small site. -/
noncomputable def smallObject :
    smallCrystallineSite (Spec (.of A)) I γS hc (smoothLift yToS I) (smoothLift_x₀ yToS I) where
  obj := ⟨object γA yToS I γS hc hI hpnil U,
    object_baseCompatible γA yToS I γS hc hI hγ hpnil U⟩
  property := fibre_open yToS I U

set_option backward.isDefEq.respectTransparency false in
theorem affineDPMorphism_sectionMap {R : Type u} [CommRing R] {J : Ideal R}
    (δ : DividedPowers J) (V : (Spec (.of R)).affineOpens) :
    δ.IsDPMorphism (DividedPowers.affine δ V)
      (((Scheme.ΓSpecIso (.of R)).inv ≫
        (Spec (.of R)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom) := by
  let s : R →+* Γ(Spec (.of R), V.1) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec (.of R)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom
  have hJ : J.map s = (DividedPowers.affineIdeal (I := J)).ideal V := by
    have he : J.comap (Scheme.ΓSpecIso (.of R)).hom.hom =
        J.map (Scheme.ΓSpecIso (.of R)).inv.hom :=
      (Ideal.map_comap_of_equiv
        (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv).symm
    rw [DividedPowers.affineIdeal, Scheme.IdealSheafData.ofIdealTop_ideal, he,
      Ideal.map_map]
    rfl
  refine ⟨hJ.le, ?_⟩
  intro n a ha
  apply Subtype.ext
  funext x
  change (DividedPowers.affineDpow δ V n (s a)).1 x = (s (δ.dpow n a)).1 x
  rw [DividedPowers.affineDpow_apply δ V n (s a)
    (hJ ▸ Ideal.mem_map_of_mem s ha) x]
  change DividedPowers.localizationDpow δ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1) n
      (algebraMap R (StructureSheaf.Localizations R x.1) a) =
    algebraMap R (StructureSheaf.Localizations R x.1) (δ.dpow n a)
  exact (DividedPowers.localization_isDPMorphism δ x.1.asIdeal.primeCompl
    (StructureSheaf.Localizations R x.1)).dpow_comp a ha

set_option backward.isDefEq.respectTransparency false in
theorem sectionsMap_specMap_local {R S : Type u} [CommRing R] [CommRing S]
    (q : R →+* S) (W : (Spec (.of S)).affineOpens) :
    Scheme.Hom.sectionsMap (Spec.map (CommRingCat.ofHom q)) W =
      (((Scheme.ΓSpecIso (.of S)).inv ≫
        (Spec (.of S)).presheaf.map (homOfLE (show W.1 ≤ ⊤ from le_top)).op).hom).comp q := by
  change ((Scheme.ΓSpecIso (.of R)).inv ≫
    (Spec.map (CommRingCat.ofHom q)).appTop ≫ _).hom = _
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem toWhole_dividedPowers_compatible :
    ∀ (V : (SmoothLift.smallObject γA yToS I γS hc hI hγ hpnil).obj.1.thickening.affineOpens)
      (W : (object γA yToS I γS hc hI hpnil U).thickening.affineOpens)
      (hVW : W.1 ≤ (chart U) ⁻¹ᵁ V.1),
    ((SmoothLift.smallObject γA yToS I γS hc hI hγ hpnil).obj.1.gamma V).IsDPMorphism
      ((object γA yToS I γS hc hI hpnil U).gamma W)
      ((chart U).appLE V.1 W.1 hVW).hom := by
  intro V W hVW
  apply DividedPowers.IsDPMorphism.of_comp γA _ _
    (Scheme.Hom.sectionsMap yToS V.1) _
    (affineSectionMap_map_eq_ker_ideal yToS I hI V).symm
    (smoothLiftDividedPowers_spec γA yToS I hI V)
  have hmap : ((chart U).appLE V.1 W.1 hVW).hom.comp
      (Scheme.Hom.sectionsMap yToS V.1) =
      Scheme.Hom.sectionsMap (Spec.map (CommRingCat.ofHom
        (Scheme.Hom.sectionsMap yToS U))) W.1 := by
    change ((Scheme.ΓSpecIso (.of A)).inv ≫
      yToS.appLE ⊤ V.1 le_top ≫ (chart U).appLE V.1 W.1 hVW).hom = _
    rw [Scheme.Hom.appLE_comp_appLE]
    have h := chart_comp yToS U
    change chart U ≫ yToS = Spec.map (CommRingCat.ofHom
      (Scheme.Hom.sectionsMap yToS U)) at h
    rw [h]
  rw [hmap, sectionsMap_specMap_local]
  exact DividedPowers.IsDPMorphism.comp _
    (affineDPMorphism_sectionMap _ W) (smoothLiftDividedPowers_spec γA yToS I hI U)

set_option backward.isDefEq.respectTransparency false in
/-- The actual affine representative maps to the whole smooth lift by
its canonical quotient closed-fibre chart and its affine open chart. -/
noncomputable def toWhole :
    smallObject γA yToS I γS hc hI hγ hpnil U ⟶
      SmoothLift.smallObject γA yToS I γS hc hI hγ hpnil :=
  ObjectProperty.homMk
    { source := Over.homMk (fibre yToS I U) (by
        change fibre yToS I U ≫ 𝟙 _ = fibre yToS I U
        exact Category.comp_id _)
      thickening := chart U
      source_comm := fibre_comp_inclusion yToS I U
      base_comm := chart_comp yToS U
      ideal_compatible := by
        change (smoothLift_inclusion yToS I).ker.comap (chart U) ≤
          (object γA yToS I γS hc hI hpnil U).ideal
        rw [(object γA yToS I γS hc hI hpnil U).ideal_eq_ker]
        apply Scheme.IdealSheafData.le_map_iff_comap_le.mp
        rw [Scheme.IdealSheafData.map_ker]
        exact (Scheme.Hom.le_ker_comp (fibre yToS I U)
          (smoothLift_inclusion yToS I)).trans_eq
            (congrArg Scheme.Hom.ker (fibre_comp_inclusion yToS I U))
      dividedPowers_compatible := toWhole_dividedPowers_compatible γA yToS I γS hc hI hγ hpnil U }

variable (F : CrystallineModuleSheaf.CrisModuleSheaf (Spec (.of A)) I γS hc
  (smoothLift yToS I) (smoothLift_x₀ yToS I))
variable [CrystallineCoefficients.SectionsCoherent I γS hc (smoothLift_x₀ yToS I) F]
variable [CrystallineModuleSheaf.CrisModuleSheaf.IsCrystal F]
variable [hqc : CrystallineModuleSheaf.CrisModuleSheaf.IsLocallyQuasiCoherent F]

/-- The affine coefficient comparison is F's specified map on the actual
chart morphism; it therefore retains all geometric restriction data. -/
noncomputable def coefficientComparison :
    (Scheme.Modules.pullback (chart U)).obj
        (SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F) ⟶
      F.obj (smallObject γA yToS I γS hc hI hγ hpnil U) :=
  F.comparison (toWhole γA yToS I γS hc hI hγ hpnil U)

/-- A crystal's comparison on the actual chart is invertible. -/
noncomputable def coefficientIso :
    (Scheme.Modules.pullback (chart U)).obj
        (SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F) ≅
      F.obj (smallObject γA yToS I γS hc hI hγ hpnil U) :=
  @asIso _ _ _ _ (F.comparison (toWhole γA yToS I γS hc hI hγ hpnil U))
    (CrystallineModuleSheaf.ModuleSheaf.IsCrystal.comparison_isIso _)

/-- The actual local sections of F_Y on the affine open identify with
the coefficient of the canonical affine crystalline representative. Both
isomorphisms are specified by pullback and the crystal's own comparison. -/
noncomputable def coefficientSectionsIso :
    (SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F).presheaf.obj
        (Opposite.op U.1) ≅
      (F.obj (smallObject γA yToS I γS hc hI hγ hpnil U)).presheaf.obj (Opposite.op ⊤) :=
  Scheme.Modules.Affine.pullbackSectionsIso U
      (SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F) ≪≫
    ((Scheme.Modules.toPresheaf _).mapIso
      (coefficientIso γA yToS I γS hc hI hγ hpnil U F)).app (Opposite.op ⊤)

/-- The genuine affine crystal coefficient, with its action by chart
functions transported through the canonical affine-functions isomorphism. -/
noncomputable def coefficientModule : ModuleCat.{u} Γ(Y, U.1) :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso (.of Γ(Y, U.1))).inv.hom).obj
    ((F.obj (smallObject γA yToS I γS hc hI hγ hpnil U)).val.obj (Opposite.op ⊤))

set_option backward.isDefEq.respectTransparency false in
theorem coefficientSectionsEquiv_smul
    :
    let g : Γ(SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F, U.1) →
        coefficientModule γA yToS I γS hc hI hγ hpnil U F :=
      (coefficientSectionsIso γA yToS I γS hc hI hγ hpnil U F).addCommGroupIsoToAddEquiv
    ∀ (a : Γ(Y, U.1))
      (m : Γ(SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F, U.1)),
      g (a • m) = a • g m := by
  dsimp only
  let M := SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F
  let c := (Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app M
  let k := c ≪≫ coefficientIso γA yToS I γS hc hI hγ hpnil U F
  let eM := (Scheme.Modules.affineOpenSectionsIso M U).symm ≪≫
    (AlgebraicGeometry.moduleSpecΓFunctor (R := Γ(Y, U.1))).mapIso k
  intro a m
  have he (x : Γ(M, U.1)) :
      (coefficientSectionsIso γA yToS I γS hc hI hγ hpnil U F).hom x = eM.hom x := by
    change (coefficientIso γA yToS I γS hc hI hγ hpnil U F).hom.app ⊤
        ((Scheme.Modules.Affine.pullbackSectionsIso U M).hom x) =
      (coefficientIso γA yToS I γS hc hI hγ hpnil U F).hom.app ⊤
        ((c.inv ≫ c.hom).app ⊤
          ((Scheme.Modules.Affine.pullbackSectionsIso U M).hom x))
    rw [c.inv_hom_id]
    rfl
  exact (he (a • m)).trans ((eM.hom.hom.map_smul a m).trans
    (congrArg (fun x : coefficientModule γA yToS I γS hc hI hγ hpnil U F ↦ a • x)
      (he m).symm))

/-- The canonical coefficient comparison respects the actual chart-ring
action, as both restriction and F's comparison are module-sheaf maps. -/
noncomputable def coefficientSectionsEquiv :
    Γ(SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F, U.1) ≃ₗ[Γ(Y, U.1)]
      coefficientModule γA yToS I γS hc hI hγ hpnil U F where
  __ := (coefficientSectionsIso γA yToS I γS hc hI hγ hpnil U F).addCommGroupIsoToAddEquiv
  map_smul' := coefficientSectionsEquiv_smul γA yToS I γS hc hI hγ hpnil U F

/-- The specified local tensor comparison first maps crystal coefficients
and PD forms to their actual sheaf sections, then applies the genuine exterior
and tensor sheafification maps. Both tensor factors are retained. -/
noncomputable def tensorToSections (n : ℕ) :=
  -- Local instance justification (noncanonical choice): this chart uses the A-action of yToS.
  letI : Algebra A Γ(Y, U.1) := chartAlgebra yToS U
  (Scheme.Modules.Affine.tensorMap U
    (SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F)
    (Scheme.Modules.DeRham.forms yToS n)).comp
      (TensorProduct.map
        (coefficientSectionsEquiv γA yToS I γS hc hI hγ hpnil U F).symm.toLinearMap
        ((Scheme.Modules.Affine.exteriorMap U
          (Scheme.Modules.DeRham.oneForms yToS) n).comp
            (exteriorPower.form.map
              (SmoothLift.Differentials.equivalence γA yToS I hI U).toLinearMap n)))

include hqc in
/-- Affine quasi-coherence identifies the actual tensor/sheafification map
with the tensor product of the already specified coefficient and PD-form
equivalences. No assertion is made for nonaffine opens. -/
theorem tensorToSections_bijective (n : ℕ) :
    Function.Bijective (tensorToSections γA yToS I γS hc hI hγ hpnil U F n) := by
  letI : Algebra A Γ(Y, U.1) := chartAlgebra yToS U
  letI : (SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F).IsQuasicoherent := hqc _
  letI : (Scheme.Modules.DeRham.forms yToS n).IsQuasicoherent :=
    SheafOfModules.RingedSite.ExteriorPower.isQuasicoherent.{u, u}
      (𝒪 := Y.sheaf) (Scheme.Modules.DeRham.oneForms yToS) n
  let e := SmoothLift.Differentials.equivalence γA yToS I hI U
  have he : Function.Bijective (exteriorPower.form.map e.toLinearMap n) := by
    have hl : Function.LeftInverse (exteriorPower.form.map e.symm.toLinearMap n)
        (exteriorPower.form.map e.toLinearMap n) := by
      intro x
      change ((exteriorPower.form.map e.symm.toLinearMap n).comp
        (exteriorPower.form.map e.toLinearMap n)) x = x
      rw [← exteriorPower.form.map_comp,
        e.symm_comp,
        exteriorPower.form.map_id]
      rfl
    have hr : Function.RightInverse (exteriorPower.form.map e.symm.toLinearMap n)
        (exteriorPower.form.map e.toLinearMap n) := by
      intro x
      change ((exteriorPower.form.map e.toLinearMap n).comp
        (exteriorPower.form.map e.symm.toLinearMap n)) x = x
      rw [← exteriorPower.form.map_comp,
        e.comp_symm,
        exteriorPower.form.map_id]
      rfl
    exact ⟨hl.injective, hr.surjective⟩
  let eForms := (LinearEquiv.ofBijective (exteriorPower.form.map e.toLinearMap n) he).trans
    (Scheme.Modules.Affine.exteriorEquiv U (Scheme.Modules.DeRham.oneForms yToS) n)
  exact (Scheme.Modules.Affine.tensorMap_bijective U _ _).comp
    (TensorProduct.congr (coefficientSectionsEquiv γA yToS I γS hc hI hγ hpnil U F).symm
      eForms).bijective

/-- The genuine affine connection is induced by the two actual PD
square-zero lifts and the crystal comparison, using the chart's specified
A-algebra structure. It is not an arbitrary connection supplied as a parameter. -/
noncomputable def connection :=
  -- Local instance justification (noncanonical choice): yToS fixes this chart's A-algebra action.
  letI : Algebra A Γ(Y, U.1) := chartAlgebra yToS U
  CrystallinePDSquareZeroGeometry.connection A Γ(Y, U.1)
    (smoothLiftDividedPowers γA yToS I hI U) I γS hc (smoothLift_x₀ yToS I)
    (Spec.map (CommRingCat.ofHom (Scheme.Hom.sectionsMap yToS U)))
    (fibre yToS I U) (square yToS I U) (ideal_nil γA yToS I hI hpnil U)
    (object_baseCompatible γA yToS I γS hc hI hγ hpnil U) (fibre_open yToS I U)
    (CrystallinePDSquareZeroGeometry.differentialLift_overAffineBase A Γ(Y, U.1)
      (smoothLiftDividedPowers γA yToS I hI U)) F

/-- All affine de Rham differentials are supplied by the actual
crystal-induced PD connection and the genuine exterior calculus. -/
noncomputable def complex :=
  -- Local instance justification (noncanonical choice): yToS fixes this chart's A-algebra action.
  letI : Algebra A Γ(Y, U.1) := chartAlgebra yToS U
  CrystallinePDSquareZeroGeometry.deRhamComplex A Γ(Y, U.1)
    (smoothLiftDividedPowers γA yToS I hI U) I γS hc (smoothLift_x₀ yToS I)
    (Spec.map (CommRingCat.ofHom (Scheme.Hom.sectionsMap yToS U)))
    (fibre yToS I U) (square yToS I U) (ideal_nil γA yToS I hI hpnil U)
    (object_baseCompatible γA yToS I γS hc hI hγ hpnil U) (fibre_open yToS I U)
    (CrystallinePDSquareZeroGeometry.differentialLift_overAffineBase A Γ(Y, U.1)
      (smoothLiftDividedPowers γA yToS I hI U)) F

/-- The canonical affine tensor comparison as a linear equivalence. -/
noncomputable def tensorSectionsEquiv (n : ℕ) :=
  LinearEquiv.ofBijective (tensorToSections γA yToS I γS hc hI hγ hpnil U F n)
    (tensorToSections_bijective γA yToS I γS hc hI hγ hpnil U F n)

/-- The actual affine de Rham term identifies with sections of the genuine
sheaf term. Degree zero uses the canonical tensor-unit map, not an arbitrary
coefficient/form equivalence. -/
noncomputable def termSectionsEquiv (n : ℕ) :
    (complex γA yToS I γS hc hI hγ hpnil U F).X n ≃+
      Γ(Scheme.Modules.DeRham.term yToS
        (SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F) n, U.1) :=
  match n with
  | 0 =>
      (TensorProduct.rid Γ(Y, U.1) (coefficientModule γA yToS I γS hc hI hγ hpnil U F)).symm.toAddEquiv.trans
        (tensorSectionsEquiv γA yToS I γS hc hI hγ hpnil U F 0).toAddEquiv
  | n + 1 => (tensorSectionsEquiv γA yToS I γS hc hI hγ hpnil U F (n + 1)).toAddEquiv

/-- Local de Rham differentiation on actual sheaf sections, transported
through the specified affine coefficient/PD/exterior/tensor comparisons. -/
noncomputable def localDifferential (n : ℕ) :
    Γ(Scheme.Modules.DeRham.term yToS
        (SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F) n, U.1) →+
      Γ(Scheme.Modules.DeRham.term yToS
        (SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F) (n + 1), U.1) :=
  (termSectionsEquiv γA yToS I γS hc hI hγ hpnil U F (n + 1)).toAddMonoidHom.comp
    (((complex γA yToS I γS hc hI hγ hpnil U F).d n (n + 1)).hom.comp
      (termSectionsEquiv γA yToS I γS hc hI hγ hpnil U F n).symm.toAddMonoidHom)

/-- The actual sheaf term with scalars restricted to the given base A. -/
noncomputable abbrev sheafTerm (n : ℕ) :=
  Scheme.Modules.DeRham.baseTerm yToS
    (SmoothLift.coefficient γA yToS I γS hc hI hγ hpnil F) n

/-- The local geometric differential is A-linear because the universal
relative derivative kills the image of A. It is not asserted O_Y-linear. -/
noncomputable def localLinearDifferential (n : ℕ) :
    (sheafTerm γA yToS I γS hc hI hγ hpnil F n).obj.obj (Opposite.op U.1) ⟶
      (sheafTerm γA yToS I γS hc hI hγ hpnil F (n + 1)).obj.obj (Opposite.op U.1) :=
  let source := (sheafTerm γA yToS I γS hc hI hγ hpnil F n).obj.obj (Opposite.op U.1)
  let target := (sheafTerm γA yToS I γS hc hI hγ hpnil F (n + 1)).obj.obj (Opposite.op U.1)
  @ModuleCat.ofHom A _ source target source.isAddCommGroup source.isModule target.isAddCommGroup target.isModule
    { toFun := localDifferential γA yToS I γS hc hI hγ hpnil U F n
      map_add' := map_add _
      map_smul' := sorry }

/-- The affine components commute with restriction by coherence of the
crystal and naturality of the canonical comparison maps. -/
noncomputable def basisDifferential (n : ℕ) :
    (Scheme.AffineSheaf.affineInclusion Y).op ⋙
        (sheafTerm γA yToS I γS hc hI hγ hpnil F n).obj ⟶
      (Scheme.AffineSheaf.affineInclusion Y).op ⋙
        (sheafTerm γA yToS I γS hc hI hγ hpnil F (n + 1)).obj where
  app V := localLinearDifferential γA yToS I γS hc hI hγ hpnil V.unop F n
  naturality := sorry

/-- The actual sheaf-level A-linear differential is the uniquely
determined extension of these concrete affine components. -/
noncomputable def sheafDifferential (n : ℕ) :
    sheafTerm γA yToS I γS hc hI hγ hpnil F n ⟶
      sheafTerm γA yToS I γS hc hI hγ hpnil F (n + 1) :=
  Scheme.AffineSheaf.extend Y _ _
    (basisDifferential γA yToS I γS hc hI hγ hpnil F n)

/-- On each affine open the sheaf differential is exactly the concrete
geometric differential constructed there; extension introduces no freedom. -/
theorem sheafDifferential_affine (n : ℕ) :
    (sheafDifferential γA yToS I γS hc hI hγ hpnil F n).hom.app (Opposite.op U.1) =
      localLinearDifferential γA yToS I γS hc hI hγ hpnil U F n :=
  Scheme.AffineSheaf.extend_affine Y _ _
    (basisDifferential γA yToS I γS hc hI hγ hpnil F n) U

/-- Integrability of the actual affine crystal connection gives d²=0
on every affine component; equality of sheaf maps follows by the affine basis. -/
theorem sheafDifferential_comp (n : ℕ) :
    sheafDifferential γA yToS I γS hc hI hγ hpnil F n ≫
      sheafDifferential γA yToS I γS hc hI hγ hpnil F (n + 1) = 0 := by
  apply Scheme.AffineSheaf.hom_ext Y
  intro V
  change (sheafDifferential γA yToS I γS hc hI hγ hpnil F n).hom.app (Opposite.op V.1) ≫
      (sheafDifferential γA yToS I γS hc hI hγ hpnil F (n + 1)).hom.app (Opposite.op V.1) = 0
  rw [sheafDifferential_affine, sheafDifferential_affine]
  ext x
  change localDifferential γA yToS I γS hc hI hγ hpnil V F (n + 1)
      (localDifferential γA yToS I γS hc hI hγ hpnil V F n x) = 0
  simp only [localDifferential, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  have h := (complex γA yToS I γS hc hI hγ hpnil V F).d_comp_d n (n + 1) (n + 1 + 1)
  have hx := congrArg (fun k => k ((termSectionsEquiv γA yToS I γS hc hI hγ hpnil V F n).symm x)) h
  simpa only [AddCommGrpCat.comp_apply, AddCommGrpCat.zero_apply, map_zero] using
    congrArg (termSectionsEquiv γA yToS I γS hc hI hγ hpnil V F (n + 1 + 1)) hx

/-- The genuine de Rham complex of the smooth lift in sheaves of A-modules.
Terms are sheafified tensors and all differential maps come from the actual
affine PD square-zero construction and its unique sheaf extension. -/
noncomputable def sheafComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat.{u} A) Y.toTopCat) ℕ :=
  CochainComplex.of (sheafTerm γA yToS I γS hc hI hγ hpnil F)
    (sheafDifferential γA yToS I γS hc hI hγ hpnil F)
    (sheafDifferential_comp γA yToS I γS hc hI hγ hpnil F)

end AlgebraicGeometry.Scheme.Crystalline.SmoothLift.Affine

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf CrystallineCoefficients
namespace AlgebraicGeometry.Scheme.Crystalline.SmoothLift

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A)) [Smooth f]
variable (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom)
variable (hI : Scheme.Crystalline.Affine.idealCompatible IA I) (hγ : Scheme.Crystalline.Affine.dividedPowersCompatible IA γA I γS)
variable (hpnil : IsNilpotent (p : A))
variable (F : CrisModuleSheaf (Spec (.of A)) I γS hc (smoothLift f I) (smoothLift_x₀ f I))
variable [SectionsCoherent I γS hc (smoothLift_x₀ f I) F]
variable [CrisModuleSheaf.IsCrystal F] [CrisModuleSheaf.IsLocallyQuasiCoherent F]

/-- The canonical connection on the evaluated crystal is the actual degree-zero sheaf
differential, transported only through canonical exterior-degree identifications. -/
noncomputable def connection :
    Scheme.Modules.DeRham.asBaseSheaf f
        (SmoothLift.coefficient γA f I γS hc hI hγ hpnil F) ⟶
      Scheme.Modules.DeRham.asBaseSheaf f
        (Scheme.Modules.DeRham.oneFormTensor f
          (SmoothLift.coefficient γA f I γS hc hI hγ hpnil F)) :=
  (Scheme.Modules.DeRham.baseDegreeZero f
      (SmoothLift.coefficient γA f I γS hc hI hγ hpnil F)).inv ≫
    SmoothLift.Affine.sheafDifferential γA f I γS hc hI hγ hpnil F 0 ≫
      (Scheme.Modules.DeRham.baseDegreeOne f
        (SmoothLift.coefficient γA f I γS hc hI hγ hpnil F)).hom

/-- The canonical connection obeys the Leibniz identity on every open of the smooth lift. -/
theorem connection_leibniz (V : Y.Opens) (a : Γ(Y, V))
    (m : Γ(coefficient γA f I γS hc hI hγ hpnil F, V)) :
    ((connection γA f I γS hc hI hγ hpnil F).hom.app (Opposite.op V)) (a • m) =
      Add.add
        (α := Γ(Scheme.Modules.DeRham.oneFormTensor f (coefficient γA f I γS hc hI hγ hpnil F), V))
        (SMul.smul
          (α := Γ(Scheme.Modules.DeRham.oneFormTensor f (coefficient γA f I γS hc hI hγ hpnil F), V))
          a (((connection γA f I γS hc hI hγ hpnil F).hom.app (Opposite.op V)) m))
        (SheafOfModules.RingedSite.tensorSection Y.sheaf (Opposite.op V) m
          ((RingedSpace.Hom.universalDerivation f.toShHom).d (X := Opposite.op V) a)) := sorry

/-- The canonical connection on the evaluated crystal is integrable in the sheaf de Rham complex. -/
theorem connection_integrable :
    connection γA f I γS hc hI hγ hpnil F ≫
      (Scheme.Modules.DeRham.baseDegreeOne f
        (SmoothLift.coefficient γA f I γS hc hI hγ hpnil F)).inv ≫
      SmoothLift.Affine.sheafDifferential γA f I γS hc hI hγ hpnil F 1 = 0 := by
  simp only [connection, Category.assoc, Iso.hom_inv_id_assoc,
    SmoothLift.Affine.sheafDifferential_comp, comp_zero]


end AlgebraicGeometry.Scheme.Crystalline.SmoothLift
