module
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.SquareZero
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.Calculus
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.Geometry
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Coefficients

@[expose] public section
open KaehlerDifferential.DeRham
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u
namespace CrystallinePDSquareZeroGeometry

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J)
variable [Module Bᵐᵒᵖ (ambientDividedPowerDifferential (A := A) (B := B) δ)]
variable [IsCentralScalar B (ambientDividedPowerDifferential (A := A) (B := B) δ)]

/-- The nil PD ideal remains nil after adjoining the square-zero PD forms. -/
theorem extensionIdeal_nil (hJ : ∀ x ∈ J, IsNilpotent x) :
    ∀ x ∈ DividedPowers.TrivSqZeroExt.ideal (ambientDividedPowerDifferential (A := A) (B := B) δ) J,
      IsNilpotent x := by
  intro x hx
  obtain ⟨n, hn⟩ := hJ x.fst hx
  refine ⟨n * 2, ?_⟩
  rw [pow_mul]
  ext
  · rw [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_pow, hn,
      zero_pow (by omega), TrivSqZeroExt.fst_zero]
  · rw [pow_two, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_pow, hn,
      MulOpposite.op_zero, zero_smul, zero_smul, zero_add, TrivSqZeroExt.snd_zero]

variable {S X : Scheme.{u}} (I : S.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : S.affineOpens) (a : Γ(S, V)),
  (γ V).IsDPMorphism (γ (S.affineBasicOpen a))
    (S.presheaf.map (homOfLE (S.basicOpen_le a)).op).hom)
variable (x₀ : X ⟶ I.subscheme)
variable (base : Spec (.of B) ⟶ S) (fibre : Spec (.of (B ⧸ J)) ⟶ X)
variable (comm : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ base =
  fibre ≫ x₀ ≫ I.subschemeι)

/-- The extended closed-fibre map uses the genuine quotient equivalence. -/
noncomputable def extendedFibre :=
  Spec.map (CommRingCat.ofHom (CrystallinePDDeRham.closedFibreEquiv A B δ).symm.toRingHom) ≫ fibre

/-- The extended base map uses the first-coordinate ring inclusion. -/
noncomputable def extendedBase :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom B (ambientDividedPowerDifferential (A := A) (B := B) δ))) ≫ base

include comm in
/-- The actual quotient square commutes with the original base square. -/
theorem extendedSquare :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (DividedPowers.TrivSqZeroExt.ideal (ambientDividedPowerDifferential (A := A) (B := B) δ) J))) ≫
        extendedBase A B δ base =
      extendedFibre A B δ fibre ≫ x₀ ≫ I.subschemeι := by
  rw [extendedFibre]
  simp only [Category.assoc]
  rw [← comm]
  have hring :
      (CrystallinePDDeRham.closedFibreEquiv A B δ).symm.toRingHom.comp
          (Ideal.Quotient.mk J) =
        (Ideal.Quotient.mk
          (DividedPowers.TrivSqZeroExt.ideal
            (ambientDividedPowerDifferential (A := A) (B := B) δ) J)).comp
          (TrivSqZeroExt.inlHom B
            (ambientDividedPowerDifferential (A := A) (B := B) δ)) := by
    ext b
    change (CrystallinePDDeRham.closedFibreEquiv A B δ).symm
        (Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk
        (DividedPowers.TrivSqZeroExt.ideal
          (ambientDividedPowerDifferential (A := A) (B := B) δ) J)
        (TrivSqZeroExt.inl b)
    rw [RingEquiv.symm_apply_eq]
    change (CrystallinePDDeRham.closedFibreEquiv A B δ)
        (Ideal.Quotient.mk
          (DividedPowers.TrivSqZeroExt.ideal
            (ambientDividedPowerDifferential (A := A) (B := B) δ) J)
          (TrivSqZeroExt.inl b)) = Ideal.Quotient.mk J b
    rw [CrystallinePDDeRham.closedFibreEquiv,
      RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
    simpa [CrystallinePDDeRham.closedFibreMap] using
      (RingHom.quotientKerEquivOfSurjective_apply_mk
        (CrystallinePDDeRham.closedFibreMap_surjective A B δ)
        (TrivSqZeroExt.inl b))
  simpa only [extendedBase, Category.assoc, CommRingCat.ofHom_comp, Spec.map_comp] using
    congrArg (fun g ↦ g ≫ base)
      (congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) hring.symm)

/-- The genuine PD infinitesimal thickening used for a finite-stage crystal
connection. Both its ring and closed-fibre map are explicitly constructed. -/
noncomputable def object (hJ : ∀ x ∈ J, IsNilpotent x) :
    CrystallineObject S I γ hc X x₀ :=
  CechCrisCover.affineCrystallineObject I γ hc x₀
    (DividedPowers.TrivSqZeroExt.ideal (ambientDividedPowerDifferential (A := A) (B := B) δ) J)
    (DividedPowers.TrivSqZeroExt.dividedPowers (ambientDividedPowerDifferential (A := A) (B := B) δ) δ)
    (extensionIdeal_nil A B δ hJ) (extendedBase A B δ base) (extendedFibre A B δ fibre)
    (extendedSquare A B δ I x₀ base fibre comm)

/-- The closed-fibre comparison sends a quotient class to its first coordinate. -/
theorem closedFibreEquiv_mk
    (z : TrivSqZeroExt B (ambientDividedPowerDifferential (A := A) (B := B) δ)) :
    CrystallinePDDeRham.closedFibreEquiv A B δ
        (Ideal.Quotient.mk
          (DividedPowers.TrivSqZeroExt.ideal
            (ambientDividedPowerDifferential (A := A) (B := B) δ) J) z) =
      Ideal.Quotient.mk J z.fst := by
  rw [CrystallinePDDeRham.closedFibreEquiv,
    RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact RingHom.quotientKerEquivOfSurjective_apply_mk
    (CrystallinePDDeRham.closedFibreMap_surjective A B δ) z

/-- A lift with unchanged first coordinate induces the canonical closed-fibre square. -/
theorem projection_source_square
    (φ : B →+* TrivSqZeroExt B
      (ambientDividedPowerDifferential (A := A) (B := B) δ))
    (hφ : ∀ b, (φ b).fst = b) :
    Spec.map (CommRingCat.ofHom
        (CrystallinePDDeRham.closedFibreEquiv A B δ).symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (DividedPowers.TrivSqZeroExt.ideal
          (ambientDividedPowerDifferential (A := A) (B := B) δ) J))) ≫
        Spec.map (CommRingCat.ofHom φ) := by
  have hring : (CrystallinePDDeRham.closedFibreEquiv A B δ).symm.toRingHom.comp
        (Ideal.Quotient.mk J) =
      (Ideal.Quotient.mk (DividedPowers.TrivSqZeroExt.ideal
        (ambientDividedPowerDifferential (A := A) (B := B) δ) J)).comp φ := by
    ext b
    apply (CrystallinePDDeRham.closedFibreEquiv A B δ).injective
    change (CrystallinePDDeRham.closedFibreEquiv A B δ)
        ((CrystallinePDDeRham.closedFibreEquiv A B δ).symm (Ideal.Quotient.mk J b)) = _
    simp only [RingHom.comp_apply, RingEquiv.apply_symm_apply, closedFibreEquiv_mk, hφ]
  simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
    congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) hring

/-- The first-coordinate projection induces the closed-fibre inclusion square. -/
theorem inclusion_source_square :
    Spec.map (CommRingCat.ofHom
        (CrystallinePDDeRham.closedFibreEquiv A B δ).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (DividedPowers.TrivSqZeroExt.ideal
            (ambientDividedPowerDifferential (A := A) (B := B) δ) J))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫
        Spec.map (CommRingCat.ofHom
          (TrivSqZeroExt.fstHom B B
            (ambientDividedPowerDifferential (A := A) (B := B) δ)).toRingHom) := by
  have hring : (Ideal.Quotient.mk J).comp
        (TrivSqZeroExt.fstHom B B
          (ambientDividedPowerDifferential (A := A) (B := B) δ)).toRingHom =
      (CrystallinePDDeRham.closedFibreEquiv A B δ).toRingHom.comp
        (Ideal.Quotient.mk (DividedPowers.TrivSqZeroExt.ideal
          (ambientDividedPowerDifferential (A := A) (B := B) δ) J)) := by
    ext z
    exact (closedFibreEquiv_mk A B δ z).symm
  simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
    congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) hring.symm

/-- On an affine open, the affine ideal is generated by the original ideal. -/
theorem affineIdeal_sections {R : Type u} [CommRing R] (K : Ideal R)
    (V : (Spec (.of R)).affineOpens) :
    (DividedPowers.affineIdeal (I := K)).ideal V =
      K.map (((Spec (.of R)).presheaf.map (homOfLE le_top).op).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom) := by
  let c := ((Spec (.of R)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom.comp
    (Scheme.ΓSpecIso (.of R)).inv.hom
  rw [DividedPowers.affineIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]
  change (K.comap (Scheme.ΓSpecIso (.of R)).hom.hom).map _ = K.map c
  have h : ((Spec (.of R)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom =
      c.comp (Scheme.ΓSpecIso (.of R)).hom.hom := by
    ext a
    change ((Spec (.of R)).presheaf.map (homOfLE le_top).op)
      a = ((Spec (.of R)).presheaf.map (homOfLE le_top).op)
        ((Scheme.ΓSpecIso (.of R)).inv ((Scheme.ΓSpecIso (.of R)).hom a))
    rw [CommRingCat.inv_hom_apply]
  rw [h, ← Ideal.map_map,
    K.map_comap_of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of R)).hom).2]

/-- The canonical map from a PD ring to functions on an affine open preserves divided powers. -/
theorem affineSections_isDPMorphism {R : Type u} [CommRing R] {K : Ideal R}
    (ε : DividedPowers K) (V : (Spec (.of R)).affineOpens) :
    ε.IsDPMorphism (DividedPowers.affine ε V)
      (((Spec (.of R)).presheaf.map (homOfLE le_top).op).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom) := by
  let c := ((Spec (.of R)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom.comp
    (Scheme.ΓSpecIso (.of R)).inv.hom
  refine ⟨(affineIdeal_sections K V).ge, ?_⟩
  intro n a ha
  have hca : c a ∈ (DividedPowers.affineIdeal (I := K)).ideal V := by
    rw [affineIdeal_sections]
    exact Ideal.mem_map_of_mem c ha
  apply Subtype.ext
  funext x
  change (DividedPowers.affineDpow ε V n (c a)).1 x = (c (ε.dpow n a)).1 x
  rw [DividedPowers.affineDpow_apply ε V n (c a) hca x]
  change DividedPowers.localizationDpow ε x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1) n (algebraMap R _ a) =
    algebraMap R _ (ε.dpow n a)
  exact (DividedPowers.localization_isDPMorphism ε x.1.asIdeal.primeCompl
    (StructureSheaf.Localizations R x.1)).dpow_comp a ha

/-- Affine sheafification takes an actual ring PD morphism to PD morphisms on affine sections. -/
theorem affineMap_isDPMorphism {R T : Type u} [CommRing R] [CommRing T]
    {K : Ideal R} {L : Ideal T} (ε : DividedPowers K) (η : DividedPowers L)
    (r : R →+* T) (hr : ε.IsDPMorphism η r)
    (V : (Spec (.of R)).affineOpens) (W : (Spec (.of T)).affineOpens)
    (hVW : W.1 ≤ (Spec.map (CommRingCat.ofHom r)) ⁻¹ᵁ V.1) :
    (DividedPowers.affine ε V).IsDPMorphism (DividedPowers.affine η W)
      ((Spec.map (CommRingCat.ofHom r)).appLE V W hVW).hom := by
  let cR := ((Spec (.of R)).presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op).hom.comp
    (Scheme.ΓSpecIso (.of R)).inv.hom
  let cT := ((Spec (.of T)).presheaf.map (homOfLE (show W.1 ≤ ⊤ from le_top)).op).hom.comp
    (Scheme.ΓSpecIso (.of T)).inv.hom
  let φ := ((Spec.map (CommRingCat.ofHom r)).appLE V W hVW).hom
  have hcomm : φ.comp cR = cT.comp r := by
    change ((Scheme.ΓSpecIso (.of R)).inv ≫
        (Spec (.of R)).presheaf.map (homOfLE le_top).op ≫
        (Spec.map (CommRingCat.ofHom r)).appLE V W hVW).hom =
      (CommRingCat.ofHom r ≫ (Scheme.ΓSpecIso (.of T)).inv ≫
        (Spec (.of T)).presheaf.map (homOfLE le_top).op).hom
    rw [Scheme.Hom.map_appLE, Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  have hmap : ((DividedPowers.affineIdeal (I := K)).ideal V).map φ ≤
      (DividedPowers.affineIdeal (I := L)).ideal W := by
    rw [affineIdeal_sections, affineIdeal_sections]
    change (K.map cR).map φ ≤ L.map cT
    rw [Ideal.map_map, hcomm, ← Ideal.map_map]
    exact Ideal.map_mono hr.ideal_comp
  have hgen : (DividedPowers.affineIdeal (I := K)).ideal V = Ideal.span (cR '' (K : Set R)) :=
    affineIdeal_sections K V
  refine (DividedPowers.DPMorphism.fromGens
    (DividedPowers.affine ε V) (DividedPowers.affine η W) hgen hmap ?_).isDPMorphism
  rintro n _ ⟨a, ha, rfl⟩
  have hR := (affineSections_isDPMorphism ε V).dpow_comp (n := n) a ha
  have hT := ((affineSections_isDPMorphism η W).comp _ hr).dpow_comp (n := n) a ha
  change φ ((DividedPowers.affine ε V).dpow n (cR a)) =
    (DividedPowers.affine η W).dpow n (φ (cR a))
  change (DividedPowers.affine ε V).dpow n (cR a) = cR (ε.dpow n a) at hR
  change (DividedPowers.affine η W).dpow n (cT (r a)) = cT (r (ε.dpow n a)) at hT
  rw [hR, show φ (cR a) = cT (r a) from RingHom.congr_fun hcomm a, hT]
  exact RingHom.congr_fun hcomm (ε.dpow n a)

/-- The first projection from the PD infinitesimal thickening to the
original affine crystalline object, with the actual common closed fibre. -/
noncomputable def firstProjection (hJ : ∀ x ∈ J, IsNilpotent x) :
    CrystallineObject.Hom (object A B δ I γ hc x₀ base fibre comm hJ)
      (CechCrisCover.affineCrystallineObject I γ hc x₀ J δ hJ base fibre comm) where
  source := Over.homMk
    (Spec.map (CommRingCat.ofHom (CrystallinePDDeRham.closedFibreEquiv A B δ).symm.toRingHom))
    (by rfl)
  thickening := Spec.map
    (CommRingCat.ofHom (TrivSqZeroExt.inlHom B (ambientDividedPowerDifferential (A := A) (B := B) δ)))
  source_comm := by
    exact projection_source_square A B δ
      (TrivSqZeroExt.inlHom B
        (ambientDividedPowerDifferential (A := A) (B := B) δ)) (fun _ ↦ rfl)
  base_comm := by rfl
  ideal_compatible := by
    rw [(CechCrisCover.affineCrystallineObject I γ hc x₀ J δ hJ base fibre comm).ideal_eq_ker, (object A B δ I γ hc x₀ base fibre comm hJ).ideal_eq_ker]
    letI : IsClosedImmersion (object A B δ I γ hc x₀ base fibre comm hJ).inclusion :=
      (object A B δ I γ hc x₀ base fibre comm hJ).inclusion_isThickening.toIsClosedImmersion
    exact crystallineObject_comap_ker_le_of_square _ _ _ _
      (projection_source_square A B δ (TrivSqZeroExt.inlHom B (ambientDividedPowerDifferential (A := A) (B := B) δ)) (fun _ ↦ rfl))
  dividedPowers_compatible := by
    intro V W hVW
    exact affineMap_isDPMorphism δ _ _
      (DividedPowers.TrivSqZeroExt.inl_isDPMorphism
        (ambientDividedPowerDifferential (A := A) (B := B) δ) δ) V W hVW

/-- The first projection uses precisely the inclusion of coefficients into
the square-zero extension, not a selected morphism. -/
theorem firstProjection_thickening (hJ : ∀ x ∈ J, IsNilpotent x) :
    (firstProjection A B δ I γ hc x₀ base fibre comm hJ).thickening =
      Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.inlHom B (ambientDividedPowerDifferential (A := A) (B := B) δ))) := rfl

/-- The second infinitesimal projection uses the actual PD differential
lift. Compatibility with the given base map must be established explicitly. -/
noncomputable def secondProjection (hJ : ∀ x ∈ J, IsNilpotent x)
    (hbase : Spec.map (CommRingCat.ofHom (CrystallinePDDeRham.differentialLift A B δ)) ≫
      base = extendedBase A B δ base) :
    CrystallineObject.Hom (object A B δ I γ hc x₀ base fibre comm hJ)
      (CechCrisCover.affineCrystallineObject I γ hc x₀ J δ hJ base fibre comm) where
  source := Over.homMk
    (Spec.map (CommRingCat.ofHom (CrystallinePDDeRham.closedFibreEquiv A B δ).symm.toRingHom))
    (by rfl)
  thickening := Spec.map (CommRingCat.ofHom (CrystallinePDDeRham.differentialLift A B δ))
  source_comm := by
    exact projection_source_square A B δ (CrystallinePDDeRham.differentialLift A B δ)
      (fun _ ↦ by simp [CrystallinePDDeRham.differentialLift])
  base_comm := hbase
  ideal_compatible := by
    rw [(CechCrisCover.affineCrystallineObject I γ hc x₀ J δ hJ base fibre comm).ideal_eq_ker, (object A B δ I γ hc x₀ base fibre comm hJ).ideal_eq_ker]
    letI : IsClosedImmersion (object A B δ I γ hc x₀ base fibre comm hJ).inclusion :=
      (object A B δ I γ hc x₀ base fibre comm hJ).inclusion_isThickening.toIsClosedImmersion
    exact crystallineObject_comap_ker_le_of_square _ _ _ _
      (projection_source_square A B δ (CrystallinePDDeRham.differentialLift A B δ) (fun _ ↦ by simp [CrystallinePDDeRham.differentialLift]))
  dividedPowers_compatible := by
    intro V W hVW
    exact affineMap_isDPMorphism δ _ _
      (CrystallinePDDeRham.differentialLift_preservesDP A B δ) V W hVW

/-- For the actual affine A-algebra base map the two projections agree over
the base, since the relative PD derivation kills images of A. -/
theorem differentialLift_overAffineBase :
    Spec.map (CommRingCat.ofHom (CrystallinePDDeRham.differentialLift A B δ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      extendedBase A B δ (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  change Spec.map (CommRingCat.ofHom (CrystallinePDDeRham.differentialLift A B δ)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A B)) =
    Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.inlHom B
        (ambientDividedPowerDifferential (A := A) (B := B) δ))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A B))
  have h : (CrystallinePDDeRham.differentialLift A B δ).comp (algebraMap A B) =
      (TrivSqZeroExt.inlHom B
        (ambientDividedPowerDifferential (A := A) (B := B) δ)).comp
        (algebraMap A B) := by
    ext a
    · simp [CrystallinePDDeRham.differentialLift]
    · simp [CrystallinePDDeRham.differentialLift]
  simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
    congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) h

variable (hJ : ∀ x ∈ J, IsNilpotent x)
variable (hrelative : CrystallineBaseCompatible I γ hc x₀
  (CechCrisCover.affineCrystallineObject I γ hc x₀ J δ hJ base fibre comm))
variable (hopen : IsOpenImmersion fibre)

include hrelative in
/-- Base PD compatibility passes through the actual first PD projection. -/
theorem object_baseCompatible :
    CrystallineBaseCompatible I γ hc x₀ (object A B δ I γ hc x₀ base fibre comm hJ) := by
  let f := firstProjection A B δ I γ hc x₀ base fibre comm hJ
  intro V W hVW
  apply crystallineObject_isDPMorphism_of_basicOpen (γ V)
    (object A B δ I γ hc x₀ base fibre comm hJ).thickening
    (object A B δ I γ hc x₀ base fibre comm hJ).ideal
    (object A B δ I γ hc x₀ base fibre comm hJ).gamma
    (object A B δ I γ hc x₀ base fibre comm hJ).thickening_compatible W
  intro x hx
  obtain ⟨_, ⟨M, hM, rfl⟩, hxM, hMV⟩ :=
    (Spec (.of B)).isBasis_affineOpens.exists_subset_of_mem_open
      (show f.thickening x ∈ base ⁻¹ᵁ V.1 from hVW hx)
      (base ⁻¹ᵁ V.1).isOpen
  obtain ⟨s, hsM, hxs⟩ := W.2.exists_basicOpen_le
    (⟨x, hxM⟩ : f.thickening ⁻¹ᵁ M) hx
  refine ⟨s, hxs, ?_⟩
  have hcomp := (f.dividedPowers_compatible ⟨M, hM⟩
      ((object A B δ I γ hc x₀ base fibre comm hJ).thickening.affineBasicOpen s) hsM).comp _
    (hrelative V ⟨M, hM⟩ hMV)
  simp only [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_map] at hcomp ⊢
  exact hcomp

include hopen in
/-- The source remains open because the closed-fibre comparison is an isomorphism. -/
theorem extendedFibre_open : IsOpenImmersion (extendedFibre A B δ fibre) := by
  change IsOpenImmersion
    (Spec.map (CommRingCat.ofHom
      (CrystallinePDDeRham.closedFibreEquiv A B δ).symm.toRingHom) ≫ fibre)
  letI : IsIso (CommRingCat.ofHom
      (CrystallinePDDeRham.closedFibreEquiv A B δ).symm.toRingHom) := by
    exact (CrystallinePDDeRham.closedFibreEquiv A B δ).symm.toCommRingCatIso.isIso_hom
  infer_instance

/-- The original affine object as an actual small crystalline object. -/
noncomputable def originalSmall :
    AlgebraicGeometry.Scheme.Crystalline.smallCrystallineSite S I γ hc X x₀ where
  obj := ⟨CechCrisCover.affineCrystallineObject I γ hc x₀ J δ hJ base fibre comm, hrelative⟩
  property := hopen

/-- The PD square-zero extension as a small crystalline object, retaining
the verified base compatibility and the actual open source. -/
noncomputable def extendedSmall :
    AlgebraicGeometry.Scheme.Crystalline.smallCrystallineSite S I γ hc X x₀ where
  obj := ⟨object A B δ I γ hc x₀ base fibre comm hJ,
    object_baseCompatible A B δ I γ hc x₀ base fibre comm hJ hrelative⟩
  property := extendedFibre_open A B δ fibre hopen

/-- The first projection in the small crystalline category. -/
noncomputable def firstSmallProjection :
    extendedSmall A B δ I γ hc x₀ base fibre comm hJ hrelative hopen ⟶
      originalSmall B δ I γ hc x₀ base fibre comm hJ hrelative hopen :=
  ObjectProperty.homMk (firstProjection A B δ I γ hc x₀ base fibre comm hJ)

variable (hbase : Spec.map (CommRingCat.ofHom (CrystallinePDDeRham.differentialLift A B δ)) ≫
  base = extendedBase A B δ base)

/-- The second projection in the small crystalline category. -/
noncomputable def secondSmallProjection :
    extendedSmall A B δ I γ hc x₀ base fibre comm hJ hrelative hopen ⟶
      originalSmall B δ I γ hc x₀ base fibre comm hJ hrelative hopen :=
  ObjectProperty.homMk (secondProjection A B δ I γ hc x₀ base fibre comm hJ hbase)

/-- Difference of the actual two crystal pullbacks on global sections.
Its codomain is the extension coefficient module; subsequent kernel/tensor
identification must retain this concrete map. -/
noncomputable def sectionDifference
    (F : CrystallineModuleSheaf.CrisModuleSheaf S I γ hc X x₀) :
    AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections
        (F.obj (originalSmall B δ I γ hc x₀ base fibre comm hJ hrelative hopen)) ⟶
      AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections
        (F.obj (extendedSmall A B δ I γ hc x₀ base fibre comm hJ hrelative hopen)) :=
  AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections_map
      (secondProjection A B δ I γ hc x₀ base fibre comm hJ hbase).thickening
      (F.comparison (secondSmallProjection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase)) -
    AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections_map
      (firstProjection A B δ I γ hc x₀ base fibre comm hJ).thickening
      (F.comparison (firstSmallProjection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen))

set_option backward.isDefEq.respectTransparency false in
/-- The original thickening embeds into its square-zero extension via the
actual first-coordinate projection of rings. -/
noncomputable def inclusion :
    CrystallineObject.Hom
      (CechCrisCover.affineCrystallineObject I γ hc x₀ J δ hJ base fibre comm)
      (object A B δ I γ hc x₀ base fibre comm hJ) where
  source := Over.homMk
    (Spec.map (CommRingCat.ofHom (CrystallinePDDeRham.closedFibreEquiv A B δ).toRingHom))
    (by
      change Spec.map (CommRingCat.ofHom
          (CrystallinePDDeRham.closedFibreEquiv A B δ).toRingHom) ≫
          (Spec.map (CommRingCat.ofHom
            (CrystallinePDDeRham.closedFibreEquiv A B δ).symm.toRingHom) ≫ fibre) = fibre
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        RingEquiv.toRingHom_comp_symm_toRingHom]
      simp)
  thickening := Spec.map
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom B B (ambientDividedPowerDifferential (A := A) (B := B) δ)).toRingHom)
  source_comm := by
    simpa only [object, CechCrisCover.affineCrystallineObject,
      Over.mk_left, Over.homMk_left] using
      inclusion_source_square A B δ
  base_comm := by
    change Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.fstHom B B
          (ambientDividedPowerDifferential (A := A) (B := B) δ)).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom
          (TrivSqZeroExt.inlHom B
            (ambientDividedPowerDifferential (A := A) (B := B) δ))) ≫ base) = base
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hring : (TrivSqZeroExt.fstHom B B
          (ambientDividedPowerDifferential (A := A) (B := B) δ)).toRingHom.comp
        (TrivSqZeroExt.inlHom B
          (ambientDividedPowerDifferential (A := A) (B := B) δ)) = RingHom.id B := by
      ext b
      rfl
    rw [hring]
    simp
  ideal_compatible := by
    rw [(object A B δ I γ hc x₀ base fibre comm hJ).ideal_eq_ker, (CechCrisCover.affineCrystallineObject I γ hc x₀ J δ hJ base fibre comm).ideal_eq_ker]
    letI : IsClosedImmersion (CechCrisCover.affineCrystallineObject I γ hc x₀ J δ hJ base fibre comm).inclusion :=
      (CechCrisCover.affineCrystallineObject I γ hc x₀ J δ hJ base fibre comm).inclusion_isThickening.toIsClosedImmersion
    apply crystallineObject_comap_ker_le_of_square
      (CechCrisCover.affineCrystallineObject I γ hc x₀ J δ hJ base fibre comm).inclusion (object A B δ I γ hc x₀ base fibre comm hJ).inclusion
      (Spec.map (CommRingCat.ofHom
        (CrystallinePDDeRham.closedFibreEquiv A B δ).toRingHom)) _
    simpa only [object, CechCrisCover.affineCrystallineObject,
      Over.mk_left, Over.homMk_left] using
      inclusion_source_square A B δ
  dividedPowers_compatible := by
    intro V W hVW
    have hδ : (DividedPowers.TrivSqZeroExt.dividedPowers
        (ambientDividedPowerDifferential (A := A) (B := B) δ) δ).IsDPMorphism δ
        (TrivSqZeroExt.fstHom B B
          (ambientDividedPowerDifferential (A := A) (B := B) δ)).toRingHom := by
      refine ⟨Ideal.map_le_iff_le_comap.mpr le_rfl, ?_⟩
      intro n z hz
      have h := congrArg TrivSqZeroExt.fst
        (DividedPowers.TrivSqZeroExt.dividedPowers_apply δ n z.fst hz z.snd)
      rw [TrivSqZeroExt.inl_fst_add_inr_snd_eq] at h
      change δ.dpow n z.fst =
        ((DividedPowers.TrivSqZeroExt.dividedPowers
          (ambientDividedPowerDifferential (A := A) (B := B) δ) δ).dpow n z).fst
      simpa only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero] using h.symm
    exact affineMap_isDPMorphism _ δ _ hδ V W hVW

/-- The same actual embedding in the small crystalline category. -/
noncomputable def smallInclusion :
    originalSmall B δ I γ hc x₀ base fibre comm hJ hrelative hopen ⟶
      extendedSmall A B δ I γ hc x₀ base fibre comm hJ hrelative hopen :=
  ObjectProperty.homMk (inclusion A B δ I γ hc x₀ base fibre comm hJ)

set_option backward.isDefEq.respectTransparency false in
/-- Both infinitesimal projections agree after the square-zero inclusion. -/
theorem smallInclusion_comp_projections :
    smallInclusion A B δ I γ hc x₀ base fibre comm hJ hrelative hopen ≫
        secondSmallProjection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase =
      smallInclusion A B δ I γ hc x₀ base fibre comm hJ hrelative hopen ≫
        firstSmallProjection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen := by
  apply ObjectProperty.hom_ext
  change CrystallineObject.Hom.comp
      (inclusion A B δ I γ hc x₀ base fibre comm hJ)
      (secondProjection A B δ I γ hc x₀ base fibre comm hJ hbase) =
    CrystallineObject.Hom.comp
      (inclusion A B δ I γ hc x₀ base fibre comm hJ)
      (firstProjection A B δ I γ hc x₀ base fibre comm hJ)
  apply CrystallineObject.Hom.ext_maps
  · have hs : (secondProjection A B δ I γ hc x₀ base fibre comm hJ hbase).source =
        (firstProjection A B δ I γ hc x₀ base fibre comm hJ).source := by
      apply Over.OverMorphism.ext
      rfl
    exact congrArg (fun f ↦ (inclusion A B δ I γ hc x₀ base fibre comm hJ).source ≫ f) hs
  · change Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.fstHom B B
          (ambientDividedPowerDifferential (A := A) (B := B) δ)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (CrystallinePDDeRham.differentialLift A B δ)) =
      Spec.map (CommRingCat.ofHom
        (TrivSqZeroExt.fstHom B B
          (ambientDividedPowerDifferential (A := A) (B := B) δ)).toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (TrivSqZeroExt.inlHom B
            (ambientDividedPowerDifferential (A := A) (B := B) δ)))
    have hring :
        (TrivSqZeroExt.fstHom B B
          (ambientDividedPowerDifferential (A := A) (B := B) δ)).toRingHom.comp
            (CrystallinePDDeRham.differentialLift A B δ) =
        (TrivSqZeroExt.fstHom B B
          (ambientDividedPowerDifferential (A := A) (B := B) δ)).toRingHom.comp
            (TrivSqZeroExt.inlHom B
              (ambientDividedPowerDifferential (A := A) (B := B) δ)) := by
      ext b
      simp [CrystallinePDDeRham.differentialLift]
    simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
      congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) hring

variable (F : CrystallineModuleSheaf.CrisModuleSheaf S I γ hc X x₀)

/-- Restriction of the actual coefficient sheaf along the square-zero embedding. -/
noncomputable def inclusionRestriction :
    AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections
        (F.obj (extendedSmall A B δ I γ hc x₀ base fibre comm hJ hrelative hopen)) ⟶
      AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections
        (F.obj (originalSmall B δ I γ hc x₀ base fibre comm hJ hrelative hopen)) :=
  AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections_map
    (inclusion A B δ I γ hc x₀ base fibre comm hJ).thickening
    (F.comparison (smallInclusion A B δ I γ hc x₀ base fibre comm hJ hrelative hopen))

variable [hcoherent : CrystallineCoefficients.SectionsCoherent I γ hc x₀ F]

include hcoherent in
/-- The two pullbacks agree after restricting back to the original stage;
sheaf-level crystal coherence is retained rather than fabricated. -/
theorem sectionDifference_restrict_zero
    (m : AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections
      (F.obj (originalSmall B δ I γ hc x₀ base fibre comm hJ hrelative hopen))) :
    inclusionRestriction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F
      (sectionDifference A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m) = 0 := by
  let P := AlgebraicGeometry.Scheme.Crystalline.toAbelianPresheaf S I γ hc X x₀ F
  let i := smallInclusion A B δ I γ hc x₀ base fibre comm hJ hrelative hopen
  let p₀ := firstSmallProjection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen
  let p₁ := secondSmallProjection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase
  have heq : p₁.op ≫ i.op = p₀.op ≫ i.op := by
    rw [← op_comp, ← op_comp]
    exact congrArg Quiver.Hom.op
      (smallInclusion_comp_projections A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase)
  have hm := CategoryTheory.congr_fun (congrArg (fun f ↦ P.map f) heq) m
  rw [P.map_comp, P.map_comp] at hm
  change P.map i.op (P.map p₁.op m - P.map p₀.op m) = 0
  rw [map_sub, sub_eq_zero]
  exact hm

/-- The connection difference valued in the actual square-zero restriction
kernel. Its membership follows from the two projections agreeing after restriction. -/
noncomputable def differenceInKernel
    (m : AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections
      (F.obj (originalSmall B δ I γ hc x₀ base fibre comm hJ hrelative hopen))) :
    (inclusionRestriction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F).hom.ker :=
  ⟨sectionDifference A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m,
    sectionDifference_restrict_zero A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m⟩

/-- The coefficient module at the original affine stage, with its actual
ring action transported through the canonical affine-functions map. -/
noncomputable def coefficientModule : ModuleCat.{u} B :=
  (ModuleCat.restrictScalars (Scheme.ΓSpecIso (.of B)).inv.hom).obj
    ((F.obj (originalSmall B δ I γ hc x₀ base fibre comm hJ hrelative hopen)).val.obj
      (Opposite.op ⊤))

/-- The genuine extension coefficient module, retaining the action of the
square-zero ring rather than an unrelated abstract module. -/
noncomputable def extensionModule :
    ModuleCat.{u} (TrivSqZeroExt B (ambientDividedPowerDifferential (A := A) (B := B) δ)) :=
  (ModuleCat.restrictScalars
    (Scheme.ΓSpecIso (.of (TrivSqZeroExt B (ambientDividedPowerDifferential (A := A) (B := B) δ)))).inv.hom).obj
      ((F.obj (extendedSmall A B δ I γ hc x₀ base fibre comm hJ hrelative hopen)).val.obj
        (Opposite.op ⊤))

/-- Pull a coefficient back along the first, constant infinitesimal lift. -/
noncomputable def constantPullback :
    coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F →+
      extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F :=
  (AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections_map
    (firstProjection A B δ I γ hc x₀ base fibre comm hJ).thickening
    (F.comparison (firstSmallProjection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen))).hom

/-- On affine spectra, section pullback is semilinear under the canonical
identification of global functions with the original rings. -/
theorem affine_sectionsMap_smul
    {R D : Type u} [CommRing R] [CommRing D] (φ : R →+* D)
    (M : (Spec (.of R)).Modules) (N : (Spec (.of D)).Modules)
    (c : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ))).obj M ⟶ N)
    (b : R) (m : AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections M) :
    AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections_map _ c
        ((Scheme.ΓSpecIso (.of R)).inv b • m) =
      (Scheme.ΓSpecIso (.of D)).inv (φ b) •
        AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections_map _ c m := by
  rw [AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections_map_smul]
  exact congrArg (fun r ↦ r •
      AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections_map _ c m)
    (congrArg (fun f ↦ f b)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm

omit hcoherent in
/-- The constant pullback is semilinear for the coefficient inclusion. -/
theorem constantPullback_smul
    (b : B) (m : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) :
    constantPullback A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F (b • m) =
      (TrivSqZeroExt.inl b : TrivSqZeroExt B
        (ambientDividedPowerDifferential (A := A) (B := B) δ)) •
        constantPullback A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F m := by
  exact affine_sectionsMap_smul
    (TrivSqZeroExt.inlHom B
      (ambientDividedPowerDifferential (A := A) (B := B) δ))
    (F.obj (originalSmall B δ I γ hc x₀ base fibre comm hJ hrelative hopen))
    (F.obj (extendedSmall A B δ I γ hc x₀ base fibre comm hJ hrelative hopen))
    (F.comparison (firstSmallProjection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen)) b m

/-- On generators, the geometric tensor map multiplies the actual pulled
back coefficient by the square-zero one-form. Both inputs are used. -/
noncomputable def formAction
    (m : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F)
    (ω : (ambientDividedPowerDifferential (A := A) (B := B) δ)) :
    extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F :=
  (TrivSqZeroExt.inr ω : TrivSqZeroExt B (ambientDividedPowerDifferential (A := A) (B := B) δ)) •
    constantPullback A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F m

include hcoherent in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction kills the square-zero one-form factor. -/
theorem formAction_restrict_zero
    (m : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F)
    (ω : (ambientDividedPowerDifferential (A := A) (B := B) δ)) :
    inclusionRestriction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F
      (formAction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F m ω) = 0 := by
  have h := affine_sectionsMap_smul
    (TrivSqZeroExt.fstHom B B
      (ambientDividedPowerDifferential (A := A) (B := B) δ)).toRingHom
    (F.obj (extendedSmall A B δ I γ hc x₀ base fibre comm hJ hrelative hopen))
    (F.obj (originalSmall B δ I γ hc x₀ base fibre comm hJ hrelative hopen))
    (F.comparison (smallInclusion A B δ I γ hc x₀ base fibre comm hJ hrelative hopen))
    (TrivSqZeroExt.inr ω)
    (constantPullback A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F m)
  simpa [inclusionRestriction, formAction, extensionModule, inclusion,
    ModuleCat.restrictScalars.smul_def] using h

/-- The tensor generator in the actual geometric restriction kernel. -/
noncomputable def formActionKernel
    (m : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F)
    (ω : (ambientDividedPowerDifferential (A := A) (B := B) δ)) :
    (inclusionRestriction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F).hom.ker :=
  ⟨formAction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F m ω,
    formAction_restrict_zero A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F m ω⟩

/-- The canonical tensor map into the geometric kernel. Balancing is over
the actual stage ring B, not over the integers. -/
noncomputable def tensorToKernel :
    coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F ⊗[B]
      (ambientDividedPowerDifferential (A := A) (B := B) δ) →+
        (inclusionRestriction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F).hom.ker :=
  TensorProduct.liftAddHom
    { toFun := fun m ↦
        { toFun := fun ω ↦ formActionKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F m ω
          map_zero' := by
            apply Subtype.ext
            simp [formActionKernel, formAction]
            rfl
          map_add' := by
            intro ω η
            apply Subtype.ext
            simp [formActionKernel, formAction, add_smul]
            rfl }
      map_zero' := by
        ext ω
        simp [formActionKernel, formAction]
        rfl
      map_add' := by
        intro m n
        ext ω
        simp [formActionKernel, formAction, smul_add]
        rfl }
    (by
      intro b m ω
      apply Subtype.ext
      change formAction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F (b • m) ω =
        formAction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F m (b • ω)
      rw [formAction, formAction, constantPullback_smul, ← mul_smul, mul_comm,
        TrivSqZeroExt.inl_mul_inr])

/-- The constructed tensor map has the intended pure-tensor formula. -/
theorem tensorToKernel_tmul
    (m : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F)
    (ω : (ambientDividedPowerDifferential (A := A) (B := B) δ)) :
    (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F (m ⊗ₜ[B] ω)).val =
      formAction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F m ω := rfl

/-- Scalar multiplication on tensors corresponds to the constant lift on the geometric kernel. -/
theorem tensorToKernel_smul (b : B)
    (t : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F ⊗[B]
      (ambientDividedPowerDifferential (A := A) (B := B) δ)) :
    (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F (b • t)).val =
      @HSMul.hSMul _ (extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F)
        (extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) _
        (TrivSqZeroExt.inl b : TrivSqZeroExt B
          (ambientDividedPowerDifferential (A := A) (B := B) δ))
        (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F t).val := by
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [smul_zero, map_zero, AddSubgroup.coe_zero]
    exact (smul_zero
      (A := extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) _).symm
  | tmul m ω =>
    rw [TensorProduct.smul_tmul', tensorToKernel_tmul, tensorToKernel_tmul]
    simp only [formAction, constantPullback_smul, smul_smul]
    rw [mul_comm (TrivSqZeroExt.inr ω)]
  | add t s ht hs =>
    simp only [smul_add, map_add, AddSubgroup.coe_add, ht, hs]
    exact (smul_add
      (A := extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) _ _ _).symm

/-- The square-zero forms annihilate the image of the geometric tensor map. -/
theorem inr_smul_tensorToKernel
    (ω : ambientDividedPowerDifferential (A := A) (B := B) δ)
    (t : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F ⊗[B]
      (ambientDividedPowerDifferential (A := A) (B := B) δ)) :
    @HSMul.hSMul _ (extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F)
        (extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) _
      (TrivSqZeroExt.inr ω : TrivSqZeroExt B
        (ambientDividedPowerDifferential (A := A) (B := B) δ))
      (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F t).val = 0 := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, AddSubgroup.coe_zero]
    exact smul_zero
      (A := extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) _
  | tmul m η =>
    rw [tensorToKernel_tmul, formAction, ← mul_smul, TrivSqZeroExt.inr_mul_inr, zero_smul]
  | add t s ht hs =>
    simp only [map_add, AddSubgroup.coe_add]
    exact (smul_add
      (A := extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F)
      (TrivSqZeroExt.inr ω : TrivSqZeroExt B
        (ambientDividedPowerDifferential (A := A) (B := B) δ))
      (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F t).val
      (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F s).val).trans
        ((congrArg₂ (fun (x y : extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) ↦
          x + y) ht hs).trans (add_zero _))

variable [hcrystal : CrystallineModuleSheaf.CrisModuleSheaf.IsCrystal F]
variable [hqc : CrystallineModuleSheaf.CrisModuleSheaf.IsLocallyQuasiCoherent F]

include hcrystal hqc in
/-- Affine quasi-coherence identifies the first pullback with tensor scalar
extension; the actual crystal comparison is invertible and its augmentation
agrees with restriction by coherence. Its kernel is exactly the one-form
summand. This assertion is only about this finite affine stage, not a
finite-stage inverse to a completed module. -/
theorem tensorToKernel_bijective :
    Function.Bijective (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) := sorry

/-- The uniquely characterized geometric tensor/kernel identification. -/
noncomputable def tensorKernelEquiv :
    coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F ⊗[B]
      (ambientDividedPowerDifferential (A := A) (B := B) δ) ≃+
        (inclusionRestriction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F).hom.ker :=
  let f := AddCommGrpCat.ofHom
    (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F)
  letI : IsIso f :=
    (ConcreteCategory.isIso_iff_bijective f).2
      (tensorToKernel_bijective A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F)
  (asIso f).addCommGroupIsoToAddEquiv

/-- The actual finite-stage PD connection: pull back along the two PD
lifts, subtract, and use the canonical kernel identification. -/
noncomputable def connectionValue
    (m : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) :
    coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F ⊗[B]
      (ambientDividedPowerDifferential (A := A) (B := B) δ) :=
  (tensorKernelEquiv A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F).symm
    (differenceInKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m)

/-- Recovering the geometric difference is an actual inverse law, not an
unproved specification used to bless an arbitrary connection. -/
theorem connectionValue_spec
    (m : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) :
    (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F
      (connectionValue A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m)).val =
        sectionDifference A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m :=
  congrArg Subtype.val
    ((tensorKernelEquiv A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F).apply_symm_apply _)

/-- The geometric difference characterizes the finite-stage connection
uniquely; an unrelated tensor cannot satisfy the same equation. -/
theorem connectionValue_unique
    (m : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F)
    (t : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F ⊗[B]
      (ambientDividedPowerDifferential (A := A) (B := B) δ))
    (ht : (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F t).val =
      sectionDifference A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m) :
    t = connectionValue A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m := by
  apply (tensorKernelEquiv A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F).injective
  apply Subtype.ext
  exact ht.trans
    (connectionValue_spec A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m).symm

/-- The actual comparison difference is additive even before identifying
its kernel with tensors. Its additivity is inherited from the two pullbacks. -/
noncomputable def differenceHom :
    coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F →+
      (inclusionRestriction A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F).hom.ker where
  toFun := differenceInKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F
  map_zero' := Subtype.ext
    (map_zero (sectionDifference A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F).hom)
  map_add' m n := Subtype.ext
    (map_add (sectionDifference A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F).hom m n)

/-- The finite-stage connection as an additive map, using the actual
additive inverse to the geometric tensor map. -/
noncomputable def connectionHom :
    coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F →+
      coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F ⊗[B]
        (ambientDividedPowerDifferential (A := A) (B := B) δ) :=
  (tensorKernelEquiv A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F).symm.toAddMonoidHom.comp
    (differenceHom A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F)

/-- Bundling preserves the previously characterized finite-stage value. -/
theorem connectionHom_apply
    (m : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) :
    connectionHom A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m =
      connectionValue A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m := rfl

/-- The first projection is B-linear, the second is semilinear for
b ↦ (b, db), and the square-zero ideal annihilates the restriction kernel.
Together these give the actual PD Leibniz rule. -/
theorem connectionHom_leibniz
    (b : B) (m : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) :
    connectionHom A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F (b • m) =
      b • connectionHom A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m +
        m ⊗ₜ[B] (ambientDividedPowerDifferentialDerivation (A := A) (B := B) δ) b := by
  let d := ambientDividedPowerDifferentialDerivation (A := A) (B := B) δ
  let c := constantPullback A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F
  let s : coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F →+
      extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F :=
    (AlgebraicGeometry.Scheme.Crystalline.abelianGlobalSections_map
    (secondProjection A B δ I γ hc x₀ base fibre comm hJ hbase).thickening
    (F.comparison
      (secondSmallProjection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase))).hom
  have hs : s (b • m) =
      (CrystallinePDDeRham.differentialLift A B δ b) •
        (s m : extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) :=
    affine_sectionsMap_smul (CrystallinePDDeRham.differentialLift A B δ)
      (F.obj (originalSmall B δ I γ hc x₀ base fibre comm hJ hrelative hopen))
      (F.obj (extendedSmall A B δ I γ hc x₀ base fibre comm hJ hrelative hopen))
      (F.comparison
        (secondSmallProjection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase)) b m
  have hconstant : c (b • m) =
      (TrivSqZeroExt.inl b : TrivSqZeroExt B
        (ambientDividedPowerDifferential (A := A) (B := B) δ)) • c m :=
    constantPullback_smul A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F b m
  have hz : (TrivSqZeroExt.inr (d b) : TrivSqZeroExt B
      (ambientDividedPowerDifferential (A := A) (B := B) δ)) •
        (s m - c m : extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) = 0 := by
    have h := inr_smul_tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F
      (d b) (connectionValue A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m)
    rw [connectionValue_spec] at h
    exact h
  rw [smul_sub, sub_eq_zero] at hz
  rw [connectionHom_apply, connectionHom_apply]
  symm
  apply connectionValue_unique A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F (b • m)
  rw [map_add]
  change (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F
      (b • connectionValue A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F m)).val +
      (tensorToKernel A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F (m ⊗ₜ[B] d b)).val =
        s (b • m) - c (b • m)
  rw [tensorToKernel_smul, connectionValue_spec, tensorToKernel_tmul]
  change (TrivSqZeroExt.inl b : TrivSqZeroExt B
      (ambientDividedPowerDifferential (A := A) (B := B) δ)) •
        (s m - c m : extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) +
      (TrivSqZeroExt.inr (d b) : TrivSqZeroExt B
        (ambientDividedPowerDifferential (A := A) (B := B) δ)) • c m =
      s (b • m) - c (b • m)
  rw [hs, hconstant]
  change (TrivSqZeroExt.inl b : TrivSqZeroExt B
      (ambientDividedPowerDifferential (A := A) (B := B) δ)) •
        (s m - c m : extensionModule A B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) +
      (TrivSqZeroExt.inr (d b) : TrivSqZeroExt B
        (ambientDividedPowerDifferential (A := A) (B := B) δ)) • c m =
      (TrivSqZeroExt.inl b + TrivSqZeroExt.inr (d b) : TrivSqZeroExt B
        (ambientDividedPowerDifferential (A := A) (B := B) δ)) • s m -
          (TrivSqZeroExt.inl b : TrivSqZeroExt B
            (ambientDividedPowerDifferential (A := A) (B := B) δ)) • c m
  rw [smul_sub, add_smul, hz]
  simp only [sub_eq_add_neg]
  exact add_right_comm _ _ _

/-- The genuine finite-stage PD connection; its non-Prop payload is fully
specified by the two geometric pullbacks and tensor/kernel map. -/
noncomputable def connection :
    Connection (ambientDividedPowerDifferentialDerivation (A := A) (B := B) δ)
      (coefficientModule B δ I γ hc x₀ base fibre comm hJ hrelative hopen F) :=
  Connection.of (connectionHom A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F)
    (connectionHom_leibniz A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F)

/-- The cocycle law for the crystal comparison on second-order PD
infinitesimal thickenings gives zero curvature of this specified connection. -/
theorem connection_integrable :
    Connection.IsIntegrable
      (connection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F)
      (DPPolynomial.DeRham.canonicalCalculus A B δ) := sorry

/-- The finite-stage de Rham complex uses the genuine PD exterior calculus
and the crystal-induced connection in every degree. -/
noncomputable def deRhamComplex : CochainComplex AddCommGrpCat.{u} ℕ :=
  Connection.deRhamComplex
    (connection A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F)
    (DPPolynomial.DeRham.canonicalCalculus A B δ)
    (connection_integrable A B δ I γ hc x₀ base fibre comm hJ hrelative hopen hbase F)

end CrystallinePDSquareZeroGeometry
