module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Divisor
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.MorphismProperties
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DeltaDimension

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLineFamily

/-- The relative product `X ×ₛ ℙ¹ₛ` in which a projective-line family lives. -/
abbrev space {S : Scheme.{u}} (X : Over S) : Scheme.{u} :=
  pullback X.hom (ProjectiveSpace.toBase 1 S)

/-- The inverse image on `W` of the zero divisor of the relative projective line. -/
noncomputable def zeroDivisor {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : W.subscheme.IdealSheafData :=
  (ProjectiveLine.Relative.zeroDivisor S).comap
    (W.subschemeι ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S))

/-- The zero fiber is the ideal-sheaf pullback of the relative zero divisor. -/
theorem zeroDivisor_def {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) :
    zeroDivisor X W = (ProjectiveLine.Relative.zeroDivisor S).comap
      (W.subschemeι ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S)) := rfl

/-- The inverse image on `W` of the infinity divisor of the relative projective line. -/
noncomputable def infinityDivisor {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : W.subscheme.IdealSheafData :=
  (ProjectiveLine.Relative.infinityDivisor S).comap
    (W.subschemeι ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S))

/-- The infinity fiber is the ideal-sheaf pullback of the relative infinity divisor. -/
theorem infinityDivisor_def {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) :
    infinityDivisor X W = (ProjectiveLine.Relative.infinityDivisor S).comap
      (W.subschemeι ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S)) := rfl

/-- The composite morphism from the zero fiber of `W` to `X`. -/
noncomputable def zeroToX {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : (zeroDivisor X W).subscheme ⟶ X.left :=
  (zeroDivisor X W).subschemeι ≫ W.subschemeι ≫
    pullback.fst X.hom (ProjectiveSpace.toBase 1 S)

/-- The zero-fiber morphism is the composite through `W ⊆ X ×ₛ ℙ¹ₛ`. -/
theorem zeroToX_def {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) :
    zeroToX X W = (zeroDivisor X W).subschemeι ≫ W.subschemeι ≫
      pullback.fst X.hom (ProjectiveSpace.toBase 1 S) := rfl

/-- The composite morphism from the infinity fiber of `W` to `X`. -/
noncomputable def infinityToX {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : (infinityDivisor X W).subscheme ⟶ X.left :=
  (infinityDivisor X W).subschemeι ≫ W.subschemeι ≫
    pullback.fst X.hom (ProjectiveSpace.toBase 1 S)

/-- The infinity-fiber morphism is the composite through `W ⊆ X ×ₛ ℙ¹ₛ`. -/
theorem infinityToX_def {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) :
    infinityToX X W = (infinityDivisor X W).subschemeι ≫ W.subschemeι ≫
      pullback.fst X.hom (ProjectiveSpace.toBase 1 S) := rfl

/- The integral coordinate loci are the reduced images of the endpoint sections.
The infinity chart calculation is also used downstream in `GysinAtInfinity`; it is repeated here
because that module imports this one. -/
section EndpointCoordinateGeometry

set_option backward.isDefEq.respectTransparency false

variable (R : Type u) [CommRing R]

private abbrev chartSpecIso : (ProjectiveLine.chartY R).toScheme ≅
    Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) R)) :=
  ProjectiveLine.chartYIso R ≪≫ AffineSpace.SpecIso _ (.of R)

private theorem chartSpecIso_hom : (chartSpecIso R).hom =
    (Proj.basicOpenIsoSpec (ProjectiveLine.grading R) (ProjectiveLine.y R)
      (MvPolynomial.isHomogeneous_X R (1 : Fin 2)) Nat.zero_lt_one).hom ≫
      Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.affineChartHom (R := R) 1 1 Equiv.ulift.symm)) := by
  simp only [chartSpecIso, ProjectiveLine.chartYIso, ProjectiveSpace.CoordinateChart.iso,
    ProjectiveSpace.CoordinateChart.isoWith, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Functor.mapIso_inv,
    Iso.op_inv, Scheme.Spec_map]
  erw [Iso.inv_hom_id]
  rfl

private theorem chartSpecIso_variable_mem (q : (ProjectiveLine.chartY R).toScheme) :
    MvPolynomial.X (ULift.up (0 : Fin 1)) ∈ ((chartSpecIso R).hom q).asIdeal ↔
      ProjectiveLine.x R ∈ q.1.asHomogeneousIdeal := by
  let t : HomogeneousLocalization.NumDenSameDeg (ProjectiveLine.grading R)
      (Submonoid.powers (ProjectiveLine.y R)) :=
    ⟨1, ⟨ProjectiveLine.x R, MvPolynomial.isHomogeneous_X R (0 : Fin 2)⟩,
      ⟨ProjectiveLine.y R, MvPolynomial.isHomogeneous_X R (1 : Fin 2)⟩, ⟨1, by simp⟩⟩
  have hratio : HomogeneousLocalization.mk t =
      ProjectiveSpace.affineChartHom (R := R) 1 1 Equiv.ulift.symm
        (MvPolynomial.X (ULift.up (0 : Fin 1))) := by
    simp only [ProjectiveSpace.affineChartHom_X]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (ProjectiveLine.y R))
    simp [t, ProjectiveSpace.coordinateRatio, HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
  rw [chartSpecIso_hom]
  change ProjectiveSpace.affineChartHom (R := R) 1 1 Equiv.ulift.symm
    (MvPolynomial.X (ULift.up (0 : Fin 1))) ∈
      (((Proj.basicOpenIsoSpec (ProjectiveLine.grading R) (ProjectiveLine.y R)
        (MvPolynomial.isHomogeneous_X R (1 : Fin 2)) Nat.zero_lt_one).hom) q).asIdeal ↔ _
  rw [← hratio]
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (ProjectiveLine.grading R) q t

private abbrev evalZero : MvPolynomial (ULift.{u} (Fin 1)) R →+* R :=
  MvPolynomial.eval₂Hom (RingHom.id R) (fun _ => 0)

private theorem mem_range_evalZero (p : PrimeSpectrum (MvPolynomial (ULift.{u} (Fin 1)) R)) :
    p ∈ Set.range (PrimeSpectrum.comap (evalZero R)) ↔
      MvPolynomial.X (ULift.up (0 : Fin 1)) ∈ p.asIdeal := by
  constructor
  · rintro ⟨q, rfl⟩
    change evalZero R (MvPolynomial.X (ULift.up (0 : Fin 1))) ∈ q.asIdeal
    simp [evalZero]
  · intro hp
    refine ⟨PrimeSpectrum.comap MvPolynomial.C p, ?_⟩
    have hm : (Ideal.Quotient.mk p.asIdeal).comp (MvPolynomial.C.comp (evalZero R)) =
        Ideal.Quotient.mk p.asIdeal := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [evalZero]
      · intro j
        have hj : MvPolynomial.X j ∈ p.asIdeal := by
          simpa only [Subsingleton.elim j (ULift.up (0 : Fin 1))] using hp
        simp [evalZero, Ideal.Quotient.eq_zero_iff_mem.mpr hj]
    apply PrimeSpectrum.ext
    ext f
    change MvPolynomial.C (evalZero R f) ∈ p.asIdeal ↔ f ∈ p.asIdeal
    simpa only [← Ideal.Quotient.eq_zero_iff_mem, RingHom.comp_apply] using
      (congrArg (fun z => z = 0) (RingHom.congr_fun hm f)).to_iff

private theorem affineLineZero_spec :
    ProjectiveLine.affineLineZero R ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of R)).hom =
      Spec.map (CommRingCat.ofHom (evalZero R)) := by
  apply (cancel_mono (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of R)).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply AffineSpace.hom_ext
  · simp only [ProjectiveLine.affineLineZero, AffineSpace.homOfVector_over,
      Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    symm
    rw [Spec.map_eq_id]
    ext r : 2
    simp [evalZero]
  · intro j
    rw [ProjectiveLine.affineLineZero, AffineSpace.homOfVector_appTop_coord,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    change 0 = (Scheme.ΓSpecIso (CommRingCat.of R)).inv (evalZero R (MvPolynomial.X j))
    simp [evalZero]

private theorem affineLineZero_chartSpec :
    (ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartYIso R).inv) ≫
      (chartSpecIso R).hom = Spec.map (CommRingCat.ofHom (evalZero R)) := by
  simpa only [chartSpecIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc] using
    affineLineZero_spec R

private theorem range_infinitySection : Set.range (ProjectiveLine.infinitySection R) =
    ProjectiveSpectrum.zeroLocus (ProjectiveLine.grading R) {ProjectiveLine.x R} := by
  ext p
  change p ∈ Set.range (ProjectiveLine.infinitySection R) ↔
    ({ProjectiveLine.x R} : Set _) ⊆ p.asHomogeneousIdeal
  rw [Set.singleton_subset_iff]
  constructor
  · rintro ⟨z, rfl⟩
    let q : (ProjectiveLine.chartY R).toScheme :=
      (ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartYIso R).inv) z
    change ProjectiveLine.x R ∈ q.1.asHomogeneousIdeal
    apply (chartSpecIso_variable_mem R q).mp
    change MvPolynomial.X (ULift.up (0 : Fin 1)) ∈
      (((ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartYIso R).inv) ≫
        (chartSpecIso R).hom) z).asIdeal
    rw [affineLineZero_chartSpec]
    change evalZero R (MvPolynomial.X (ULift.up (0 : Fin 1))) ∈ z.asIdeal
    simp [evalZero]
  · intro hp
    have hcover : ProjectiveLine.chartX R ⊔ ProjectiveLine.chartY R = ⊤ :=
      ProjectiveLine.charts_cover R
    have hpcover : p ∈ ProjectiveLine.chartX R ∨ p ∈ ProjectiveLine.chartY R := by
      change p ∈ ProjectiveLine.chartX R ⊔ ProjectiveLine.chartY R
      rw [hcover]
      trivial
    have hpY : p ∈ ProjectiveLine.chartY R := by
      rcases hpcover with h | h
      · exact False.elim (h hp)
      · exact h
    let q : (ProjectiveLine.chartY R).toScheme := ⟨p, hpY⟩
    obtain ⟨z, hz⟩ := (mem_range_evalZero R ((chartSpecIso R).hom q)).mpr
      ((chartSpecIso_variable_mem R q).mpr hp)
    have hq : (ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartYIso R).inv) z = q := by
      apply (chartSpecIso R).hom.homeomorph.injective
      change (((ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartYIso R).inv) ≫
        (chartSpecIso R).hom) z) = _
      rw [affineLineZero_chartSpec]
      exact hz
    exact ⟨z, congrArg Subtype.val hq⟩

-- Use mathlib's closed-immersion instances rather than the unfinished ringed-space bridge.
attribute [-instance] RingedSpace.IsClosedImmersion.toScheme in
private theorem integralInfinityDivisor_eq_ker :
    Scheme.IdealSheafData.vanishingIdeal (ProjectiveLine.Relative.infinityCoordinateLocus.{u}) =
      (ProjectiveLine.infinitySection (ULift.{u} ℤ)).ker := by
  let i := ProjectiveLine.infinitySection (ULift.{u} ℤ)
  haveI : _root_.IsReduced (ULift.{u} ℤ) :=
    isReduced_of_injective ULift.ringEquiv ULift.ringEquiv.injective
  haveI : IsSeparated (ProjectiveLine.toSpec (ULift.{u} ℤ)) :=
    ProjectiveLine.toSpec_isSeparated (ULift.{u} ℤ)
  haveI : IsClosedImmersion (i ≫ ProjectiveLine.toSpec (ULift.{u} ℤ)) := by
    change IsClosedImmersion (ProjectiveLine.infinitySection (ULift.{u} ℤ) ≫ _)
    rw [ProjectiveLine.infinitySection_toSpec]
    infer_instance
  haveI : IsClosedImmersion i := IsClosedImmersion.of_comp i (ProjectiveLine.toSpec (ULift.{u} ℤ))
  have hs : i.ker.support = ProjectiveLine.Relative.infinityCoordinateLocus := by
    apply TopologicalSpace.Closeds.ext
    rw [Scheme.Hom.support_ker, range_infinitySection]
    exact (ProjectiveSpectrum.isClosed_zeroLocus _ _).closure_eq
  have hr : i.ker.radical = i.ker := by
    ext U : 2
    rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
    exact Ideal.radical_eq_iff.mpr (Ideal.isRadical_bot.comap _)
  rw [← hs, Scheme.IdealSheafData.vanishingIdeal_support, hr]

private abbrev zeroChartSpecIso : (ProjectiveLine.chartX R).toScheme ≅
    Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) R)) :=
  ProjectiveLine.chartXIso R ≪≫ AffineSpace.SpecIso _ (.of R)

private theorem zeroChartSpecIso_hom : (zeroChartSpecIso R).hom =
    (Proj.basicOpenIsoSpec (ProjectiveLine.grading R) (ProjectiveLine.x R)
      (MvPolynomial.isHomogeneous_X R (0 : Fin 2)) Nat.zero_lt_one).hom ≫
      Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.affineChartHom (R := R) 1 0 Equiv.ulift.symm)) := by
  simp only [zeroChartSpecIso, ProjectiveLine.chartXIso, ProjectiveSpace.CoordinateChart.iso,
    ProjectiveSpace.CoordinateChart.isoWith, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Functor.mapIso_inv,
    Iso.op_inv, Scheme.Spec_map]
  erw [Iso.inv_hom_id]
  rfl

private theorem zeroChartSpecIso_variable_mem (q : (ProjectiveLine.chartX R).toScheme) :
    MvPolynomial.X (ULift.up (0 : Fin 1)) ∈ ((zeroChartSpecIso R).hom q).asIdeal ↔
      ProjectiveLine.y R ∈ q.1.asHomogeneousIdeal := by
  let t : HomogeneousLocalization.NumDenSameDeg (ProjectiveLine.grading R)
      (Submonoid.powers (ProjectiveLine.x R)) :=
    ⟨1, ⟨ProjectiveLine.y R, MvPolynomial.isHomogeneous_X R (1 : Fin 2)⟩,
      ⟨ProjectiveLine.x R, MvPolynomial.isHomogeneous_X R (0 : Fin 2)⟩, ⟨1, by simp⟩⟩
  have hratio : HomogeneousLocalization.mk t =
      ProjectiveSpace.affineChartHom (R := R) 1 0 Equiv.ulift.symm
        (MvPolynomial.X (ULift.up (0 : Fin 1))) := by
    simp only [ProjectiveSpace.affineChartHom_X]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (ProjectiveLine.x R))
    simp [t, ProjectiveSpace.coordinateRatio, HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
  rw [zeroChartSpecIso_hom]
  change ProjectiveSpace.affineChartHom (R := R) 1 0 Equiv.ulift.symm
    (MvPolynomial.X (ULift.up (0 : Fin 1))) ∈
      (((Proj.basicOpenIsoSpec (ProjectiveLine.grading R) (ProjectiveLine.x R)
        (MvPolynomial.isHomogeneous_X R (0 : Fin 2)) Nat.zero_lt_one).hom) q).asIdeal ↔ _
  rw [← hratio]
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (ProjectiveLine.grading R) q t

private theorem affineLineZero_zeroChartSpec :
    (ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartXIso R).inv) ≫
      (zeroChartSpecIso R).hom = Spec.map (CommRingCat.ofHom (evalZero R)) := by
  simpa only [zeroChartSpecIso, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc] using
    affineLineZero_spec R

private theorem range_zeroSection : Set.range (ProjectiveLine.zeroSection R) =
    ProjectiveSpectrum.zeroLocus (ProjectiveLine.grading R) {ProjectiveLine.y R} := by
  ext p
  change p ∈ Set.range (ProjectiveLine.zeroSection R) ↔
    ({ProjectiveLine.y R} : Set _) ⊆ p.asHomogeneousIdeal
  rw [Set.singleton_subset_iff]
  constructor
  · rintro ⟨z, rfl⟩
    let q : (ProjectiveLine.chartX R).toScheme :=
      (ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartXIso R).inv) z
    change ProjectiveLine.y R ∈ q.1.asHomogeneousIdeal
    apply (zeroChartSpecIso_variable_mem R q).mp
    change MvPolynomial.X (ULift.up (0 : Fin 1)) ∈
      (((ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartXIso R).inv) ≫
        (zeroChartSpecIso R).hom) z).asIdeal
    rw [affineLineZero_zeroChartSpec]
    change evalZero R (MvPolynomial.X (ULift.up (0 : Fin 1))) ∈ z.asIdeal
    simp [evalZero]
  · intro hp
    have hcover : ProjectiveLine.chartY R ⊔ ProjectiveLine.chartX R = ⊤ := by
      rw [sup_comm]
      exact ProjectiveLine.charts_cover R
    have hpcover : p ∈ ProjectiveLine.chartY R ∨ p ∈ ProjectiveLine.chartX R := by
      change p ∈ ProjectiveLine.chartY R ⊔ ProjectiveLine.chartX R
      rw [hcover]
      trivial
    have hpX : p ∈ ProjectiveLine.chartX R := by
      rcases hpcover with h | h
      · exact False.elim (h hp)
      · exact h
    let q : (ProjectiveLine.chartX R).toScheme := ⟨p, hpX⟩
    obtain ⟨z, hz⟩ := (mem_range_evalZero R ((zeroChartSpecIso R).hom q)).mpr
      ((zeroChartSpecIso_variable_mem R q).mpr hp)
    have hq : (ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartXIso R).inv) z = q := by
      apply (zeroChartSpecIso R).hom.homeomorph.injective
      change (((ProjectiveLine.affineLineZero R ≫ (ProjectiveLine.chartXIso R).inv) ≫
        (zeroChartSpecIso R).hom) z) = _
      rw [affineLineZero_zeroChartSpec]
      exact hz
    exact ⟨z, congrArg Subtype.val hq⟩

attribute [-instance] RingedSpace.IsClosedImmersion.toScheme in
private theorem integralZeroDivisor_eq_ker :
    Scheme.IdealSheafData.vanishingIdeal (ProjectiveLine.Relative.zeroCoordinateLocus.{u}) =
      (ProjectiveLine.zeroSection (ULift.{u} ℤ)).ker := by
  let i := ProjectiveLine.zeroSection (ULift.{u} ℤ)
  haveI : _root_.IsReduced (ULift.{u} ℤ) :=
    isReduced_of_injective ULift.ringEquiv ULift.ringEquiv.injective
  haveI : IsSeparated (ProjectiveLine.toSpec (ULift.{u} ℤ)) :=
    ProjectiveLine.toSpec_isSeparated (ULift.{u} ℤ)
  haveI : IsClosedImmersion (i ≫ ProjectiveLine.toSpec (ULift.{u} ℤ)) := by
    change IsClosedImmersion (ProjectiveLine.zeroSection (ULift.{u} ℤ) ≫ _)
    rw [ProjectiveLine.zeroSection_toSpec]
    infer_instance
  haveI : IsClosedImmersion i := IsClosedImmersion.of_comp i (ProjectiveLine.toSpec (ULift.{u} ℤ))
  have hs : i.ker.support = ProjectiveLine.Relative.zeroCoordinateLocus := by
    apply TopologicalSpace.Closeds.ext
    rw [Scheme.Hom.support_ker, range_zeroSection]
    exact (ProjectiveSpectrum.isClosed_zeroLocus _ _).closure_eq
  have hr : i.ker.radical = i.ker := by
    ext U : 2
    rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
    exact Ideal.radical_eq_iff.mpr (Ideal.isRadical_bot.comap _)
  rw [← hs, Scheme.IdealSheafData.vanishingIdeal_support, hr]

end EndpointCoordinateGeometry

attribute [-instance] RingedSpace.IsClosedImmersion.toScheme in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling an integral endpoint back to a closed family gives a closed immersion into
its first factor. The endpoint is specified by its actual section kernel. -/
private theorem endpointFiber_isClosedImmersion {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData)
    (D : (ProjectiveLine.scheme (ULift.{u} ℤ)).IdealSheafData)
    (i : Spec (CommRingCat.of (ULift.{u} ℤ)) ⟶ ProjectiveLine.scheme (ULift.{u} ℤ))
    (hi : i ≫ ProjectiveLine.toSpec (ULift.{u} ℤ) = 𝟙 _)
    (hD : D = i.ker) :
    IsClosedImmersion ((D.comap ((W.subschemeι ≫
      pullback.snd X.hom (ProjectiveSpace.toBase 1 S)) ≫
        ProjectiveLine.Relative.toIntegerModel S)).subschemeι ≫ W.subschemeι ≫
          pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) := by
  let E := D.comap ((W.subschemeι ≫
    pullback.snd X.hom (ProjectiveSpace.toBase 1 S)) ≫
      ProjectiveLine.Relative.toIntegerModel S)
  change IsClosedImmersion (E.subschemeι ≫ W.subschemeι ≫
    pullback.fst X.hom (ProjectiveSpace.toBase 1 S))
  let p : space X ⟶ ProjectiveLine.scheme (ULift.{u} ℤ) :=
    pullback.snd X.hom (ProjectiveSpace.toBase 1 S) ≫
      ProjectiveLine.Relative.toIntegerModel S
  let s : X.left ⟶ space X :=
    pullback.lift (𝟙 X.left)
      (pullback.lift X.hom (specULiftZIsTerminal.from X.left ≫ i)
        (terminalIsTerminal.hom_ext _ _)) (by
          simp only [Category.id_comp]
          exact (pullback.lift_fst _ _ _).symm)
  have hs : s ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S) = 𝟙 X.left :=
    pullback.lift_fst _ _ _
  have hsp : s ≫ p = specULiftZIsTerminal.from X.left ≫ i := by
    simp only [s, p, ProjectiveLine.Relative.toIntegerModel,
      pullback.lift_snd_assoc, pullback.lift_snd]
  have hpb : IsPullback s (specULiftZIsTerminal.from X.left) p i := by
    apply IsPullback.of_isLimit' ⟨hsp⟩
    refine PullbackCone.IsLimit.mk hsp
      (fun c => c.fst ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) ?_ ?_ ?_
    · intro c
      apply pullback.hom_ext
      · simp only [Category.assoc, hs, Category.comp_id]
      · apply pullback.hom_ext
        · simp only [s, Category.assoc, pullback.lift_snd_assoc,
            pullback.lift_fst]
          exact congrArg (fun f => c.fst ≫ f) (pullback.condition (f := X.hom)
            (g := ProjectiveSpace.toBase 1 S))
        · change ((c.fst ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) ≫ s) ≫ p =
            c.fst ≫ p
          rw [Category.assoc, hsp, ← Category.assoc,
            show (c.fst ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) ≫
              specULiftZIsTerminal.from X.left = c.snd from
                specULiftZIsTerminal.hom_ext _ _]
          exact c.condition.symm
    · intro c
      exact specULiftZIsTerminal.hom_ext _ _
    · intro c m hm hn
      have he := congrArg (fun f =>
        f ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) hm
      simpa only [Category.assoc, hs, Category.comp_id] using he
  haveI : IsSeparated (ProjectiveLine.toSpec (ULift.{u} ℤ)) :=
    ProjectiveLine.toSpec_isSeparated (ULift.{u} ℤ)
  haveI : IsClosedImmersion (i ≫ ProjectiveLine.toSpec (ULift.{u} ℤ)) := by
    rw [hi]
    infer_instance
  haveI : IsClosedImmersion i :=
    IsClosedImmersion.of_comp i (ProjectiveLine.toSpec (ULift.{u} ℤ))
  haveI : IsClosedImmersion s :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb.flip inferInstance
  have hambient : D.comap p = s.ker := by
    calc
      _ = i.ker.comap p := by rw [hD]
      _ = (pullback.fst p i).ker :=
        (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i p).symm
      _ = (hpb.isoPullback.hom ≫ pullback.fst p i).ker :=
        (Scheme.Hom.ker_comp_of_isIso _ _).symm
      _ = s.ker := by rw [hpb.isoPullback_hom_fst]
  have hdiv : E = s.ker.comap W.subschemeι := by
    dsimp only [E]
    rw [Category.assoc]
    change D.comap (W.subschemeι ≫ p) = _
    rw [Scheme.IdealSheafData.comap_comp, hambient]
  have hker : s.ker ≤ (E.subschemeι ≫ W.subschemeι).ker := by
    change s.ker ≤ E.map W.subschemeι
    rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← hdiv]
  let l := IsClosedImmersion.lift s
    (E.subschemeι ≫ W.subschemeι) hker
  have hl : l ≫ s = E.subschemeι ≫ W.subschemeι :=
    IsClosedImmersion.lift_fac _ _ _
  have he : l = E.subschemeι ≫ W.subschemeι ≫
      pullback.fst X.hom (ProjectiveSpace.toBase 1 S) := by
    rw [← Category.comp_id l, ← hs, ← Category.assoc, hl]
    rfl
  haveI : IsClosedImmersion (l ≫ s) := by
    rw [hl]
    infer_instance
  rw [← he]
  exact IsClosedImmersion.of_comp_isClosedImmersion l s

/-- The zero fiber maps to `X` as a closed immersion. -/
instance instIsClosedImmersionZeroToX {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : IsClosedImmersion (zeroToX X W) := by
  unfold zeroToX zeroDivisor ProjectiveLine.Relative.zeroDivisor
  rw [← Scheme.IdealSheafData.comap_comp]
  exact endpointFiber_isClosedImmersion X W _ _
    (ProjectiveLine.zeroSection_toSpec _) integralZeroDivisor_eq_ker

/-- The infinity fiber maps to `X` as a closed immersion. -/
instance instIsClosedImmersionInfinityToX {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : IsClosedImmersion (infinityToX X W) := by
  unfold infinityToX infinityDivisor ProjectiveLine.Relative.infinityDivisor
  rw [← Scheme.IdealSheafData.comap_comp]
  exact endpointFiber_isClosedImmersion X W _ _
    (ProjectiveLine.infinitySection_toSpec _) integralInfinityDivisor_eq_ker

/-- The zero fiber viewed by its scheme-theoretic image as a closed subscheme of `X`. -/
noncomputable def zeroImage {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : X.left.IdealSheafData :=
  (zeroToX X W).ker

/-- The zero image is defined by the kernel of its composite closed immersion into `X`. -/
theorem zeroImage_def {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) :
    zeroImage X W = (zeroToX X W).ker := rfl

/-- The infinity fiber viewed by its scheme-theoretic image as a closed subscheme of `X`. -/
noncomputable def infinityImage {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : X.left.IdealSheafData :=
  (infinityToX X W).ker

/-- The infinity image is defined by the kernel of its composite closed immersion into `X`. -/
theorem infinityImage_def {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) :
    infinityImage X W = (infinityToX X W).ker := rfl

/-- The canonical map from the zero fiber to its scheme-theoretic image is an isomorphism. -/
instance instIsIsoZeroToImage {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : IsIso (zeroToX X W).toImage := by
  infer_instance

/-- The zero-fiber map factors through the closed subscheme `zeroImage X W`. -/
theorem zeroToImage_imageι {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) :
    (zeroToX X W).toImage ≫ (zeroImage X W).subschemeι = zeroToX X W :=
  (zeroToX X W).toImage_imageι

/-- The canonical map from the infinity fiber to its scheme-theoretic image is an isomorphism. -/
instance instIsIsoInfinityToImage {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) : IsIso (infinityToX X W).toImage := by
  infer_instance

/-- The infinity-fiber map factors through the closed subscheme `infinityImage X W`. -/
theorem infinityToImage_imageι {S : Scheme.{u}} (X : Over S)
    (W : (space X).IdealSheafData) :
    (infinityToX X W).toImage ≫ (infinityImage X W).subschemeι = infinityToX X W :=
  (infinityToX X W).toImage_imageι

/-- The zero endpoint divisor pulls back to an effective Cartier divisor on an integral
projective-line family of the prescribed relative dimension that meets neither endpoint. -/
theorem zeroPullbackDefined
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ)
    [IsDimensionFunction delta] (X : Over S) [LocallyOfFiniteType X.hom] (k : ℤ)
    (W : (space X).IdealSheafData) [IsIntegral W.subscheme]
    (h_dimension :
      (pullback.fst X.hom (ProjectiveSpace.toBase 1 S) ≫ X.hom).closedSubschemeDeltaDimension
        delta W = ((k + 1 : ℤ) : EInt))
    (h_zero : ¬ (W.support : Set (space X)) ⊆
      (pullback.snd X.hom (ProjectiveSpace.toBase 1 S)).base ⁻¹'
        (ProjectiveLine.Relative.zeroDivisor S).support)
    (h_infinity : ¬ (W.support : Set (space X)) ⊆
      (pullback.snd X.hom (ProjectiveSpace.toBase 1 S)).base ⁻¹'
        (ProjectiveLine.Relative.infinityDivisor S).support) :
    Scheme.IdealSheafData.pullbackDefined (ProjectiveLine.Relative.zeroDivisor S)
      (W.subschemeι ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S)) := sorry

/-- The infinity endpoint divisor pulls back to an effective Cartier divisor on an integral
projective-line family of the prescribed relative dimension that meets neither endpoint. -/
theorem infinityPullbackDefined
    {S : Scheme.{u}} [UniversallyCatenary S] (delta : S → ℤ)
    [IsDimensionFunction delta] (X : Over S) [LocallyOfFiniteType X.hom] (k : ℤ)
    (W : (space X).IdealSheafData) [IsIntegral W.subscheme]
    (h_dimension :
      (pullback.fst X.hom (ProjectiveSpace.toBase 1 S) ≫ X.hom).closedSubschemeDeltaDimension
        delta W = ((k + 1 : ℤ) : EInt))
    (h_zero : ¬ (W.support : Set (space X)) ⊆
      (pullback.snd X.hom (ProjectiveSpace.toBase 1 S)).base ⁻¹'
        (ProjectiveLine.Relative.zeroDivisor S).support)
    (h_infinity : ¬ (W.support : Set (space X)) ⊆
      (pullback.snd X.hom (ProjectiveSpace.toBase 1 S)).base ⁻¹'
        (ProjectiveLine.Relative.infinityDivisor S).support) :
    Scheme.IdealSheafData.pullbackDefined (ProjectiveLine.Relative.infinityDivisor S)
      (W.subschemeι ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S)) := sorry

end AlgebraicGeometry.ProjectiveLineFamily
