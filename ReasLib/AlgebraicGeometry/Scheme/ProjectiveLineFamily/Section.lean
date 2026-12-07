module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.RelativeSection
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily

/-!
# Sections of projective-line families

This file defines the structure morphism and the canonical zero and infinity sections of
`X ×ₛ ℙ¹ₛ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLineFamily

/-- The structure morphism from `X ×ₛ ℙ¹ₛ` to `S`. -/
abbrev toBase {S : Scheme.{u}} (X : Over S) : space X ⟶ S :=
  pullback.fst X.hom (ProjectiveSpace.toBase 1 S) ≫ X.hom

/-- The family structure morphism is the first projection followed by `X ⟶ S`. -/
theorem toBase_def {S : Scheme.{u}} (X : Over S) :
    toBase X = pullback.fst X.hom (ProjectiveSpace.toBase 1 S) ≫ X.hom := rfl

/-- The identity of `X` and the relative zero section have compatible maps to `S`. -/
theorem zeroSection_fac {S : Scheme.{u}} (X : Over S) :
    𝟙 X.left ≫ X.hom =
      (X.hom ≫ ProjectiveLine.Relative.zeroSection S) ≫
        ProjectiveSpace.toBase 1 S := by
  have h : ProjectiveLine.Relative.zeroSection S ≫ ProjectiveSpace.toBase 1 S = 𝟙 S :=
    pullback.lift_fst _ _ _
  simp only [Category.id_comp, Category.assoc, h, Category.comp_id]

/-- The canonical zero-section morphism `i₀ : X ⟶ X ×ₛ ℙ¹ₛ`. -/
noncomputable def zeroSection {S : Scheme.{u}} (X : Over S) : X.left ⟶ space X :=
  pullback.lift (𝟙 X.left) (X.hom ≫ ProjectiveLine.Relative.zeroSection S)
    (zeroSection_fac X)

/-- The zero section projects to the identity on `X`. -/
theorem zeroSection_fst {S : Scheme.{u}} (X : Over S) :
    zeroSection X ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S) = 𝟙 X.left :=
  pullback.lift_fst _ _ _

/-- The second projection of the zero section is the relative zero section. -/
theorem zeroSection_snd {S : Scheme.{u}} (X : Over S) :
    zeroSection X ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S) =
      X.hom ≫ ProjectiveLine.Relative.zeroSection S :=
  pullback.lift_snd _ _ _

/-- The canonical zero section of a projective-line family is a closed immersion. -/
instance instIsClosedImmersionZeroSection {S : Scheme.{u}} (X : Over S) :
    IsClosedImmersion (zeroSection X) := by
  haveI : IsSeparated (pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) := by
    exact MorphismProperty.pullback_fst _ _
      (MorphismProperty.pullback_fst (terminal.from S) _
        (inferInstanceAs (IsSeparated
          (terminal.from (ProjectiveSpace.scheme (ULift.{u} ℤ) 1)))))
  haveI : IsClosedImmersion
      (zeroSection X ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) := by
    rw [zeroSection_fst]
    exact MorphismProperty.id_mem @IsClosedImmersion X.left
  exact IsClosedImmersion.of_comp (zeroSection X)
    (pullback.fst X.hom (ProjectiveSpace.toBase 1 S))

/-- The identity of `X` and the relative infinity section have compatible maps to `S`. -/
theorem infinitySection_fac {S : Scheme.{u}} (X : Over S) :
    𝟙 X.left ≫ X.hom =
      (X.hom ≫ ProjectiveLine.Relative.infinitySection S) ≫
        ProjectiveSpace.toBase 1 S := by
  have h : ProjectiveLine.Relative.infinitySection S ≫ ProjectiveSpace.toBase 1 S = 𝟙 S :=
    pullback.lift_fst _ _ _
  simp only [Category.id_comp, Category.assoc, h, Category.comp_id]

/-- The canonical infinity-section morphism `i∞ : X ⟶ X ×ₛ ℙ¹ₛ`. -/
noncomputable def infinitySection {S : Scheme.{u}} (X : Over S) : X.left ⟶ space X :=
  pullback.lift (𝟙 X.left) (X.hom ≫ ProjectiveLine.Relative.infinitySection S)
    (infinitySection_fac X)

/-- The infinity section projects to the identity on `X`. -/
theorem infinitySection_fst {S : Scheme.{u}} (X : Over S) :
    infinitySection X ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S) = 𝟙 X.left :=
  pullback.lift_fst _ _ _

/-- The second projection of the infinity section is the relative infinity section. -/
theorem infinitySection_snd {S : Scheme.{u}} (X : Over S) :
    infinitySection X ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S) =
      X.hom ≫ ProjectiveLine.Relative.infinitySection S :=
  pullback.lift_snd _ _ _

/-- The canonical infinity section of a projective-line family is a closed immersion. -/
instance instIsClosedImmersionInfinitySection {S : Scheme.{u}} (X : Over S) :
    IsClosedImmersion (infinitySection X) := by
  haveI : IsSeparated (pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) := by
    exact MorphismProperty.pullback_fst _ _
      (MorphismProperty.pullback_fst (terminal.from S) _
        (inferInstanceAs (IsSeparated
          (terminal.from (ProjectiveSpace.scheme (ULift.{u} ℤ) 1)))))
  haveI : IsClosedImmersion
      (infinitySection X ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) := by
    rw [infinitySection_fst]
    exact MorphismProperty.id_mem @IsClosedImmersion X.left
  exact IsClosedImmersion.of_comp (infinitySection X)
    (pullback.fst X.hom (ProjectiveSpace.toBase 1 S))

/-! ## The explicit affine parameter chart at infinity -/

/-- The polynomial parameter line over an affine open of `X`. -/
abbrev infinityAffineParameter {S : Scheme.{u}} (X : Over S) (U : X.left.affineOpens) :
    Scheme.{u} := Spec (.of (Polynomial (Γ(X.left, (U : X.left.Opens)))))

/-- The parameter line projects to `X` through the specified affine open. -/
def infinityAffineToX {S : Scheme.{u}} (X : Over S) (U : X.left.affineOpens) :
    infinityAffineParameter X U ⟶ X.left :=
  Spec.map (CommRingCat.ofHom Polynomial.C) ≫ U.2.isoSpec.inv ≫ (U : X.left.Opens).ι

/-- The integral projective-line coordinate is the actual polynomial parameter `s`. -/
def infinityAffineIntegralMap {S : Scheme.{u}} (X : Over S) (U : X.left.affineOpens) :
    infinityAffineParameter X U ⟶ ProjectiveLine.scheme (ULift.{u} ℤ) :=
  AffineSpace.homOfVector (specULiftZIsTerminal.from (infinityAffineParameter X U))
      (fun _ : ULift.{u} (Fin 1) =>
        (Scheme.ΓSpecIso (.of (Polynomial (Γ(X.left, (U : X.left.Opens)))))).inv
          Polynomial.X) ≫
    (ProjectiveLine.chartYIso (ULift.{u} ℤ)).inv ≫
      (ProjectiveLine.chartY (ULift.{u} ℤ)).ι

/-- The parameter chart in the relative projective line over `S`. -/
def infinityAffineRelativeMap {S : Scheme.{u}} (X : Over S) (U : X.left.affineOpens) :
    infinityAffineParameter X U ⟶ ProjectiveSpace 1 S :=
  pullback.lift (infinityAffineToX X U ≫ X.hom) (infinityAffineIntegralMap X U)
    (terminalIsTerminal.hom_ext _ _)

/-- The actual infinity chart `Spec Γ(U)[s] → X ×ₛ ℙ¹ₛ`, constructed by coordinate maps
and the two pullback universal properties. -/
def infinityAffineChart {S : Scheme.{u}} (X : Over S) (U : X.left.affineOpens) :
    infinityAffineParameter X U ⟶ space X :=
  pullback.lift (infinityAffineToX X U) (infinityAffineRelativeMap X U)
    (by exact (pullback.lift_fst _ _ _).symm)

@[reassoc] theorem infinityAffineChart_fst {S : Scheme.{u}} (X : Over S)
    (U : X.left.affineOpens) :
    infinityAffineChart X U ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S) =
      infinityAffineToX X U := pullback.lift_fst _ _ _

/-- The affine open defined by `x ∈ U` and `T₁ ≠ 0` in the projective-line family. -/
def infinityAffineOpen {S : Scheme.{u}} (X : Over S) (U : X.left.affineOpens) :
    (space X).Opens :=
  (pullback.fst X.hom (ProjectiveSpace.toBase 1 S) ⁻¹ᵁ (U : X.left.Opens)) ⊓
    ((pullback.snd X.hom (ProjectiveSpace.toBase 1 S) ≫
      pullback.snd (terminal.from S)
        (terminal.from (ProjectiveLine.scheme (ULift.{u} ℤ)))) ⁻¹ᵁ
      ProjectiveLine.chartY (ULift.{u} ℤ))

set_option backward.isDefEq.respectTransparency false in
/-- The explicit parameter chart lands in the specified coordinate open. -/
theorem infinityAffineChart_preimage {S : Scheme.{u}} (X : Over S)
    (U : X.left.affineOpens) :
    ⊤ ≤ infinityAffineChart X U ⁻¹ᵁ infinityAffineOpen X U := by
  intro x _
  constructor
  · change (infinityAffineChart X U ≫
      pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) x ∈ (U : X.left.Opens)
    rw [infinityAffineChart_fst]
    exact (U.2.isoSpec.inv (Spec.map (CommRingCat.ofHom Polynomial.C) x)).property
  · change (infinityAffineChart X U ≫
      pullback.snd X.hom (ProjectiveSpace.toBase 1 S) ≫
        pullback.snd (terminal.from S)
          (terminal.from (ProjectiveLine.scheme (ULift.{u} ℤ)))) x ∈
      ProjectiveLine.chartY (ULift.{u} ℤ)
    simpa [infinityAffineChart, infinityAffineRelativeMap, infinityAffineIntegralMap] using
      ((ProjectiveLine.chartYIso (ULift.{u} ℤ)).inv
        ((AffineSpace.homOfVector
          (specULiftZIsTerminal.from (infinityAffineParameter X U))
          (fun _ : ULift.{u} (Fin 1) =>
            (Scheme.ΓSpecIso (.of (Polynomial (Γ(X.left, (U : X.left.Opens)))))).inv
              Polynomial.X)) x)).property

/-- The specified coordinate chart, factored through its coordinate open. -/
def infinityAffineChartToOpen {S : Scheme.{u}} (X : Over S)
    (U : X.left.affineOpens) :
    infinityAffineParameter X U ⟶ (infinityAffineOpen X U).toScheme :=
  (infinityAffineParameter X U).topIso.inv ≫
    (infinityAffineChart X U).resLE _ ⊤ (infinityAffineChart_preimage X U)

@[reassoc (attr := simp)]
theorem infinityAffineChartToOpen_ι {S : Scheme.{u}} (X : Over S)
    (U : X.left.affineOpens) :
    infinityAffineChartToOpen X U ≫ (infinityAffineOpen X U).ι =
      infinityAffineChart X U := by
  simp [infinityAffineChartToOpen]

/-- The explicit parameter chart is the standard coordinate isomorphism onto `T₁ ≠ 0`
over `U`. This proposition concerns the specified morphism, not an unspecified model. -/
theorem infinityAffineChartToOpen_isIso {S : Scheme.{u}} (X : Over S)
    (U : X.left.affineOpens) : IsIso (infinityAffineChartToOpen X U) := sorry

/-- The coordinate open above an affine `U` is affine. -/
theorem infinityAffineOpen_isAffine {S : Scheme.{u}} (X : Over S)
    (U : X.left.affineOpens) : IsAffineOpen (infinityAffineOpen X U) := by
  letI := infinityAffineChartToOpen_isIso X U
  exact IsAffine.of_isIso (inv (infinityAffineChartToOpen X U))

/-- The section-ring comparison is pullback along the explicit parameter chart followed by
Γ(Spec A[s]) = A[s]. No inverse of an affineness certificate is selected. -/
def infinityAffineRingMap {S : Scheme.{u}} (X : Over S) (U : X.left.affineOpens) :
    Γ(space X, infinityAffineOpen X U) →+*
      Polynomial (Γ(X.left, (U : X.left.Opens))) :=
  ((infinityAffineChart X U).appLE (infinityAffineOpen X U) ⊤
      (infinityAffineChart_preimage X U) ≫
    (Scheme.ΓSpecIso (.of (Polynomial (Γ(X.left, (U : X.left.Opens)))))).hom).hom

set_option backward.isDefEq.respectTransparency false in
/-- On sections, the specified coordinate factor gives exactly the existing ring map. -/
theorem infinityAffineChartToOpen_appTop {S : Scheme.{u}} (X : Over S)
    (U : X.left.affineOpens) :
    (infinityAffineOpen X U).topIso.inv ≫ (infinityAffineChartToOpen X U).appTop =
      (infinityAffineChart X U).appLE _ ⊤ (infinityAffineChart_preimage X U) := by
  have hι : (infinityAffineOpen X U).ι.appLE (infinityAffineOpen X U) ⊤
      (by simp) = (infinityAffineOpen X U).topIso.inv := by
    rw [Scheme.Opens.ι_appLE]
    rfl
  have htop : (infinityAffineChartToOpen X U).appLE ⊤ ⊤ (by simp) =
      (infinityAffineChartToOpen X U).appTop := by
    simp [Scheme.Hom.appLE]
  rw [← hι, ← htop, Scheme.Hom.appLE_comp_appLE]
  simp only [infinityAffineChartToOpen_ι]

/-- The ring isomorphism induced by the specified infinity chart. Its only inverse is the
inverse of that specified chart; no affine model or comparison is chosen. -/
def infinityAffineRingIso {S : Scheme.{u}} (X : Over S) (U : X.left.affineOpens) :
    Γ(space X, infinityAffineOpen X U) ≅
      CommRingCat.of (Polynomial (Γ(X.left, (U : X.left.Opens)))) := by
  letI := infinityAffineChartToOpen_isIso X U
  exact (infinityAffineOpen X U).topIso.symm ≪≫
    Scheme.Γ.mapIso (asIso (infinityAffineChartToOpen X U)).op ≪≫ Scheme.ΓSpecIso _

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem infinityAffineRingIso_hom {S : Scheme.{u}} (X : Over S)
    (U : X.left.affineOpens) :
    (infinityAffineRingIso X U).hom.hom = infinityAffineRingMap X U := by
  change ((infinityAffineOpen X U).topIso.inv ≫
    ((infinityAffineChartToOpen X U).appTop ≫ (Scheme.ΓSpecIso _).hom)).hom = _
  rw [← Category.assoc, infinityAffineChartToOpen_appTop]
  rfl

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Spec map of the actual coordinate-ring homomorphism recovers the specified infinity chart. -/
theorem infinityAffineRingMap_spec {S : Scheme.{u}} (X : Over S) (U : X.left.affineOpens) :
    Spec.map (CommRingCat.ofHom (infinityAffineRingMap X U)) ≫
      (infinityAffineOpen_isAffine X U).isoSpec.inv ≫ (infinityAffineOpen X U).ι =
        infinityAffineChart X U := by
  apply (cancel_epi (infinityAffineParameter X U).topIso.hom).mp
  change (⊤ : (infinityAffineParameter X U).Opens).ι ≫
    Spec.map ((infinityAffineChart X U).appLE _ ⊤ _ ≫ (Scheme.ΓSpecIso _).hom) ≫
      _ ≫ _ = _
  rw [Spec.map_comp, SpecMap_ΓSpecIso_hom]
  simp only [← Category.assoc, ← Scheme.Opens.toSpecΓ_top]
  rw [Scheme.Opens.toSpecΓ_SpecMap_appLE]
  simp only [Category.assoc, IsAffineOpen.toSpecΓ_isoSpec_inv_assoc,
    Scheme.Hom.resLE_comp_ι, Scheme.topIso_hom]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of the infinity coordinate open under the infinity section is `U`. -/
theorem infinitySection_preimage_infinityAffineOpen {S : Scheme.{u}} (X : Over S)
    (U : X.left.affineOpens) :
    infinitySection X ⁻¹ᵁ infinityAffineOpen X U = (U : X.left.Opens) := by
  ext x
  constructor
  · intro hx
    have h := hx.1
    change (infinitySection X ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) x ∈ (U : X.left.Opens) at h
    rw [infinitySection_fst] at h
    exact h
  · intro hx
    constructor
    · change (infinitySection X ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) x ∈ (U : X.left.Opens)
      rw [infinitySection_fst]
      exact hx
    · change ((infinitySection X ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S)) ≫
        pullback.snd (terminal.from S)
          (terminal.from (ProjectiveLine.scheme (ULift.{u} ℤ)))) x ∈
          ProjectiveLine.chartY (ULift.{u} ℤ)
      rw [infinitySection_snd]
      simp only [Category.assoc, ProjectiveLine.Relative.infinitySection,
        pullback.lift_snd, ProjectiveLine.infinitySection]
      exact ((ProjectiveLine.chartYIso (ULift.{u} ℤ)).inv
        ((ProjectiveLine.affineLineZero (ULift.{u} ℤ))
          ((X.hom ≫ specULiftZIsTerminal.from S) x))).property

set_option backward.isDefEq.respectTransparency false in
/-- The zero of the parameter chart is the given infinity section on `U`. -/
theorem infinityAffineChart_zero {S : Scheme.{u}} (X : Over S)
    (U : X.left.affineOpens) :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫ infinityAffineChart X U =
      U.2.isoSpec.inv ≫ (U : X.left.Opens).ι ≫ infinitySection X := by
  have hevalC : CommRingCat.ofHom (Polynomial.C (R := Γ(X.left, (U : X.left.Opens)))) ≫
      CommRingCat.ofHom (Polynomial.evalRingHom 0) = 𝟙 _ := by
    ext a
    simp
  have htoX : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫
      infinityAffineToX X U = U.2.fromSpec := by
    change Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫
      Spec.map (CommRingCat.ofHom Polynomial.C) ≫ U.2.fromSpec = U.2.fromSpec
    rw [← Spec.map_comp_assoc, hevalC, Spec.map_id, Category.id_comp]
  apply pullback.hom_ext
  · simpa only [Category.assoc, infinityAffineChart_fst, infinitySection_fst,
      Category.comp_id, IsAffineOpen.fromSpec] using htoX
  · simp only [Category.assoc, infinityAffineChart, pullback.lift_snd,
      infinitySection_snd]
    apply pullback.hom_ext
    · simp only [Category.assoc, infinityAffineRelativeMap,
        ProjectiveLine.Relative.infinitySection, pullback.lift_fst]
      simpa only [Category.assoc, Category.comp_id, IsAffineOpen.fromSpec] using
        congrArg (fun f => f ≫ X.hom) htoX
    · simp only [Category.assoc, infinityAffineRelativeMap,
        ProjectiveLine.Relative.infinitySection, pullback.lift_snd,
        infinityAffineIntegralMap, ProjectiveLine.infinitySection,
        ProjectiveLine.affineLineZero]
      simp only [← Category.assoc]
      apply (cancel_mono (ProjectiveLine.chartY (ULift.{u} ℤ)).ι).mpr
      apply (cancel_mono (ProjectiveLine.chartYIso (ULift.{u} ℤ)).inv).mpr
      apply AffineSpace.hom_ext
      · exact specULiftZIsTerminal.hom_ext _ _
      · intro j
        simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          AffineSpace.homOfVector_appTop_coord]
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
          CommRingCat.comp_apply]
        simp

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the explicit parameter chart is coefficientwise polynomial restriction. -/
theorem infinityAffineChart_restriction {S : Scheme.{u}} (X : Over S)
    {U V : X.left.affineOpens} (h : U ≤ V) :
    Spec.map (CommRingCat.ofHom
        (Polynomial.mapRingHom (X.left.presheaf.map
          (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from h)).op).hom)) ≫
      infinityAffineChart X V = infinityAffineChart X U := by
  have htoX : Spec.map (CommRingCat.ofHom
      (Polynomial.mapRingHom (X.left.presheaf.map
          (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from h)).op).hom)) ≫
      infinityAffineToX X V = infinityAffineToX X U := by
    unfold infinityAffineToX
    rw [← Spec.map_comp_assoc]
    have hc : CommRingCat.ofHom Polynomial.C ≫ CommRingCat.ofHom
        (Polynomial.mapRingHom (X.left.presheaf.map
          (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from h)).op).hom) =
        X.left.presheaf.map
          (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from h)).op ≫ CommRingCat.ofHom Polynomial.C := by
      ext r
      simp
    rw [hc, Spec.map_comp]
    simp only [Category.assoc]
    change Spec.map (CommRingCat.ofHom Polynomial.C) ≫
      (Spec.map (X.left.presheaf.map
          (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from h)).op) ≫ V.2.fromSpec) =
      Spec.map (CommRingCat.ofHom Polynomial.C) ≫ U.2.fromSpec
    rw [IsAffineOpen.map_fromSpec]
  apply pullback.hom_ext
  · simpa only [Category.assoc, infinityAffineChart_fst] using htoX
  · simp only [Category.assoc, infinityAffineChart, pullback.lift_snd]
    apply pullback.hom_ext
    · simpa only [Category.assoc, infinityAffineRelativeMap, pullback.lift_fst] using
        congrArg (fun f => f ≫ X.hom) htoX
    · simp only [Category.assoc, infinityAffineRelativeMap,
        pullback.lift_snd, infinityAffineIntegralMap]
      simp only [← Category.assoc]
      apply (cancel_mono (ProjectiveLine.chartY (ULift.{u} ℤ)).ι).mpr
      apply (cancel_mono (ProjectiveLine.chartYIso (ULift.{u} ℤ)).inv).mpr
      apply AffineSpace.hom_ext
      · exact specULiftZIsTerminal.hom_ext _ _
      · intro j
        simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          AffineSpace.homOfVector_appTop_coord]
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
          CommRingCat.comp_apply]
        simp

/-- The infinity coordinate opens respect inclusion of the base opens. -/
theorem infinityAffineOpen_mono {S : Scheme.{u}} (X : Over S)
    {U V : X.left.affineOpens} (h : U ≤ V) :
    infinityAffineOpen X U ≤ infinityAffineOpen X V := by
  intro x hx
  exact ⟨h hx.1, hx.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual section-ring comparison commutes with coefficient restriction. -/
theorem infinityAffineRingMap_restriction {S : Scheme.{u}} (X : Over S)
    {U V : X.left.affineOpens} (h : U ≤ V) :
    CommRingCat.ofHom (infinityAffineRingMap X V) ≫
      CommRingCat.ofHom (Polynomial.mapRingHom
        (X.left.presheaf.map
          (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from h)).op).hom) =
    (space X).presheaf.map (homOfLE (infinityAffineOpen_mono X h)).op ≫
      CommRingCat.ofHom (infinityAffineRingMap X U) := by
  change ((infinityAffineChart X V).appLE _ ⊤ _ ≫ (Scheme.ΓSpecIso _).hom) ≫ _ =
    _ ≫ (infinityAffineChart X U).appLE _ ⊤ _ ≫ (Scheme.ΓSpecIso _).hom
  rw [Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc,
    Scheme.Hom.map_appLE_assoc]
  congr 1
  rw [show (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom
      (X.left.presheaf.map
          (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from h)).op).hom))).appTop =
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom
        (X.left.presheaf.map
          (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from h)).op).hom))).appLE ⊤ ⊤ (by simp) by
          simp [Scheme.Hom.appLE]]
  rw [Scheme.Hom.appLE_comp_appLE]
  have hcongr (f g : infinityAffineParameter X U ⟶ space X) (hfg : f = g)
      (hf : ⊤ ≤ f ⁻¹ᵁ infinityAffineOpen X V)
      (hg : ⊤ ≤ g ⁻¹ᵁ infinityAffineOpen X V) :
      f.appLE (infinityAffineOpen X V) ⊤ hf =
        g.appLE (infinityAffineOpen X V) ⊤ hg := by
    subst g
    rfl
  exact hcongr _ _ (infinityAffineChart_restriction X h) _ _

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at `s = 0` is restriction along the actual infinity section. -/
theorem infinityAffineRingMap_eval_zero {S : Scheme.{u}} (X : Over S)
    (U : X.left.affineOpens) :
    CommRingCat.ofHom (infinityAffineRingMap X U) ≫
      CommRingCat.ofHom (Polynomial.evalRingHom 0) =
    (infinitySection X).appLE (infinityAffineOpen X U) (U : X.left.Opens)
      (infinitySection_preimage_infinityAffineOpen X U).ge := by
  have hfrom : U.2.fromSpec.appLE (U : X.left.Opens) ⊤
      (by rw [IsAffineOpen.fromSpec_preimage_self]) =
      (Scheme.ΓSpecIso Γ(X.left, (U : X.left.Opens))).inv := by
    rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self]
    simp [← Functor.map_comp]
  apply (cancel_mono (Scheme.ΓSpecIso Γ(X.left, (U : X.left.Opens))).inv).mp
  change ((infinityAffineChart X U).appLE _ ⊤ _ ≫ (Scheme.ΓSpecIso _).hom) ≫
    CommRingCat.ofHom (Polynomial.evalRingHom 0) ≫ (Scheme.ΓSpecIso _).inv = _
  rw [Category.assoc, Scheme.ΓSpecIso_inv_naturality]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← hfrom]
  rw [show (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom
      (0 : Γ(X.left, (U : X.left.Opens)))))).appTop =
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))).appLE ⊤ ⊤ (by simp) by
        simp [Scheme.Hom.appLE]]
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  simp only [infinityAffineChart_zero, IsAffineOpen.fromSpec, Category.assoc]

end AlgebraicGeometry.ProjectiveLineFamily
