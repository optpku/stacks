module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Twist
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.AffineGluing

/-!
# Affine restrictions of maps between relative projective spectra

This file records the restriction of a relative projective-spectrum map over an affine open of
the base and the comparison with the corresponding map of absolute projective spectra.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite

attribute [local instance] RelativeProjMap.AffineConstruction.nonnegativeAlgebra_isCommutative

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry

namespace Scheme.Hom.AbsoluteProjModel

/-- The subtype of elements in degree `d` of an explicit graded-ring model. -/
def homogeneousPiece (D : AbsoluteProjModel) (d : ℕ) : Type u :=
  { x : D.ring //
    x ∈ @SetLike.coe D.grade D.ring D.gradeSetLike (D.grading d) }

/-- The type of graded ring homomorphisms between two explicit graded-ring models. -/
abbrev GradedHom (D E : AbsoluteProjModel) :=
  @GradedRingHom ℕ D.ring E.ring D.grade E.grade inferInstance inferInstance
    D.gradeSetLike E.gradeSetLike D.grading E.grading

/-- The type of chosen integral-twist presentations attached to an explicit graded-ring model. -/
abbrev TwistPresentation (D : AbsoluteProjModel) :=
  @ProjTwistPresentation D.ring D.grade inferInstance D.gradeSetLike
    D.gradeAddSubgroupClass D.grading D.grading_inst

namespace GradedHom

/-- The degreewise additive homomorphism underlying a graded homomorphism of explicit models. -/
abbrev gradedAddHom {D E : AbsoluteProjModel} (ψ : D.GradedHom E) (d : ℕ) :=
  @GradedRingHom.gradedAddHom ℕ D.ring E.ring D.grade E.grade inferInstance inferInstance
    D.gradeSetLike E.gradeSetLike D.grading E.grading
    D.gradeAddSubgroupClass.toAddSubmonoidClass
    E.gradeAddSubgroupClass.toAddSubmonoidClass ψ d

/-- The natural open domain of the absolute projective-spectrum map induced by a graded
homomorphism of explicit models. -/
abbrev domain {D E : AbsoluteProjModel} (ψ : D.GradedHom E) :=
  @projMapDomain D.ring E.ring D.grade E.grade
    inferInstance D.gradeSetLike D.gradeAddSubgroupClass
    inferInstance E.gradeSetLike E.gradeAddSubgroupClass
    D.grading E.grading D.grading_inst E.grading_inst ψ

/-- A twist-compatible absolute projective-spectrum map attached to a graded homomorphism of
explicit models and chosen twist presentations. -/
abbrev ProjMap {D E : AbsoluteProjModel} (ψ : D.GradedHom E)
    (PD : D.TwistPresentation) (PE : E.TwistPresentation) :=
  @AlgebraicGeometry.ProjMap D.ring E.ring D.grade E.grade
    inferInstance D.gradeSetLike D.gradeAddSubgroupClass
    inferInstance E.gradeSetLike E.gradeAddSubgroupClass
    D.grading E.grading D.grading_inst E.grading_inst PD PE ψ

namespace ProjMap

/-- The scheme morphism underlying a twist-compatible map between explicit absolute models. -/
abbrev map {D E : AbsoluteProjModel} {ψ : D.GradedHom E}
    {PD : D.TwistPresentation} {PE : E.TwistPresentation} (f : ψ.ProjMap PD PE) :=
  @AlgebraicGeometry.ProjMap.map D.ring E.ring D.grade E.grade
    inferInstance D.gradeSetLike D.gradeAddSubgroupClass
    inferInstance E.gradeSetLike E.gradeAddSubgroupClass
    D.grading E.grading D.grading_inst E.grading_inst PD PE ψ f

/-- The degreewise twist comparison underlying a twist-compatible map between explicit absolute
models. -/
abbrev theta {D E : AbsoluteProjModel} {ψ : D.GradedHom E}
    {PD : D.TwistPresentation} {PE : E.TwistPresentation} (f : ψ.ProjMap PD PE) (n : ℤ) :=
  @AlgebraicGeometry.ProjMap.theta D.ring E.ring D.grade E.grade
    inferInstance D.gradeSetLike D.gradeAddSubgroupClass
    inferInstance E.gradeSetLike E.gradeAddSubgroupClass
    D.grading E.grading D.grading_inst E.grading_inst PD PE ψ f n

end ProjMap

end GradedHom

namespace TwistPresentation

/-- The degreewise actual twist carried by a presentation for an explicit absolute model. -/
abbrev actualTwist {D : AbsoluteProjModel} (P : D.TwistPresentation) (n : ℤ) :=
  @ProjTwistPresentation.actualTwist D.ring D.grade inferInstance D.gradeSetLike
    D.gradeAddSubgroupClass D.grading D.grading_inst P n

end TwistPresentation

end Scheme.Hom.AbsoluteProjModel

section

variable {S X Y : Scheme.{u}}
variable {pX : X ⟶ S} {pY : Y ⟶ S}
variable (P𝒜 : Scheme.Hom.RelativeProjPresentation pX)
variable (Pℬ : Scheme.Hom.RelativeProjPresentation pY)
variable (φ : P𝒜.algebra ⟶ Pℬ.algebra)

namespace RelativeProjMap

/-- The inverse image in the domain of a relative projective-spectrum map of the restriction of
its target over an affine open of the base. -/
abbrev affineRestrictionPreimage
    (rφ : RelativeProjMap P𝒜 Pℬ φ)
    (W : S.affineOpens) : rφ.domain.toScheme.Opens :=
  rφ.map ⁻¹ᵁ (pX ⁻¹ᵁ (W : S.Opens))

/-- The open of the source scheme obtained by restricting the domain of a relative
projective-spectrum map over an affine open of the base. -/
abbrev affineRestrictionDomain
    (rφ : RelativeProjMap P𝒜 Pℬ φ)
    (W : S.affineOpens) : Y.Opens :=
  rφ.domain.ι ''ᵁ (affineRestrictionPreimage P𝒜 Pℬ φ rφ W)

/-- The restriction of a relative projective-spectrum map over an affine open of the base. -/
abbrev affineRestrictionMap
    (rφ : RelativeProjMap P𝒜 Pℬ φ)
    (W : S.affineOpens) :
    (affineRestrictionDomain P𝒜 Pℬ φ rφ W).toScheme ⟶
      (pX ⁻¹ᵁ (W : S.Opens)).toScheme :=
  ((rφ.domain.ι).isoImage (affineRestrictionPreimage P𝒜 Pℬ φ rφ W)).inv ≫
    Scheme.Hom.resLE rφ.map (pX ⁻¹ᵁ (W : S.Opens))
      (affineRestrictionPreimage P𝒜 Pℬ φ rφ W) le_rfl

/-- The source module of the degreewise comparison map restricted over an affine open of the
base. -/
abbrev affineRestrictionThetaSource
    (rφ : RelativeProjMap P𝒜 Pℬ φ)
    (W : S.affineOpens) (n : ℤ) :
    (affineRestrictionDomain P𝒜 Pℬ φ rφ W).toScheme.Modules :=
  let V := affineRestrictionPreimage P𝒜 Pℬ φ rφ W
  let i : (affineRestrictionDomain P𝒜 Pℬ φ rφ W).toScheme ⟶ V.toScheme :=
    ((rφ.domain.ι).isoImage V).inv
  (Scheme.Modules.pullback i).obj
    ((Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pullback rφ.map).obj (P𝒜.twist n)))

/-- The target module of the degreewise comparison map restricted over an affine open of the
base. -/
abbrev affineRestrictionThetaTarget
    (rφ : RelativeProjMap P𝒜 Pℬ φ)
    (W : S.affineOpens) (n : ℤ) :
    (affineRestrictionDomain P𝒜 Pℬ φ rφ W).toScheme.Modules :=
  let V := affineRestrictionPreimage P𝒜 Pℬ φ rφ W
  let i : (affineRestrictionDomain P𝒜 Pℬ φ rφ W).toScheme ⟶ V.toScheme :=
    ((rφ.domain.ι).isoImage V).inv
  (Scheme.Modules.pullback i).obj
    ((Scheme.Modules.pullback V.ι).obj ((Pℬ.twist n).restrict rφ.domain.ι))

/-- The degreewise comparison morphism restricted over an affine open of the base. -/
abbrev affineRestrictionTheta
    (rφ : RelativeProjMap P𝒜 Pℬ φ)
    (W : S.affineOpens) (n : ℤ) :
    affineRestrictionThetaSource P𝒜 Pℬ φ rφ W n ⟶
      affineRestrictionThetaTarget P𝒜 Pℬ φ rφ W n :=
  let V := affineRestrictionPreimage P𝒜 Pℬ φ rφ W
  let i : (affineRestrictionDomain P𝒜 Pℬ φ rφ W).toScheme ⟶ V.toScheme :=
    ((rφ.domain.ι).isoImage V).inv
  (Scheme.Modules.pullback i).map ((Scheme.Modules.pullback V.ι).map (rφ.theta n))

/-- An affine-chart comparison between a relative projective-spectrum map and the absolute
projective-spectrum map induced on sections over an affine base open. -/
structure AffineChartCompatibility
    (rφ : RelativeProjMap P𝒜 Pℬ φ)
    (W : S.affineOpens) where
  /-- The explicit graded-ring model for the target of the restricted map. -/
  projModelX : Scheme.Hom.AbsoluteProjModel
  /-- The explicit graded-ring model for the source of the restricted map. -/
  projModelY : Scheme.Hom.AbsoluteProjModel
  /-- A chosen integral-twist presentation on the target affine model. -/
  projPresentationX : projModelX.TwistPresentation
  /-- A chosen integral-twist presentation on the source affine model. -/
  projPresentationY : projModelY.TwistPresentation
  /-- The affine base is identified with the base spectrum of the target model. -/
  specBaseIsoX : (W : S.Opens).toScheme ≅ projModelX.specBase
  /-- The affine base is identified with the base spectrum of the source model. -/
  specBaseIsoY : (W : S.Opens).toScheme ≅ projModelY.specBase
  /-- The degree-`d` sections of the target presentation agree with the degree-`d` part of its
  affine model. -/
  degreePieceSectionsIsoX :
    ∀ d : ℕ,
      (P𝒜.algebra (Int.ofNat d)).val.obj (Opposite.op (W : S.Opens)) ≃
        projModelX.homogeneousPiece d
  /-- The degree-`d` sections of the source presentation agree with the degree-`d` part of its
  affine model. -/
  degreePieceSectionsIsoY :
    ∀ d : ℕ,
      (Pℬ.algebra (Int.ofNat d)).val.obj (Opposite.op (W : S.Opens)) ≃
        projModelY.homogeneousPiece d
  /-- The graded ring homomorphism on sections over the affine base open. -/
  sectionMap : projModelX.GradedHom projModelY
  /-- The graded ring homomorphism is induced degreewise by the algebra-sheaf morphism. -/
  sectionMap_spec :
    ∀ d : ℕ, ∀ x : projModelX.homogeneousPiece d,
      degreePieceSectionsIsoY d
          ((((φ.hom (Int.ofNat d)).val.app (Opposite.op (W : S.Opens))).hom)
            ((degreePieceSectionsIsoX d).symm x)) =
        (sectionMap.gradedAddHom d) x
  /-- The absolute projective spectrum of the target model is the target affine restriction. -/
  projIsoX : projModelX.proj ≅ (pX ⁻¹ᵁ (W : S.Opens)).toScheme
  /-- The absolute projective spectrum of the source model is the source affine restriction. -/
  projIsoY : projModelY.proj ≅ (pY ⁻¹ᵁ (W : S.Opens)).toScheme
  /-- The target affine model is compatible with the structural morphism to the base. -/
  projIsoX_over_base :
    projIsoX.inv ≫ projModelX.toSpecBase =
      (pX ∣_ (W : S.Opens)) ≫ specBaseIsoX.hom
  /-- The source affine model is compatible with the structural morphism to the base. -/
  projIsoY_over_base :
    projIsoY.inv ≫ projModelY.toSpecBase =
      (pY ∣_ (W : S.Opens)) ≫ specBaseIsoY.hom
  /-- The absolute projective-spectrum map induced by the homomorphism on sections. -/
  localProjMap : sectionMap.ProjMap projPresentationX projPresentationY
  /-- The natural domain of the absolute map is identified with the affine restriction of the
  relative domain. -/
  domainIso :
    sectionMap.domain.toScheme ≅
      (affineRestrictionDomain P𝒜 Pℬ φ rφ W).toScheme
  /-- The domain identification is compatible with the inclusions into the source scheme. -/
  domain_over_source :
    domainIso.hom ≫ (affineRestrictionDomain P𝒜 Pℬ φ rφ W).ι =
      sectionMap.domain.ι ≫ projIsoY.hom ≫ (pY ⁻¹ᵁ (W : S.Opens)).ι
  /-- The restricted relative map agrees with the absolute projective-spectrum map. -/
  map_eq :
    domainIso.hom ≫ affineRestrictionMap P𝒜 Pℬ φ rφ W =
      localProjMap.map ≫ projIsoX.hom
  /-- The source of the absolute twist comparison is identified with the pullback of the
  restricted relative source twist. -/
  thetaSourceIso :
    ∀ n : ℤ,
      (Scheme.Modules.pullback localProjMap.map).obj (projPresentationX.actualTwist n) ≅
        (Scheme.Modules.pullback domainIso.hom).obj
          (affineRestrictionThetaSource P𝒜 Pℬ φ rφ W n)
  /-- The target of the absolute twist comparison is identified with the pullback of the
  restricted relative target twist. -/
  thetaTargetIso :
    ∀ n : ℤ,
      (Scheme.Modules.pullback sectionMap.domain.ι).obj (projPresentationY.actualTwist n) ≅
        (Scheme.Modules.pullback domainIso.hom).obj
          (affineRestrictionThetaTarget P𝒜 Pℬ φ rφ W n)
  /-- The restricted degreewise comparison agrees with the absolute twist comparison after
  transport through the chosen identifications. -/
  theta_eq :
    ∀ n : ℤ,
      localProjMap.theta n ≫ (thetaTargetIso n).hom =
        (thetaSourceIso n).hom ≫
          (Scheme.Modules.pullback domainIso.hom).map
            (affineRestrictionTheta P𝒜 Pℬ φ rφ W n)

namespace AffineChartCompatibility

/-- Transport an affine-chart comparison along an equality of relative projective-spectrum
maps. -/
def ofEq
    {rφ rφ' : RelativeProjMap P𝒜 Pℬ φ}
    {W : S.affineOpens}
    (h : rφ = rφ')
    (C : AffineChartCompatibility P𝒜 Pℬ φ rφ W) :
    AffineChartCompatibility P𝒜 Pℬ φ rφ' W :=
  h ▸ C

/-- The degree-zero spectrum maps to the affine base by the model's scalar map.
No inverse to the scalar map, or identification of the base with degree zero, is required. -/
def specZeroToBaseX
    {rφ : RelativeProjMap P𝒜 Pℬ φ} {W : S.affineOpens}
    (C : AffineChartCompatibility P𝒜 Pℬ φ rφ W) :
    C.projModelX.specZero ⟶ (W : S.Opens).toScheme :=
  Spec.map C.projModelX.baseToZero ≫ C.specBaseIsoX.inv

/-- The source model's degree-zero spectrum maps to the affine base by its scalar map. -/
def specZeroToBaseY
    {rφ : RelativeProjMap P𝒜 Pℬ φ} {W : S.affineOpens}
    (C : AffineChartCompatibility P𝒜 Pℬ φ rφ W) :
    C.projModelY.specZero ⟶ (W : S.Opens).toScheme :=
  Spec.map C.projModelY.baseToZero ≫ C.specBaseIsoY.inv

set_option backward.isDefEq.respectTransparency false in
/-- The target structural morphism factors through degree zero in the correct direction. -/
theorem projIsoX_over_base_via_zero
    {rφ : RelativeProjMap P𝒜 Pℬ φ} {W : S.affineOpens}
    (C : AffineChartCompatibility P𝒜 Pℬ φ rφ W) :
    C.projIsoX.inv ≫ C.projModelX.toSpecZero ≫ specZeroToBaseX P𝒜 Pℬ φ C =
      (pX ∣_ (W : S.Opens)) := by
  simpa only [specZeroToBaseX, Scheme.Hom.AbsoluteProjModel.toSpecBase,
    Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun f ↦ f ≫ C.specBaseIsoX.inv) C.projIsoX_over_base

set_option backward.isDefEq.respectTransparency false in
/-- The source structural morphism factors through degree zero in the correct direction. -/
theorem projIsoY_over_base_via_zero
    {rφ : RelativeProjMap P𝒜 Pℬ φ} {W : S.affineOpens}
    (C : AffineChartCompatibility P𝒜 Pℬ φ rφ W) :
    C.projIsoY.inv ≫ C.projModelY.toSpecZero ≫ specZeroToBaseY P𝒜 Pℬ φ C =
      (pY ∣_ (W : S.Opens)) := by
  simpa only [specZeroToBaseY, Scheme.Hom.AbsoluteProjModel.toSpecBase,
    Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    congrArg (fun f ↦ f ≫ C.specBaseIsoY.inv) C.projIsoY_over_base

/-- An affine-chart comparison simultaneously satisfies its section-map, base, domain, scheme-map,
and degreewise twist compatibility laws. -/
theorem spec
    {rφ : RelativeProjMap P𝒜 Pℬ φ}
    {W : S.affineOpens}
    (C : AffineChartCompatibility P𝒜 Pℬ φ rφ W) :
    (∀ d : ℕ, ∀ x : C.projModelX.homogeneousPiece d,
      C.degreePieceSectionsIsoY d
          ((((φ.hom (Int.ofNat d)).val.app (Opposite.op (W : S.Opens))).hom)
            ((C.degreePieceSectionsIsoX d).symm x)) =
        (C.sectionMap.gradedAddHom d) x) ∧
      (C.projIsoX.inv ≫ C.projModelX.toSpecBase =
        (pX ∣_ (W : S.Opens)) ≫ C.specBaseIsoX.hom) ∧
      (C.projIsoY.inv ≫ C.projModelY.toSpecBase =
        (pY ∣_ (W : S.Opens)) ≫ C.specBaseIsoY.hom) ∧
      (C.domainIso.hom ≫ (affineRestrictionDomain P𝒜 Pℬ φ rφ W).ι =
        C.sectionMap.domain.ι ≫ C.projIsoY.hom ≫ (pY ⁻¹ᵁ (W : S.Opens)).ι) ∧
      (C.domainIso.hom ≫ affineRestrictionMap P𝒜 Pℬ φ rφ W =
        C.localProjMap.map ≫ C.projIsoX.hom) ∧
      (∀ n : ℤ,
        C.localProjMap.theta n ≫ (C.thetaTargetIso n).hom =
          (C.thetaSourceIso n).hom ≫
            (Scheme.Modules.pullback C.domainIso.hom).map
              (affineRestrictionTheta P𝒜 Pℬ φ rφ W n)) :=
  ⟨C.sectionMap_spec, C.projIsoX_over_base, C.projIsoY_over_base,
    C.domain_over_source, C.map_eq, C.theta_eq⟩

end AffineChartCompatibility

/-- Restrict the entire triple to the inverse image of a base open. The domain is
an open of the original source, so equality of triples compares actual maps and
all integer theta, rather than allowing arbitrary comparison isomorphisms. -/
def baseRestrictionTriple (r : RelativeProjMap P𝒜 Pℬ φ) (W : S.affineOpens) :
    RelativeProjMap P𝒜 Pℬ φ where
  domain := r.domain ⊓ (pY ⁻¹ᵁ W.1)
  map := Y.homOfLE inf_le_left ≫ r.map
  map_over_base := by
    rw [Category.assoc, r.map_over_base, ← Category.assoc, Scheme.homOfLE_ι]
  theta n :=
    (Scheme.Modules.pullbackComp (Y.homOfLE inf_le_left) r.map).inv.app _ ≫
      (Scheme.Modules.pullback (Y.homOfLE inf_le_left)).map (r.theta n) ≫
      (Scheme.Modules.pullback (Y.homOfLE inf_le_left)).map
        ((Scheme.Modules.restrictFunctorIsoPullback r.domain.ι).hom.app _) ≫
      (Scheme.Modules.pullbackComp (Y.homOfLE inf_le_left) r.domain.ι).hom.app _ ≫
      (Scheme.Modules.pullbackCongr (Scheme.homOfLE_ι Y inf_le_left)).hom.app _ ≫
      (Scheme.Modules.restrictFunctorIsoPullback
        (r.domain ⊓ (pY ⁻¹ᵁ W.1)).ι).inv.app _

/-- Canonical compatibility fixes the whole local triple constructed from the
actual section rings and the presentation's specified comparisons. The legacy
`AffineChartCompatibility` above is weaker and is not a uniqueness criterion. -/
structure CanonicalAffineChartCompatibility (r : RelativeProjMap P𝒜 Pℬ φ)
    (W : S.affineOpens) : Prop where
  localTriple_eq : baseRestrictionTriple P𝒜 Pℬ φ r W =
    AffineConstruction.localTriple P𝒜 Pℬ φ W

namespace CanonicalAffineChartCompatibility

open AffineConstruction

/-- The fixed explicit model is the direct sum of the actual sections. -/
def sectionModel (P : Scheme.Hom.RelativeProjPresentation pX) (W : S.affineOpens) :
    Scheme.Hom.AbsoluteProjModel where
  baseRing := S.presheaf.obj (Opposite.op W.1)
  ring := CommRingCat.of (sectionRing P W.1)
  grade := Submodule Γ(S, W.1) (sectionRing P W.1)
  gradeSetLike := inferInstance
  gradeAddSubgroupClass := inferInstance
  grading := sectionGrading P W.1
  grading_inst := inferInstance
  baseToRing := CommRingCat.ofHom (algebraMap Γ(S, W.1) (sectionRing P W.1))
  baseToRing_mem_zero r := (NatAffineOpenSectionProj.baseToZero (nonnegativeAlgebra P) W.1 r).2

/-- The absolute local map uses the actual section morphism and Serre fraction maps. -/
def sectionProjMap (W : S.affineOpens) :
    ProjMap (ProjTwistPresentation.serre (sectionGrading P𝒜 W.1))
      (ProjTwistPresentation.serre (sectionGrading Pℬ W.1))
      (gradedSectionMap P𝒜 Pℬ φ W.1) where
  map := sectionSchemeMap P𝒜 Pℬ φ W
  theta := sectionTwistMap P𝒜 Pℬ φ W
  degree_commutes := (ProjTwistPresentation.serre (sectionGrading P𝒜 W.1)).presentationMap_degree_commutes _ _
  theta_map_one := (ProjTwistPresentation.serre (sectionGrading P𝒜 W.1)).presentationMap_map_one _ _
  theta_map_mul := (ProjTwistPresentation.serre (sectionGrading P𝒜 W.1)).presentationMap_map_mul _ _
  preimage_basicOpen := projMapMap_preimage_basicOpen _
  basicOpenIsoSpec_inv_comp := projMapMap_basicOpenIsoSpec_inv_comp _

/-- The fixed section model has the specified structural map to the actual base. -/
theorem sectionModel_over_base (P : Scheme.Hom.RelativeProjPresentation pX)
    (W : S.affineOpens) :
    (sectionComparisonIso P W).inv ≫ (sectionModel P W).toSpecBase =
      (pX ∣_ W.1) ≫ W.2.isoSpec.hom := by
  sorry

variable {P𝒜 Pℬ φ} {r : RelativeProjMap P𝒜 Pℬ φ} {W : S.affineOpens}

/-- The image of the fixed section domain is the restricted domain of a canonical triple. -/
theorem domain_image (C : CanonicalAffineChartCompatibility P𝒜 Pℬ φ r W) :
    (pY ⁻¹ᵁ W.1).ι ''ᵁ
      ((sectionComparisonIso Pℬ W).hom ''ᵁ sectionDomain P𝒜 Pℬ φ W) =
        affineRestrictionDomain P𝒜 Pℬ φ r W := by
  sorry

/-- Identify the natural absolute domain with its actual image, then with the restricted
relative domain. No arbitrary comparison isomorphism is supplied or selected. -/
def domainIso (C : CanonicalAffineChartCompatibility P𝒜 Pℬ φ r W) :
    (sectionDomain P𝒜 Pℬ φ W).toScheme ≅
      (affineRestrictionDomain P𝒜 Pℬ φ r W).toScheme :=
  ((sectionComparisonIso Pℬ W).hom.isoImage (sectionDomain P𝒜 Pℬ φ W)) ≪≫
    ((pY ⁻¹ᵁ W.1).ι.isoImage
      ((sectionComparisonIso Pℬ W).hom ''ᵁ sectionDomain P𝒜 Pℬ φ W)) ≪≫
    Y.isoOfEq (domain_image C)

/-- The image-domain identification preserves its inclusion into the source. -/
theorem domain_over_source (C : CanonicalAffineChartCompatibility P𝒜 Pℬ φ r W) :
    (domainIso C).hom ≫ (affineRestrictionDomain P𝒜 Pℬ φ r W).ι =
      (sectionDomain P𝒜 Pℬ φ W).ι ≫ (sectionComparisonIso Pℬ W).hom ≫
        (pY ⁻¹ᵁ W.1).ι := by
  simp [domainIso, Category.assoc, Scheme.Hom.isoImage_hom_ι]

/-- The local scheme-map equality in the fixed coordinates. -/
theorem map_eq (C : CanonicalAffineChartCompatibility P𝒜 Pℬ φ r W) :
    (domainIso C).hom ≫ affineRestrictionMap P𝒜 Pℬ φ r W =
      sectionSchemeMap P𝒜 Pℬ φ W ≫ (sectionComparisonIso P𝒜 W).hom := by
  sorry

/-- The same equality with target the total relative scheme, for pullback transport. -/
theorem source_eq (C : CanonicalAffineChartCompatibility P𝒜 Pℬ φ r W) :
    (domainIso C).hom ≫
        ((r.domain.ι).isoImage (affineRestrictionPreimage P𝒜 Pℬ φ r W)).inv ≫
        (affineRestrictionPreimage P𝒜 Pℬ φ r W).ι ≫ r.map =
      sectionSchemeMap P𝒜 Pℬ φ W ≫ sectionToSource P𝒜 W := by
  simpa [affineRestrictionMap, Category.assoc, sectionComparisonIso,
    sectionComparison_ι] using congrArg
      (fun f ↦ f ≫ (pX ⁻¹ᵁ W.1).ι) (map_eq C)

/-- The source inclusion equality in the form used by pullback functoriality. -/
theorem target_eq (C : CanonicalAffineChartCompatibility P𝒜 Pℬ φ r W) :
    (domainIso C).hom ≫
        ((r.domain.ι).isoImage (affineRestrictionPreimage P𝒜 Pℬ φ r W)).inv ≫
        (affineRestrictionPreimage P𝒜 Pℬ φ r W).ι ≫ r.domain.ι =
      (sectionDomain P𝒜 Pℬ φ W).ι ≫ sectionToSource Pℬ W := by
  rw [Scheme.Hom.isoImage_inv_ι]
  simpa [sectionComparisonIso, Category.assoc, sectionComparison_ι] using domain_over_source C

/-- The source comparison uses only the specified section-twist comparison and pullback laws. -/
def thetaSourceIso (C : CanonicalAffineChartCompatibility P𝒜 Pℬ φ r W) (n : ℤ) :
    (Scheme.Modules.pullback (sectionSchemeMap P𝒜 Pℬ φ W)).obj (sectionSerreTwist P𝒜 W n) ≅
      (Scheme.Modules.pullback (domainIso C).hom).obj
        (affineRestrictionThetaSource P𝒜 Pℬ φ r W n) :=
  let f := sectionSchemeMap P𝒜 Pℬ φ W
  let e := (domainIso C).hom
  let V := affineRestrictionPreimage P𝒜 Pℬ φ r W
  let i := ((r.domain.ι).isoImage V).inv
  (Scheme.Modules.pullback f).mapIso (sectionTwistComparisonIso P𝒜 W n).symm ≪≫
    (Scheme.Modules.pullbackComp f (sectionToSource P𝒜 W)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (source_eq C).symm).app _ ≪≫
    (Scheme.Modules.pullbackComp e (i ≫ V.ι ≫ r.map)).symm.app _ ≪≫
    (Scheme.Modules.pullback e).mapIso
      ((Scheme.Modules.pullbackComp i (V.ι ≫ r.map)).symm.app _) ≪≫
    (Scheme.Modules.pullback e).mapIso ((Scheme.Modules.pullback i).mapIso
      ((Scheme.Modules.pullbackComp V.ι r.map).symm.app _))

/-- The target comparison is fixed by the source-domain inclusion. -/
def thetaTargetIso (C : CanonicalAffineChartCompatibility P𝒜 Pℬ φ r W) (n : ℤ) :
    (Scheme.Modules.pullback (sectionDomain P𝒜 Pℬ φ W).ι).obj (sectionSerreTwist Pℬ W n) ≅
      (Scheme.Modules.pullback (domainIso C).hom).obj
        (affineRestrictionThetaTarget P𝒜 Pℬ φ r W n) :=
  let j := (sectionDomain P𝒜 Pℬ φ W).ι
  let e := (domainIso C).hom
  let V := affineRestrictionPreimage P𝒜 Pℬ φ r W
  let i := ((r.domain.ι).isoImage V).inv
  (Scheme.Modules.pullback j).mapIso (sectionTwistComparisonIso Pℬ W n).symm ≪≫
    (Scheme.Modules.pullbackComp j (sectionToSource Pℬ W)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (target_eq C).symm).app _ ≪≫
    (Scheme.Modules.pullbackComp e (i ≫ V.ι ≫ r.domain.ι)).symm.app _ ≪≫
    (Scheme.Modules.pullback e).mapIso
      ((Scheme.Modules.pullbackComp i (V.ι ≫ r.domain.ι)).symm.app _) ≪≫
    (Scheme.Modules.pullback e).mapIso ((Scheme.Modules.pullback i).mapIso
      ((Scheme.Modules.pullbackComp V.ι r.domain.ι).symm.app _)) ≪≫
    (Scheme.Modules.pullback e).mapIso ((Scheme.Modules.pullback i).mapIso
      ((Scheme.Modules.pullback V.ι).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback r.domain.ι).symm.app _)))

/-- The fixed comparisons transport the actual local theta, in every integer degree. -/
theorem theta_eq (C : CanonicalAffineChartCompatibility P𝒜 Pℬ φ r W) (n : ℤ) :
    sectionTwistMap P𝒜 Pℬ φ W n ≫ (thetaTargetIso C n).hom =
      (thetaSourceIso C n).hom ≫ (Scheme.Modules.pullback (domainIso C).hom).map
        (affineRestrictionTheta P𝒜 Pℬ φ r W n) := by
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- Explicit conversion to the legacy comparison structure. All its models, maps,
and twist identifications are fixed constructions, not freely chosen witnesses. -/
def toAffineChartCompatibility (C : CanonicalAffineChartCompatibility P𝒜 Pℬ φ r W) :
    AffineChartCompatibility P𝒜 Pℬ φ r W where
  projModelX := sectionModel P𝒜 W
  projModelY := sectionModel Pℬ W
  projPresentationX := ProjTwistPresentation.serre (sectionGrading P𝒜 W.1)
  projPresentationY := ProjTwistPresentation.serre (sectionGrading Pℬ W.1)
  specBaseIsoX := W.2.isoSpec
  specBaseIsoY := W.2.isoSpec
  degreePieceSectionsIsoX d := (NatAffineOpenSectionProj.gradeEquiv (nonnegativeAlgebra P𝒜) W.1 d).toEquiv
  degreePieceSectionsIsoY d := (NatAffineOpenSectionProj.gradeEquiv (nonnegativeAlgebra Pℬ) W.1 d).toEquiv
  sectionMap := gradedSectionMap P𝒜 Pℬ φ W.1
  sectionMap_spec d x := by
    change NatAffineOpenSectionProj.gradeEquiv (nonnegativeAlgebra Pℬ) W.1 d
        (((φ.hom (d : ℤ)).val.app (Opposite.op W.1)).hom
          ((NatAffineOpenSectionProj.gradeEquiv (nonnegativeAlgebra P𝒜) W.1 d).symm x)) =
      (gradedSectionMap P𝒜 Pℬ φ W.1).gradedAddHom d x
    simpa only [AddEquiv.apply_symm_apply] using (gradedSectionMap_degree P𝒜 Pℬ φ W.1 d
      ((NatAffineOpenSectionProj.gradeEquiv (nonnegativeAlgebra P𝒜) W.1 d).symm x)).symm
  projIsoX := sectionComparisonIso P𝒜 W
  projIsoY := sectionComparisonIso Pℬ W
  projIsoX_over_base := sectionModel_over_base P𝒜 W
  projIsoY_over_base := sectionModel_over_base Pℬ W
  localProjMap := sectionProjMap P𝒜 Pℬ φ W
  domainIso := domainIso C
  domain_over_source := domain_over_source C
  map_eq := map_eq C
  thetaSourceIso := thetaSourceIso C
  thetaTargetIso := thetaTargetIso C
  theta_eq := theta_eq C

end CanonicalAffineChartCompatibility

/-- Extensionality of partial triples on the affine opens of the base.
The scheme part is cover ext; the module part is sheaf-morphism ext in each degree. -/
theorem baseRestrictionTriple_ext {r r' : RelativeProjMap P𝒜 Pℬ φ}
    (h : ∀ W : S.affineOpens,
      baseRestrictionTriple P𝒜 Pℬ φ r W = baseRestrictionTriple P𝒜 Pℬ φ r' W) :
    r = r' := by
  exact AffineGluing.restrictToBase_ext P𝒜 Pℬ φ h

/-- Local computation of all three components of the glued producer.
This packages the domain, map, and every integer theta restriction formula. -/
theorem gluedRelativeProjMap_restriction (W : S.affineOpens) :
    baseRestrictionTriple P𝒜 Pℬ φ (AffineGluing.gluedRelativeProjMap P𝒜 Pℬ φ) W =
      AffineConstruction.localTriple P𝒜 Pℬ φ W := by
  exact AffineGluing.gluedRelativeProjMap_restrictToBase P𝒜 Pℬ φ W

/-- Direct certificate for the fixed glued producer; no existence witness is selected. -/
def gluedCanonicalAffineChartCompatibility (W : S.affineOpens) :
    CanonicalAffineChartCompatibility P𝒜 Pℬ φ
      (AffineGluing.gluedRelativeProjMap P𝒜 Pℬ φ) W :=
  ⟨gluedRelativeProjMap_restriction P𝒜 Pℬ φ W⟩

/-- The glued producer also supplies the legacy comparison data directly. -/
def gluedAffineChartCompatibility (W : S.affineOpens) :
    AffineChartCompatibility P𝒜 Pℬ φ (AffineGluing.gluedRelativeProjMap P𝒜 Pℬ φ) W :=
  (gluedCanonicalAffineChartCompatibility P𝒜 Pℬ φ W).toAffineChartCompatibility

/-- Canonical local equality determines the global triple by covering extensionality. -/
theorem affine_compatibility_unique {r r' : RelativeProjMap P𝒜 Pℬ φ}
    (h : ∀ W, Nonempty (CanonicalAffineChartCompatibility P𝒜 Pℬ φ r W))
    (h' : ∀ W, Nonempty (CanonicalAffineChartCompatibility P𝒜 Pℬ φ r' W)) : r = r' := by
  apply baseRestrictionTriple_ext P𝒜 Pℬ φ
  intro W
  exact (h W).elim fun C ↦ (h' W).elim fun C' ↦
    C.localTriple_eq.trans C'.localTriple_eq.symm

/-- There is a unique triple agreeing with the fixed section construction on every
base affine. The existence witness is the actual glued producer. -/
theorem existsUnique_of_affine :
    ∃! rφ : RelativeProjMap P𝒜 Pℬ φ,
      ∀ W : S.affineOpens, Nonempty (CanonicalAffineChartCompatibility P𝒜 Pℬ φ rφ W) := by
  refine ⟨AffineGluing.gluedRelativeProjMap P𝒜 Pℬ φ,
    fun W ↦ ⟨gluedCanonicalAffineChartCompatibility P𝒜 Pℬ φ W⟩, ?_⟩
  intro r hr
  exact affine_compatibility_unique P𝒜 Pℬ φ hr
    (fun W ↦ ⟨gluedCanonicalAffineChartCompatibility P𝒜 Pℬ φ W⟩)

/-- Equality follows from local equality and cover ext, independently of existence. -/
theorem eq_of_affine
    {rφ rφ' : RelativeProjMap P𝒜 Pℬ φ}
    (hcompat : ∀ W : S.affineOpens, Nonempty (CanonicalAffineChartCompatibility P𝒜 Pℬ φ rφ W))
    (hcompat' : ∀ W : S.affineOpens, Nonempty (CanonicalAffineChartCompatibility P𝒜 Pℬ φ rφ' W)) :
    rφ = rφ' :=
  affine_compatibility_unique P𝒜 Pℬ φ hcompat hcompat'

/-- The restriction of a relative projective-spectrum map over an affine base open commutes with
the structural morphisms to that open. -/
theorem affineRestrictionMap_over_base
    (rφ : RelativeProjMap P𝒜 Pℬ φ)
    (W : S.affineOpens) :
    affineRestrictionMap P𝒜 Pℬ φ rφ W ≫
        (pX ∣_ (W : S.Opens)) ≫ (W : S.Opens).ι =
      (affineRestrictionDomain P𝒜 Pℬ φ rφ W).ι ≫ pY := sorry

end RelativeProjMap

end

end AlgebraicGeometry
