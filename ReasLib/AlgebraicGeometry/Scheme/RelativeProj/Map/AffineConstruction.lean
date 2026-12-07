module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Map.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Reindex

/-!
# Section constructions for relative Proj maps

The section rings below are direct sums of the actual nonnegative section modules.
In particular their degree-zero ring is not identified with the ring of functions
on the base. The scalar map is the function-times-unit map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] AlgebraicGeometry.Scheme.Hom.AbsoluteProjModel.gradeSetLike
  AlgebraicGeometry.Scheme.Hom.AbsoluteProjModel.gradeAddSubgroupClass
  AlgebraicGeometry.Scheme.Hom.AbsoluteProjModel.grading_inst

namespace AlgebraicGeometry.RelativeProjMap.AffineConstruction

variable {S X Y : Scheme.{u}} {pX : X ⟶ S} {pY : Y ⟶ S}

/-- Restrict the integer grading to nonnegative degrees, retaining the actual modules. -/
def nonnegativeAlgebra (P : Scheme.Hom.RelativeProjPresentation pX) :
    GradedAlgebraSheaf.{u, u} S.sheaf ℕ :=
  P.algebra.reindex (Nat.castAddMonoidHom ℤ)

/-- Commutativity of the nonnegative algebra follows locally from the commutative
ring models of the presentation. No condition on the negative pieces is needed. -/
theorem nonnegativeAlgebra_isCommutative (P : Scheme.Hom.RelativeProjPresentation pX) :
    (nonnegativeAlgebra P).IsCommutative := by
  sorry

attribute [local instance] nonnegativeAlgebra_isCommutative

abbrev sectionRing (P : Scheme.Hom.RelativeProjPresentation pX) (W : S.Opens) :=
  NatAffineOpenSectionProj.sectionRing (nonnegativeAlgebra P) W

abbrev sectionGrading (P : Scheme.Hom.RelativeProjPresentation pX) (W : S.Opens) :=
  NatAffineOpenSectionProj.grading (nonnegativeAlgebra P) W

variable (P : Scheme.Hom.RelativeProjPresentation pX)
    (Q : Scheme.Hom.RelativeProjPresentation pY) (φ : P.algebra ⟶ Q.algebra)

/-- Apply the original sheaf homomorphism in each direct-sum coordinate. -/
def sectionAddHom (W : S.Opens) : sectionRing P W →+ sectionRing Q W :=
  DirectSum.toAddMonoid
    (fun n ↦ (DirectSum.of (NatAffineOpenSectionProj.degree (nonnegativeAlgebra Q) W) n).comp
      ((φ.hom (n : ℤ)).val.app (op W)).hom.toAddMonoidHom)

/-- The original algebra-sheaf homomorphism supplies the ring laws of the actual sum map. -/
theorem sectionAddHom_laws (W : S.Opens) :
    sectionAddHom P Q φ W 1 = 1 ∧ ∀ a b,
      sectionAddHom P Q φ W (a * b) = sectionAddHom P Q φ W a * sectionAddHom P Q φ W b := by
  sorry

/-- The ring homomorphism on actual sections, applied coordinate by coordinate. -/
def sectionMap (W : S.Opens) : sectionRing P W →+* sectionRing Q W :=
  { sectionAddHom P Q φ W with
    map_one' := (sectionAddHom_laws P Q φ W).1
    map_mul' := (sectionAddHom_laws P Q φ W).2 }

@[simp]
theorem sectionMap_of (W : S.Opens) (n : ℕ)
    (x : Γ(P.algebra (n : ℤ), W)) :
    sectionMap P Q φ W (DirectSum.of _ n x) =
      DirectSum.of _ n (((φ.hom (n : ℤ)).val.app (op W)).hom x) :=
  by
    simp [sectionMap, sectionAddHom] <;> rfl

/-- The section homomorphism preserves the actual homogeneous summands. -/
def gradedSectionMap (W : S.Opens) : sectionGrading P W →+*ᵍ sectionGrading Q W where
  toRingHom := sectionMap P Q φ W
  map_mem := by
    rintro n x ⟨a, rfl⟩
    exact ⟨((φ.hom (n : ℤ)).val.app (op W)).hom a,
      (sectionMap_of P Q φ W n a).symm⟩

/-- A presentation-level spelling of the actual graded section map. -/
abbrev presentationSectionMap (W : S.affineOpens) := gradedSectionMap P Q φ W.1

@[simp]
theorem gradedSectionMap_degree (W : S.Opens) (n : ℕ)
    (x : Γ(P.algebra (n : ℤ), W)) :
    (gradedSectionMap P Q φ W).gradedAddHom n
        (NatAffineOpenSectionProj.gradeEquiv (nonnegativeAlgebra P) W n x) =
      NatAffineOpenSectionProj.gradeEquiv (nonnegativeAlgebra Q) W n
        (((φ.hom (n : ℤ)).val.app (op W)).hom x) := by
  apply Subtype.ext
  exact sectionMap_of P Q φ W n x

/-- The scalar map is preserved, even when functions do not exhaust degree zero. -/
theorem sectionMap_baseToZero (W : S.Opens) (r : Γ(S, W)) :
    sectionMap P Q φ W
        (NatAffineOpenSectionProj.baseToZero (nonnegativeAlgebra P) W r) =
      (NatAffineOpenSectionProj.baseToZero (nonnegativeAlgebra Q) W r : sectionRing Q W) := by
  change sectionMap P Q φ W (DirectSum.of _ 0 (r • P.algebra.one (op W))) =
    DirectSum.of _ 0 (r • Q.algebra.one (op W))
  rw [sectionMap_of]
  congr 1
  rw [map_smul]
  exact congrArg (fun x ↦ r • x) (φ.map_one (op W))

/-- The explicit map of sections commutes with restriction to any smaller open. -/
theorem sectionMap_restriction {U W : S.Opens} (h : U ≤ W) :
    (NatAffineOpenSectionProj.restriction (nonnegativeAlgebra Q) h).comp
        (sectionMap P Q φ W) =
      (sectionMap P Q φ U).comp
        (NatAffineOpenSectionProj.restriction (nonnegativeAlgebra P) h) := by
  apply DirectSum.ringHom_ext
  intro n x
  simp only [RingHom.comp_apply,
    sectionMap_of, NatAffineOpenSectionProj.restriction_of]
  congr 1
  exact congrArg (fun f ↦ f x) ((φ.hom (n : ℤ)).val.naturality (homOfLE h).op).symm

/-- The absolute section Proj map, constructed by the homogeneous-localization owner. -/
abbrev sectionProjMap (W : S.affineOpens) := projMapMap (gradedSectionMap P Q φ W.1)

/-- The natural open domain, before transporting to the relative source. -/
abbrev sectionDomain (W : S.affineOpens) := projMapDomain (gradedSectionMap P Q φ W.1)

/-- The actual scheme map glued from homogeneous-localization ring maps. -/
abbrev sectionSchemeMap (W : S.affineOpens) := projMapMap (gradedSectionMap P Q φ W.1)

/-- The absolute local triple is over the actual affine base. -/
theorem sectionSchemeMap_over_base (W : S.affineOpens) :
    sectionSchemeMap P Q φ W ≫ NatAffineOpenSectionProj.toAffineOpen (nonnegativeAlgebra P) W =
      (sectionDomain P Q φ W).ι ≫
        NatAffineOpenSectionProj.toAffineOpen (nonnegativeAlgebra Q) W := by
  sorry

/-- The ring map on a standard chart, with its homogeneous-fraction formula. -/
abbrev sectionFractionMap (W : S.affineOpens) (f : sectionRing P W.1) :=
  HomogeneousLocalization.Away.map (gradedSectionMap P Q φ W.1) f

/-- The standard chart map is induced by the displayed homogeneous localization. -/
theorem sectionSchemeMap_chart (W : S.affineOpens) {f : sectionRing P W.1} {d : ℕ}
    (hd : 0 < d) (hf : f ∈ sectionGrading P W.1 d) :
    (Proj.basicOpenIsoSpec (sectionGrading Q W.1)
      (gradedSectionMap P Q φ W.1 f) ((gradedSectionMap P Q φ W.1).map_mem hf) hd).inv ≫
      (Proj (sectionGrading Q W.1)).homOfLE
        (basicOpen_le_projMapDomain (gradedSectionMap P Q φ W.1) hd hf) ≫
      sectionSchemeMap P Q φ W =
        Spec.map (CommRingCat.ofHom (sectionFractionMap P Q φ W f)) ≫
          Proj.awayι (sectionGrading P W.1) f hf hd :=
  projMapMap_basicOpenIsoSpec_inv_comp _ hd hf

section ChartSections

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒢 : ℕ → σ) [GradedRing 𝒢]
variable (V U : S.affineOpens) (h : U.1 ≤ V.1)
    (e : ∀ n : ℕ, Γ(P.algebra (n : ℤ), V.1) ≃+ 𝒢 n)

/-- Read a homogeneous coordinate in the stored chart, restrict it, and include it
in the corresponding actual section summand. -/
def modelSectionAddHom : A →+ sectionRing P U.1 :=
  (DirectSum.toAddMonoid (fun n ↦
    (DirectSum.of (NatAffineOpenSectionProj.degree (nonnegativeAlgebra P) U.1) n).comp
      ((((P.algebra (n : ℤ)).val.map (homOfLE h).op).hom.toAddMonoidHom).comp
        (e n).symm.toAddMonoidHom))).comp
    (DirectSum.decomposeRingEquiv 𝒢).toAddEquiv.toAddMonoidHom

/-- The stored multiplicative model makes the explicit sum map a ring map. -/
theorem modelSectionAddHom_laws
    (he : AffineOpenSectionProj.IsAffineOpenSectionModel 𝒢 P.algebra V e) :
    modelSectionAddHom P 𝒢 V U h e 1 = 1 ∧
      ∀ a b, modelSectionAddHom P 𝒢 V U h e (a * b) =
        modelSectionAddHom P 𝒢 V U h e a * modelSectionAddHom P 𝒢 V U h e b := by
  sorry

/-- The chart-to-sections ring map uses only decomposition, the stored degreewise
identifications, and actual restriction maps. -/
def modelSectionRingHom
    (he : AffineOpenSectionProj.IsAffineOpenSectionModel 𝒢 P.algebra V e) :
    A →+* sectionRing P U.1 :=
  { modelSectionAddHom P 𝒢 V U h e with
    map_one' := (modelSectionAddHom_laws P 𝒢 V U h e he).1
    map_mul' := (modelSectionAddHom_laws P 𝒢 V U h e he).2 }

/-- On homogeneous elements the chart map is exactly restriction of the inverse
stored coordinate identification. -/
theorem modelSectionRingHom_homogeneous
    (he : AffineOpenSectionProj.IsAffineOpenSectionModel 𝒢 P.algebra V e)
    (n : ℕ) (a : 𝒢 n) :
    modelSectionRingHom P 𝒢 V U h e he a =
      DirectSum.of _ n (((P.algebra (n : ℤ)).val.map (homOfLE h).op).hom ((e n).symm a)) := by
  change (DirectSum.toAddMonoid (fun k ↦
    (DirectSum.of (NatAffineOpenSectionProj.degree (nonnegativeAlgebra P) U.1) k).comp
      ((((P.algebra (k : ℤ)).val.map (homOfLE h).op).hom.toAddMonoidHom).comp
        (e k).symm.toAddMonoidHom))) (DirectSum.decompose 𝒢 (a : A)) = _
  rw [DirectSum.decompose_coe, DirectSum.toAddMonoid_of]
  rfl

/-- The explicit chart-to-sections map respects the homogeneous gradings. -/
def modelSectionGradedHom
    (he : AffineOpenSectionProj.IsAffineOpenSectionModel 𝒢 P.algebra V e) :
    𝒢 →+*ᵍ sectionGrading P U.1 where
  toRingHom := modelSectionRingHom P 𝒢 V U h e he
  map_mem := by
    intro n a ha
    exact ⟨((P.algebra (n : ℤ)).val.map (homOfLE h).op).hom ((e n).symm ⟨a, ha⟩),
      (modelSectionRingHom_homogeneous P 𝒢 V U h e he n ⟨a, ha⟩).symm⟩

end ChartSections

/-- All affine refinements of a stored presentation chart and the requested base open.
Using all refinements avoids selecting a neighbourhood from an existence theorem. -/
structure ChartRefinement (P : Scheme.Hom.RelativeProjPresentation pX) (W : S.affineOpens) where
  point : S
  baseOpen : S.affineOpens
  le_chart : baseOpen.1 ≤ (P.affineChart point).baseOpen.1
  le_base : baseOpen.1 ≤ W.1

/-- The actual ring map from a stored presentation model to a refinement's section ring. -/
def chartSectionMap (W : S.affineOpens) (i : ChartRefinement P W) :=
  let C := P.affineChart i.point
  letI := C.affineAlgebra.gradeSetLike
  letI := C.affineAlgebra.gradeAddSubgroupClass
  letI := C.affineAlgebra.grading_inst
  modelSectionGradedHom P C.affineAlgebra.grading C.baseOpen i.baseOpen i.le_chart
    C.degreePieceSectionsIso C.isAffineOpenSectionModel

/-- Quasi-coherence makes the chart restriction map defined on the whole local Proj. -/
theorem chartSectionMap_domain (W : S.affineOpens) (i : ChartRefinement P W) :
    projMapDomain (chartSectionMap P W i) = ⊤ := by
  sorry

/-- The map from the refinement's section Proj to the actual relative total space.
It factors through the presentation's fixed chart, rather than an arbitrary comparison. -/
def chartToSource (W : S.affineOpens) (i : ChartRefinement P W) :
    NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) i.baseOpen.1 ⟶ X :=
  projMapOnTarget (chartSectionMap P W i) (projMapMap (chartSectionMap P W i))
      (chartSectionMap_domain P W i) ≫
    (P.affineChart i.point).sourceIso.inv ≫
      (pX ⁻¹ᵁ (P.affineChart i.point).baseOpen.1).ι

/-- Quasi-coherence makes the actual affine section restriction have full Proj domain. -/
theorem sectionRestriction_domain (W U : S.affineOpens) (h : U.1 ≤ W.1) :
    projMapDomain (NatAffineOpenSectionProj.gradedRestriction (nonnegativeAlgebra P) h) = ⊤ := by
  sorry

/-- The actual transition map of section Proj schemes for nested affine base opens. -/
def sectionRestriction (W U : S.affineOpens) (h : U.1 ≤ W.1) :
    NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) U.1 ⟶
      NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1 :=
  projMapOnTarget (NatAffineOpenSectionProj.gradedRestriction (nonnegativeAlgebra P) h)
    (projMapMap (NatAffineOpenSectionProj.gradedRestriction (nonnegativeAlgebra P) h))
    (sectionRestriction_domain P W U h)

/-- Affine section transitions are open immersions by affine-open base change. -/
theorem sectionRestriction_isOpenImmersion (W U : S.affineOpens) (h : U.1 ≤ W.1) :
    IsOpenImmersion (sectionRestriction P W U h) := by
  sorry

/-- The section Proj schemes of all chart refinements cover the requested section Proj. -/
theorem chartRefinements_cover (W : S.affineOpens)
    (x : NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1) :
    ∃ (i : ChartRefinement P W)
      (y : NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) i.baseOpen.1),
      sectionRestriction P W i.baseOpen i.le_base y = x := by
  sorry

/-- A cover with completely specified objects and maps; only its covering property
uses the local presentation and quasi-coherence. -/
def sectionCover (W : S.affineOpens) :
    (NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1).OpenCover :=
  Scheme.Cover.mkOfCovers (ChartRefinement P W)
    (fun i ↦ NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) i.baseOpen.1)
    (fun i ↦ sectionRestriction P W i.baseOpen i.le_base)
    (chartRefinements_cover P W)
    (fun i ↦ sectionRestriction_isOpenImmersion P W i.baseOpen i.le_base)

/-- The fixed chart maps agree over pairwise intersections. This is a comparison
within one presentation, prior to descent of maps between two presentations. -/
theorem chartToSource_compatible (W : S.affineOpens) (i j : ChartRefinement P W) :
    pullback.fst ((sectionCover P W).f i) ((sectionCover P W).f j) ≫ chartToSource P W i =
      pullback.snd ((sectionCover P W).f i) ((sectionCover P W).f j) ≫ chartToSource P W j := by
  sorry

/-- The specified comparison to the relative total space, glued from the stored charts. -/
def sectionToSource (W : S.affineOpens) :
    NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1 ⟶ X :=
  (sectionCover P W).glueMorphisms (chartToSource P W) (chartToSource_compatible P W)

@[reassoc]
theorem sectionToSource_chart (W : S.affineOpens) (i : ChartRefinement P W) :
    (sectionCover P W).f i ≫ sectionToSource P W = chartToSource P W i :=
  (sectionCover P W).ι_glueMorphisms _ _ i

/-- The specified comparison commutes with the actual scalar map to the base. -/
theorem sectionToSource_over_base (W : S.affineOpens) :
    sectionToSource P W ≫ pX =
      NatAffineOpenSectionProj.toAffineOpen (nonnegativeAlgebra P) W ≫ W.1.ι := by
  sorry

/-- The comparison's image lies in the inverse image of the requested affine base. -/
theorem sectionToSource_mem (W : S.affineOpens)
    (x : NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1) :
    sectionToSource P W x ∈ pX ⁻¹ᵁ W.1 := by
  change (sectionToSource P W ≫ pX) x ∈ W.1
  rw [sectionToSource_over_base]
  exact (NatAffineOpenSectionProj.toAffineOpen (nonnegativeAlgebra P) W x).2

/-- The canonical comparison with the relative restriction. Its forward map is
specified before any invertibility assertion is used. -/
def sectionComparison (W : S.affineOpens) :
    NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1 ⟶ (pX ⁻¹ᵁ W.1).toScheme :=
  IsOpenImmersion.lift (pX ⁻¹ᵁ W.1).ι (sectionToSource P W)
    (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨sectionToSource P W x, sectionToSource_mem P W x⟩, rfl⟩)

/-- The specified comparison is invertible. Its inverse, used below, is the unique
inverse to this particular morphism (the D1 obligation), not a chosen comparison. -/
theorem sectionComparison_isIso (W : S.affineOpens) : IsIso (sectionComparison P W) := by
  sorry

/-- The isomorphism attached to the already specified chart-glued comparison. -/
def sectionComparisonIso (W : S.affineOpens) :
    NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1 ≅ (pX ⁻¹ᵁ W.1).toScheme :=
  letI := sectionComparison_isIso P W
  asIso (sectionComparison P W)

@[reassoc]
theorem sectionComparison_ι (W : S.affineOpens) :
    sectionComparison P W ≫ (pX ⁻¹ᵁ W.1).ι = sectionToSource P W := by
  simp [sectionComparison]

/-- The local open domain in the actual relative source. -/
def localDomain (W : S.affineOpens) : (pY ⁻¹ᵁ W.1).toScheme.Opens :=
  (sectionComparisonIso Q W).inv ⁻¹ᵁ sectionDomain P Q φ W

/-- The local relative scheme map, transported through the fixed comparisons. -/
def localMap (W : S.affineOpens) :
    (localDomain P Q φ W).toScheme ⟶ (pX ⁻¹ᵁ W.1).toScheme :=
  Scheme.Hom.resLE (sectionComparisonIso Q W).inv (sectionDomain P Q φ W)
      (localDomain P Q φ W) le_rfl ≫
    sectionSchemeMap P Q φ W ≫ (sectionComparisonIso P W).hom

/-- The local relative map is over the common affine base. -/
theorem localMap_over_base (W : S.affineOpens) :
    localMap P Q φ W ≫ (pX ∣_ W.1) =
      (localDomain P Q φ W).ι ≫ (pY ∣_ W.1) := by
  sorry

/-- The local map as a morphism in the category over the common affine base. -/
def localOverHom (W : S.affineOpens) :
    Over.mk ((localDomain P Q φ W).ι ≫ (pY ∣_ W.1)) ⟶ Over.mk (pX ∣_ W.1) :=
  Over.homMk (localMap P Q φ W) (localMap_over_base P Q φ W)

/-- The map from the transported domain to the absolute section domain. -/
def localDomainMap (W : S.affineOpens) :
    (localDomain P Q φ W).toScheme ⟶ (sectionDomain P Q φ W).toScheme :=
  Scheme.Hom.resLE (sectionComparisonIso Q W).inv (sectionDomain P Q φ W)
    (localDomain P Q φ W) le_rfl

/-- The inclusion of the local domain into the actual total source. -/
abbrev localSourceInclusion (W : S.affineOpens) : (localDomain P Q φ W).toScheme ⟶ Y :=
  (localDomain P Q φ W).ι ≫ (pY ⁻¹ᵁ W.1).ι

/-- The local map with target the actual total target. -/
abbrev localTargetMap (W : S.affineOpens) : (localDomain P Q φ W).toScheme ⟶ X :=
  localMap P Q φ W ≫ (pX ⁻¹ᵁ W.1).ι

/-- The target map is the prescribed absolute map followed by the prescribed comparison. -/
theorem localTargetMap_eq (W : S.affineOpens) :
    localTargetMap P Q φ W =
      localDomainMap P Q φ W ≫ sectionSchemeMap P Q φ W ≫ sectionToSource P W := by
  simp only [localTargetMap, localMap, localDomainMap, Category.assoc,
    sectionComparisonIso, asIso_hom, sectionComparison_ι]

/-- The source inclusion is the transported inclusion of the absolute natural domain. -/
theorem localSourceInclusion_eq (W : S.affineOpens) :
    localDomainMap P Q φ W ≫ (sectionDomain P Q φ W).ι ≫ sectionToSource Q W =
      localSourceInclusion P Q φ W := by
  have h : localDomainMap P Q φ W ≫ (sectionDomain P Q φ W).ι =
      (localDomain P Q φ W).ι ≫ (sectionComparisonIso Q W).inv :=
    Scheme.Hom.resLE_comp_ι _ _
  calc
    _ = (localDomainMap P Q φ W ≫ (sectionDomain P Q φ W).ι) ≫
        (sectionComparisonIso Q W).hom ≫ (pY ⁻¹ᵁ W.1).ι := by
      simp only [Category.assoc, sectionComparisonIso, asIso_hom, sectionComparison_ι]
    _ = ((localDomain P Q φ W).ι ≫ (sectionComparisonIso Q W).inv) ≫
        (sectionComparisonIso Q W).hom ≫ (pY ⁻¹ᵁ W.1).ι := by rw [h]
    _ = localSourceInclusion P Q φ W := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, localSourceInclusion]

/-- The local domain viewed as an open of the original relative source. -/
def localDomainInSource (W : S.affineOpens) : Y.Opens :=
  (pY ⁻¹ᵁ W.1).ι ''ᵁ localDomain P Q φ W

/-- The local scheme map on that open of the original source. -/
def localMapInSource (W : S.affineOpens) : (localDomainInSource P Q φ W).toScheme ⟶ X :=
  (((pY ⁻¹ᵁ W.1).ι).isoImage (localDomain P Q φ W)).inv ≫ localTargetMap P Q φ W

/-- The image-domain identification preserves the inclusion into the original source. -/
theorem localDomainInSource_ι (W : S.affineOpens) :
    (((pY ⁻¹ᵁ W.1).ι).isoImage (localDomain P Q φ W)).inv ≫
      localSourceInclusion P Q φ W = (localDomainInSource P Q φ W).ι :=
  Scheme.Hom.isoImage_inv_ι _ _

/-- The local map commutes with the structural maps to the original base. -/
theorem localMapInSource_over_base (W : S.affineOpens) :
    localMapInSource P Q φ W ≫ pX = (localDomainInSource P Q φ W).ι ≫ pY := by
  let e := (((pY ⁻¹ᵁ W.1).ι).isoImage (localDomain P Q φ W)).inv
  calc
    _ = e ≫ (localMap P Q φ W ≫ (pX ∣_ W.1)) ≫ W.1.ι := by
      simp only [e, localMapInSource, localTargetMap, Category.assoc, morphismRestrict_ι]
    _ = e ≫ ((localDomain P Q φ W).ι ≫ (pY ∣_ W.1)) ≫ W.1.ι := by
      rw [localMap_over_base]
    _ = (localDomainInSource P Q φ W).ι ≫ pY := by
      simpa only [e, localSourceInclusion, Category.assoc, morphismRestrict_ι] using
        congrArg (fun f ↦ f ≫ pY) (localDomainInSource_ι P Q φ W)

/-- On homogeneous fractions the section chart map applies the original algebra
homomorphism to the numerator and the denominator. -/
theorem sectionFractionMap_mk (W : S.affineOpens) {d : ℕ} {f : sectionRing P W.1}
    (hf : f ∈ sectionGrading P W.1 d) (m : ℕ) (a : sectionRing P W.1)
    (ha : a ∈ sectionGrading P W.1 (m • d)) :
    sectionFractionMap P Q φ W f (HomogeneousLocalization.Away.mk _ hf m a ha) =
      HomogeneousLocalization.Away.mk _ ((gradedSectionMap P Q φ W.1).map_mem hf) m
        (sectionMap P Q φ W.1 a) ((gradedSectionMap P Q φ W.1).map_mem ha) :=
  HomogeneousLocalization.Away.map_mk _ f hf m a ha

/-- Powers of a denominator map to powers of its image, including zero and nilpotent denominators. -/
theorem sectionMap_powers (W : S.affineOpens) (f : sectionRing P W.1) :
    Submonoid.powers f ≤
      (Submonoid.powers (sectionMap P Q φ W.1 f)).comap (sectionMap P Q φ W.1) := by
  rintro _ ⟨m, rfl⟩
  exact ⟨m, (map_pow (sectionMap P Q φ W.1) f m).symm⟩

/-- The actual homogeneous localized-module comparison in any integral degree.
This uses the existing scalar-graded fraction owner. The sheaf comparison below
uses the canonical Serre owner and the same numerator/denominator prescription. -/
abbrev sectionTwistFractionMap (W : S.affineOpens) {d : ℕ}
    (f : sectionGrading P W.1 d) (n : ℤ) :=
  Proj.AssociatedModule.GradedMap.localizedTwistMap (gradedSectionMap P Q φ W.1)
    (Submonoid.powers (f : sectionRing P W.1))
    (Submonoid.powers (sectionMap P Q φ W.1 (f : sectionRing P W.1)))
    (fun t ↦ sectionMap_powers P Q φ W (f : sectionRing P W.1) t.2) n

/-- The integral localization comparison is the actual numerator/denominator map. -/
theorem sectionTwistFractionMap_val (W : S.affineOpens) {d : ℕ}
    (f : sectionGrading P W.1 d) (n : ℤ)
    (z : Proj.AssociatedModule.away (sectionGrading P W.1)
      (Proj.AssociatedModule.GradedMap.regularShift (sectionGrading P W.1) n) f) :
    (sectionTwistFractionMap P Q φ W f n z).val =
      Proj.AssociatedModule.GradedMap.fractionMap (gradedSectionMap P Q φ W.1)
        (Submonoid.powers (f : sectionRing P W.1))
        (Submonoid.powers (sectionMap P Q φ W.1 (f : sectionRing P W.1)))
        (fun t ↦ sectionMap_powers P Q φ W (f : sectionRing P W.1) t.2) z.val := rfl

/-- All integral localization maps compute on every representative, including zero
and nilpotent denominators. The numerator map is `sectionMap_of` of the original φ. -/
theorem sectionTwistFractionMap_mk (W : S.affineOpens) {d : ℕ}
    (f : sectionGrading P W.1 d) (n : ℤ)
    (z : Proj.AssociatedModule.away (sectionGrading P W.1)
      (Proj.AssociatedModule.GradedMap.regularShift (sectionGrading P W.1) n) f)
    (a : sectionRing P W.1) (t : Submonoid.powers (f : sectionRing P W.1))
    (hz : z.val = LocalizedModule.mk a t) :
    (sectionTwistFractionMap P Q φ W f n z).val =
      LocalizedModule.mk (sectionMap P Q φ W.1 a)
        ⟨sectionMap P Q φ W.1 (t : sectionRing P W.1),
          sectionMap_powers P Q φ W (f : sectionRing P W.1) t.2⟩ := by
  rw [sectionTwistFractionMap_val, hz]
  exact Proj.AssociatedModule.GradedMap.fractionMap_mk _ _ _ _ _ _

/-- The local open of the actual source is supported over the requested affine open. -/
theorem localDomainInSource_le (W : S.affineOpens) :
    localDomainInSource P Q φ W ≤ pY ⁻¹ᵁ W.1 :=
  (pY ⁻¹ᵁ W.1).ι_image_le _



/-- The old localized-module prescription and the Serre sheaf owner use the
same quotient lift on underlying fractions. This is the seam between the two APIs. -/
theorem sectionTwistFractionMap_eq_serreFraction (W : S.affineOpens) {d : ℕ}
    (f : sectionGrading P W.1 d) (n : ℤ)
    (z : Proj.AssociatedModule.away (sectionGrading P W.1)
      (Proj.AssociatedModule.GradedMap.regularShift (sectionGrading P W.1) n) f) :
    (sectionTwistFractionMap P Q φ W f n z).val =
      SerrePresentationConstruction.Fractions.ringFractionMap (gradedSectionMap P Q φ W.1)
        (Submonoid.powers (f : sectionRing P W.1))
        (Submonoid.powers (sectionMap P Q φ W.1 (f : sectionRing P W.1)))
        (fun t ↦ sectionMap_powers P Q φ W (f : sectionRing P W.1) t.2) z.val := rfl

/-- The actual Serre algebra on the Proj of the section ring. -/
abbrev sectionSerreAlgebra (W : S.affineOpens) :=
  Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing (sectionGrading P W.1)

/-- The Serre twist, with the scheme-module interface retained. -/
def sectionSerreTwist (W : S.affineOpens) (n : ℤ) :
    (NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1).Modules :=
  sectionSerreAlgebra P W n

/-- The absolute comparison is the sheafification of the homogeneous-fraction map. -/
def sectionTwistMap (W : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (sectionSchemeMap P Q φ W)).obj (sectionSerreTwist P W n) ⟶
      (Scheme.Modules.pullback (sectionDomain P Q φ W).ι).obj (sectionSerreTwist Q W n) :=
  (ProjTwistPresentation.serre (sectionGrading P W.1)).presentationMap
    (ProjTwistAlgebra.canonical (sectionGrading Q W.1)) (gradedSectionMap P Q φ W.1) n

/-- The canonical comparison for restriction of the affine base open. -/
def sectionTwistRestriction (W U : S.affineOpens) (h : U.1 ≤ W.1) (n : ℤ) :
    (Scheme.Modules.pullback (sectionRestriction P W U h)).obj (sectionSerreTwist P W n) ⟶
      sectionSerreTwist P U n :=
  let ψ := NatAffineOpenSectionProj.gradedRestriction (nonnegativeAlgebra P) h
  projMapThetaOnTarget ψ _ _ (projMapMap ψ)
    ((ProjTwistPresentation.serre (sectionGrading P W.1)).presentationMap
      (ProjTwistAlgebra.canonical (sectionGrading P U.1)) ψ n)
    (sectionRestriction_domain P W U h)
    (projMapDomainTopInclusion_comp_ι ψ (sectionRestriction_domain P W U h))

/-- Affine base restriction is base change on the actual Serre modules, in every degree.
D1: only the unique inverse of this already specified fraction map is used. -/
theorem sectionTwistRestriction_isIso (W U : S.affineOpens) (h : U.1 ≤ W.1) (n : ℤ) :
    IsIso (sectionTwistRestriction P W U h n) := by
  sorry

/-- Read a relative twist in a stored chart, using the stored `twist_affine` comparison. -/
def modelTwistComparison (s : S) (n : ℤ) :
    (Scheme.Modules.pullback (P.affineChart s).modelToSource).obj (P.twist n) ⟶
      (P.affineChart s).affineAlgebra.twistAlgebra n :=
  let C := P.affineChart s
  (Scheme.Modules.pullbackComp C.sourceIso.inv (pX ⁻¹ᵁ C.baseOpen.1).ι).inv.app _ ≫
    (Scheme.Modules.pullback C.sourceIso.inv).map
      ((Scheme.Modules.restrictFunctorIsoPullback (pX ⁻¹ᵁ C.baseOpen.1).ι).inv.app _ ≫
        (P.twist_affine s n).inv) ≫
    (Scheme.Modules.pullbackComp C.sourceIso.inv C.sourceIso.hom).hom.app _ ≫
    (Scheme.Modules.pullbackCongr C.sourceIso.inv_hom_id).hom.app _ ≫
    (Scheme.Modules.pullbackId _).hom.app _

/-- On each refinement the relative twist maps to the actual section Serre twist.
The two ingredients are the presentation's comparison and the absolute fraction map. -/
def chartTwistComparison (W : S.affineOpens) (i : ChartRefinement P W) (n : ℤ) :
    (Scheme.Modules.pullback (chartToSource P W i)).obj (P.twist n) ⟶
      sectionSerreTwist P i.baseOpen n :=
  let C := P.affineChart i.point
  let ψ := chartSectionMap P W i
  let f := projMapOnTarget ψ (projMapMap ψ) (chartSectionMap_domain P W i)
  (Scheme.Modules.pullbackComp f C.modelToSource).inv.app _ ≫
    (Scheme.Modules.pullback f).map (modelTwistComparison P i.point n) ≫
    projMapThetaOnTarget ψ _ _ (projMapMap ψ)
      ((ProjTwistPresentation.serre C.affineAlgebra.grading).presentationMap
        (ProjTwistAlgebra.canonical (sectionGrading P i.baseOpen.1)) ψ n)
      (chartSectionMap_domain P W i)
      (projMapDomainTopInclusion_comp_ι ψ (chartSectionMap_domain P W i))

/-- The refinement comparison with both endpoints pulled back from the requested section Proj. -/
def chartTwistDescent (W : S.affineOpens) (i : ChartRefinement P W) (n : ℤ) :
    (Scheme.Modules.pullback ((sectionCover P W).f i)).obj
        ((Scheme.Modules.pullback (sectionToSource P W)).obj (P.twist n)) ⟶
      (sectionSerreTwist P W n).restrict ((sectionCover P W).f i) :=
  let f := (sectionCover P W).f i
  letI := sectionTwistRestriction_isIso P W i.baseOpen i.le_base n
  (Scheme.Modules.pullbackComp f (sectionToSource P W)).hom.app _ ≫
    (Scheme.Modules.pullbackCongr (sectionToSource_chart P W i)).hom.app _ ≫
    chartTwistComparison P W i n ≫
    inv (sectionTwistRestriction P W i.baseOpen i.le_base n) ≫
    (Scheme.Modules.restrictFunctorIsoPullback f).inv.app _

/-! Glue morphisms using the sheaf's limit cone. There is no selected local chart,
no selected global morphism, and no new existence theorem supplying data. -/
namespace TwistGluing

variable {Z : Scheme.{u}} (𝒰 : Z.OpenCover) (M N : Z.Modules)
    (t : ∀ i, (Scheme.Modules.pullback (𝒰.f i)).obj M ⟶ N.restrict (𝒰.f i))

/-- The images on which a local section is evaluated. -/
def localOpen (U : Z.Opens) (i : 𝒰.I₀) : Z.Opens :=
  (𝒰.f i) ''ᵁ ((𝒰.f i) ⁻¹ᵁ U)

/-- The local additive section map is the adjoint of the prescribed local module map. -/
def localApp (U : Z.Opens) (i : 𝒰.I₀) :
    M.presheaf.obj (op U) ⟶ N.presheaf.obj (op (localOpen 𝒰 U i)) :=
  AddCommGrpCat.ofHom
    (((Scheme.Modules.restrictAppIso (𝒰.f i) N ((𝒰.f i) ⁻¹ᵁ U)).hom.hom).comp
      (((((Scheme.Modules.pullbackPushforwardAdjunction (𝒰.f i)).homEquiv _ _)
        (t i)).val.app (op U)).hom.toAddMonoidHom))

/-- These image opens cover exactly the original open. -/
theorem localOpen_iSup (U : Z.Opens) : ⨆ i, localOpen 𝒰 U i = U := by
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  · intro x hx
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    exact (le_iSup (localOpen 𝒰 U) i) ⟨y, hx, rfl⟩

variable (ht : ∀ (U : Z.Opens) (i j : 𝒰.I₀),
  localApp 𝒰 M N t U i ≫ N.presheaf.map (homOfLE
    (show localOpen 𝒰 U i ⊓ localOpen 𝒰 U j ≤ localOpen 𝒰 U i from inf_le_left)).op =
  localApp 𝒰 M N t U j ≫ N.presheaf.map (homOfLE
    (show localOpen 𝒰 U i ⊓ localOpen 𝒰 U j ≤ localOpen 𝒰 U j from inf_le_right)).op)

/-- Extend the local maps to the pairwise-intersection diagram. -/
def pairwiseApp (U : Z.Opens) : ∀ j,
    M.presheaf.obj (op U) ⟶
      ((Pairwise.diagram (localOpen 𝒰 U)).op ⋙ N.presheaf).obj j
  | ⟨.single i⟩ => localApp 𝒰 M N t U i
  | ⟨.pair i j⟩ => localApp 𝒰 M N t U i ≫
      N.presheaf.map (homOfLE (show localOpen 𝒰 U i ⊓ localOpen 𝒰 U j ≤
        localOpen 𝒰 U i from inf_le_left)).op

include ht in
/-- The intersection equality supplies precisely the cone's naturality. -/
theorem pairwiseApp_naturality (U : Z.Opens)
    {a b : (Pairwise 𝒰.I₀)ᵒᵖ} (f : a ⟶ b) :
    pairwiseApp 𝒰 M N t U a ≫
        ((Pairwise.diagram (localOpen 𝒰 U)).op ⋙ N.presheaf).map f =
      pairwiseApp 𝒰 M N t U b := by
  cases a with | op a =>
    cases b with | op b =>
      change pairwiseApp 𝒰 M N t U (op a) ≫
        N.presheaf.map ((Pairwise.diagram (localOpen 𝒰 U)).map f.unop).op =
          pairwiseApp 𝒰 M N t U (op b)
      generalize f.unop = g
      cases g with
      | id_single i =>
          change _ ≫ N.presheaf.map (𝟙 (op (localOpen 𝒰 U i))) = _
          erw [N.presheaf.map_id, CategoryTheory.Category.comp_id]
      | id_pair i j =>
          change _ ≫ N.presheaf.map (𝟙 (op (localOpen 𝒰 U i ⊓ localOpen 𝒰 U j))) = _
          erw [N.presheaf.map_id, CategoryTheory.Category.comp_id]
      | left i j => rfl
      | right i j => exact (ht U i j).symm

/-- The canonical sheaf limit glues the specified section maps. -/
def app (U : Z.Opens) : M.presheaf.obj (op U) ⟶ N.presheaf.obj (op U) :=
  letI := N.isSheaf.isSheafPreservesLimitPairwiseIntersections (U := localOpen 𝒰 U)
  (isLimitOfPreserves N.presheaf (Pairwise.coconeIsColimit (localOpen 𝒰 U)).op).lift
    { pt := M.presheaf.obj (op U)
      π := { app := pairwiseApp 𝒰 M N t U
             naturality := fun {_ _} f ↦ by
               change 𝟙 _ ≫ _ = _
               rw [Category.id_comp]
               exact (pairwiseApp_naturality 𝒰 M N t ht U f).symm } } ≫
    N.presheaf.map (eqToHom (localOpen_iSup 𝒰 U).symm).op

/-- Restricting the sheaf-limit lift recovers the prescribed local section map. -/
theorem app_restrict (U : Z.Opens) (i : 𝒰.I₀) :
    app 𝒰 M N t ht U ≫ N.presheaf.map
      (homOfLE ((𝒰.f i).image_preimage_le U)).op = localApp 𝒰 M N t U i := by
  letI := N.isSheaf.isSheafPreservesLimitPairwiseIntersections (U := localOpen 𝒰 U)
  simp only [app, Category.assoc, ← Functor.map_comp, ← op_comp]
  exact (isLimitOfPreserves N.presheaf
    (Pairwise.coconeIsColimit (localOpen 𝒰 U)).op).fac _ (op (.single i))

/-- The adjoint local section map is linear over the restricted scalar. -/
theorem localApp_smul (U : Z.Opens) (i : 𝒰.I₀) (r : Γ(Z, U)) (s : Γ(M, U)) :
    localApp 𝒰 M N t U i (r • s) =
      (show Γ(Z, localOpen 𝒰 U i) from
        Z.presheaf.map (homOfLE ((𝒰.f i).image_preimage_le U)).op r) •
          localApp 𝒰 M N t U i s := by
  let a := ((Scheme.Modules.pullbackPushforwardAdjunction (𝒰.f i)).homEquiv _ _) (t i)
  change (Scheme.Modules.restrictAppIso (𝒰.f i) N _).hom
      (a.app U (r • s)) = _
  rw [Scheme.Modules.Hom.app_smul]
  have h := Scheme.Modules.smul_restrictAppIso_hom_apply (𝒰.f i) N
    ((𝒰.f i) ⁻¹ᵁ U) ((𝒰.f i).app U r) (a.app U s)
  have hr := congrArg (fun k ↦ k r) ((𝒰.f i).app_appIso_inv U)
  exact h.trans (congrArg
    (fun z : Γ(Z, localOpen 𝒰 U i) ↦ z • localApp 𝒰 M N t U i s) hr)

/-- Naturality of the adjoint local section maps. -/
theorem localApp_naturality {U V : Z.Opensᵒᵖ} (f : U ⟶ V) (i : 𝒰.I₀) :
    M.presheaf.map f ≫ localApp 𝒰 M N t V.unop i =
      localApp 𝒰 M N t U.unop i ≫ N.presheaf.map
        (homOfLE ((𝒰.f i).image_mono ((𝒰.f i).preimage_mono (leOfHom f.unop)))).op := by
  let a := ((Scheme.Modules.pullbackPushforwardAdjunction (𝒰.f i)).homEquiv _ _) (t i)
  change M.presheaf.map f ≫ a.app V.unop ≫ _ = (a.app U.unop ≫ _) ≫ _
  rw [← Category.assoc]
  have h := congrArg (fun k ↦ (forget₂ _ AddCommGrpCat).map k) (a.val.naturality f)
  change M.presheaf.map f ≫ a.app V.unop = a.app U.unop ≫
    ((Scheme.Modules.pushforward (𝒰.f i)).obj (N.restrict (𝒰.f i))).presheaf.map f at h
  rw [h, Category.assoc]
  congr 1

/-- Local linearity and uniqueness of the sheaf gluing imply global linearity. -/
theorem app_smul (U : Z.Opens) (r : Γ(Z, U)) (s : Γ(M, U)) :
    app 𝒰 M N t ht U (r • s) = r • app 𝒰 M N t ht U s := by
  apply (show TopCat.Sheaf AddCommGrpCat Z from ⟨N.presheaf, N.isSheaf⟩).eq_of_locally_eq'
    (localOpen 𝒰 U) U (fun i ↦ homOfLE ((𝒰.f i).image_preimage_le U))
    (le_of_eq (localOpen_iSup 𝒰 U).symm)
  intro i
  have hi := congrArg (fun k ↦ k (r • s)) (app_restrict 𝒰 M N t ht U i)
  have hs := congrArg (fun k ↦ k s) (app_restrict 𝒰 M N t ht U i)
  simp only [ConcreteCategory.comp_apply] at hi hs
  calc
    _ = localApp 𝒰 M N t U i (r • s) := hi
    _ = (show Γ(Z, localOpen 𝒰 U i) from
        Z.presheaf.map (homOfLE ((𝒰.f i).image_preimage_le U)).op r) •
          localApp 𝒰 M N t U i s := localApp_smul 𝒰 M N t U i r s
    _ = _ := by
      rw [Scheme.Modules.map_smul]
      exact congrArg (fun z : Γ(N, localOpen 𝒰 U i) ↦
        (show Γ(Z, localOpen 𝒰 U i) from
          Z.presheaf.map (homOfLE ((𝒰.f i).image_preimage_le U)).op r) • z) hs.symm

/-- Restriction commutes with gluing because it commutes with every prescribed local map. -/
theorem app_naturality {U V : Z.Opensᵒᵖ} (f : U ⟶ V) :
    M.presheaf.map f ≫ app 𝒰 M N t ht V.unop =
      app 𝒰 M N t ht U.unop ≫ N.presheaf.map f := by
  ext s
  apply (show TopCat.Sheaf AddCommGrpCat Z from ⟨N.presheaf, N.isSheaf⟩).eq_of_locally_eq'
    (localOpen 𝒰 V.unop) V.unop (fun i ↦ homOfLE ((𝒰.f i).image_preimage_le V.unop))
    (le_of_eq (localOpen_iSup 𝒰 V.unop).symm)
  intro i
  have h := localApp_naturality 𝒰 M N t f i
  have h' : N.presheaf.map f ≫ N.presheaf.map
      (homOfLE ((𝒰.f i).image_preimage_le V.unop)).op =
    N.presheaf.map (homOfLE ((𝒰.f i).image_preimage_le U.unop)).op ≫
      N.presheaf.map (homOfLE ((𝒰.f i).image_mono
        ((𝒰.f i).preimage_mono (leOfHom f.unop)))).op := by
    simp only [← Functor.map_comp]
    congr 1
  have hh := calc
    (M.presheaf.map f ≫ app 𝒰 M N t ht V.unop) ≫
        N.presheaf.map (homOfLE ((𝒰.f i).image_preimage_le V.unop)).op =
      M.presheaf.map f ≫ localApp 𝒰 M N t V.unop i := by
        rw [Category.assoc, app_restrict]
    _ = (app 𝒰 M N t ht U.unop ≫ N.presheaf.map f) ≫
        N.presheaf.map (homOfLE ((𝒰.f i).image_preimage_le V.unop)).op := by
        rw [h, Category.assoc, h', ← Category.assoc, app_restrict]
  exact congrArg (fun k ↦ k s) hh

/-- Glue the prescribed local module morphisms by the target sheaf's limit property. -/
def hom : M ⟶ N :=
  ⟨PresheafOfModules.homMk
    { app := fun U ↦ app 𝒰 M N t ht U.unop
      naturality := fun {_ _} f ↦ app_naturality 𝒰 M N t ht f }
    (fun U r s ↦ app_smul 𝒰 M N t ht U.unop r s)⟩

/-- Pulling back the glued module map recovers the prescribed map on each chart. -/
theorem hom_local (i : 𝒰.I₀) :
    (Scheme.Modules.pullback (𝒰.f i)).map (hom 𝒰 M N t ht) ≫
      (Scheme.Modules.restrictFunctorIsoPullback (𝒰.f i)).inv.app N = t i := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝒰.f i)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  change hom 𝒰 M N t ht ≫
      (Scheme.Modules.pullbackPushforwardAdjunction (𝒰.f i)).homEquiv _ _
        (((Scheme.Modules.restrictAdjunction (𝒰.f i)).leftAdjointUniq
          (Scheme.Modules.pullbackPushforwardAdjunction (𝒰.f i))).inv.app N) = _
  rw [Adjunction.leftAdjointUniq_inv_app, Adjunction.homEquiv_leftAdjointUniq_hom_app]
  apply Scheme.Modules.hom_ext
  intro U
  exact app_restrict 𝒰 M N t ht U i

/-- Pullback along an open cover jointly detects equality of module morphisms. -/
theorem hom_ext (f g : M ⟶ N)
    (h : ∀ i, (Scheme.Modules.pullback (𝒰.f i)).map f =
      (Scheme.Modules.pullback (𝒰.f i)).map g) : f = g := by
  have hr (i : 𝒰.I₀) : (Scheme.Modules.restrictFunctor (𝒰.f i)).map f =
      (Scheme.Modules.restrictFunctor (𝒰.f i)).map g := by
    apply (cancel_mono ((Scheme.Modules.restrictFunctorIsoPullback (𝒰.f i)).hom.app N)).mp
    rw [(Scheme.Modules.restrictFunctorIsoPullback (𝒰.f i)).hom.naturality,
      (Scheme.Modules.restrictFunctorIsoPullback (𝒰.f i)).hom.naturality, h i]
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply (show TopCat.Sheaf AddCommGrpCat Z from ⟨N.presheaf, N.isSheaf⟩).eq_of_locally_eq'
    (localOpen 𝒰 U) U (fun i ↦ homOfLE ((𝒰.f i).image_preimage_le U))
    (le_of_eq (localOpen_iSup 𝒰 U).symm)
  intro i
  have hi := congrArg (fun k ↦ k.app ((𝒰.f i) ⁻¹ᵁ U)) (hr i)
  change f.app (localOpen 𝒰 U i) = g.app (localOpen 𝒰 U i) at hi
  have hf := f.mapPresheaf.naturality (homOfLE ((𝒰.f i).image_preimage_le U)).op
  have hg := g.mapPresheaf.naturality (homOfLE ((𝒰.f i).image_preimage_le U)).op
  exact (congrArg (fun k ↦ k s) hf).symm.trans
    ((congrArg (fun k ↦ k (M.presheaf.map
      (homOfLE ((𝒰.f i).image_preimage_le U)).op s)) hi).trans
        (congrArg (fun k ↦ k s) hg))

end TwistGluing

/-- The same fraction prescription on common refinements gives the overlap equality.
The presentation's section, unit and multiplication laws are the hypotheses used here. -/
theorem chartTwistDescent_compatible (W : S.affineOpens) (n : ℤ)
    (U : (NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1).Opens)
    (i j : ChartRefinement P W) :
    TwistGluing.localApp (sectionCover P W) _ _ (fun i ↦ chartTwistDescent P W i n) U i ≫
      (sectionSerreTwist P W n).presheaf.map (homOfLE
        (show TwistGluing.localOpen (sectionCover P W) U i ⊓
          TwistGluing.localOpen (sectionCover P W) U j ≤
          TwistGluing.localOpen (sectionCover P W) U i from inf_le_left)).op =
    TwistGluing.localApp (sectionCover P W) _ _ (fun i ↦ chartTwistDescent P W i n) U j ≫
      (sectionSerreTwist P W n).presheaf.map (homOfLE
        (show TwistGluing.localOpen (sectionCover P W) U i ⊓
          TwistGluing.localOpen (sectionCover P W) U j ≤
          TwistGluing.localOpen (sectionCover P W) U j from inf_le_right)).op := by
  sorry

/-- The specified comparison on an arbitrary affine base open, glued from all refinements. -/
def sectionTwistComparison (W : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (sectionToSource P W)).obj (P.twist n) ⟶
      sectionSerreTwist P W n :=
  TwistGluing.hom (sectionCover P W) _ _ (fun i ↦ chartTwistDescent P W i n)
    (chartTwistDescent_compatible P W n)

/-- D1: invertibility of the already specified chart-glued comparison. -/
theorem sectionTwistComparison_isIso (W : S.affineOpens) (n : ℤ) :
    IsIso (sectionTwistComparison P W n) := by
  sorry

/-- The unique inverse of the specified relative-to-Serre comparison. -/
def sectionTwistComparisonIso (W : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (sectionToSource P W)).obj (P.twist n) ≅
      sectionSerreTwist P W n :=
  letI := sectionTwistComparison_isIso P W n
  asIso (sectionTwistComparison P W n)


/-- The comparison explicitly over the relative restriction, with its canonical scheme comparison. -/
def relativeTwistComparisonIso (W : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (sectionComparison P W)).obj
        ((P.twist n).restrict (pX ⁻¹ᵁ W.1).ι) ≅ sectionSerreTwist P W n :=
  (Scheme.Modules.pullback (sectionComparison P W)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback (pX ⁻¹ᵁ W.1).ι).app _) ≪≫
    (Scheme.Modules.pullbackComp (sectionComparison P W) (pX ⁻¹ᵁ W.1).ι).app _ ≪≫
    (Scheme.Modules.pullbackCongr (sectionComparison_ι P W)).app _ ≪≫
    sectionTwistComparisonIso P W n

/-- Gluing retains the specified comparison on every refinement. -/
theorem sectionTwistComparison_chart (W : S.affineOpens) (i : ChartRefinement P W) (n : ℤ) :
    (Scheme.Modules.pullback ((sectionCover P W).f i)).map (sectionTwistComparison P W n) ≫
      (Scheme.Modules.restrictFunctorIsoPullback ((sectionCover P W).f i)).inv.app _ =
        chartTwistDescent P W i n :=
  TwistGluing.hom_local (sectionCover P W) _ _ (fun i ↦ chartTwistDescent P W i n)
    (chartTwistDescent_compatible P W n) i

/-- Identify the pullback of the relative target twist with the iterated absolute pullback. -/
def localTargetTwistIso (W : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (localTargetMap P Q φ W)).obj (P.twist n) ≅
      (Scheme.Modules.pullback (localDomainMap P Q φ W)).obj
        ((Scheme.Modules.pullback (sectionSchemeMap P Q φ W)).obj (sectionSerreTwist P W n)) :=
  let h := localDomainMap P Q φ W
  let f := sectionSchemeMap P Q φ W
  (Scheme.Modules.pullbackCongr (localTargetMap_eq P Q φ W)).app _ ≪≫
    (Scheme.Modules.pullbackComp h (f ≫ sectionToSource P W)).symm.app _ ≪≫
    (Scheme.Modules.pullback h).mapIso
      ((Scheme.Modules.pullbackComp f (sectionToSource P W)).symm.app _) ≪≫
    (Scheme.Modules.pullback h).mapIso
      ((Scheme.Modules.pullback f).mapIso (sectionTwistComparisonIso P W n))

/-- Identify the pullback of the relative source twist with the absolute domain restriction. -/
def localSourceTwistIso (W : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (localSourceInclusion P Q φ W)).obj (Q.twist n) ≅
      (Scheme.Modules.pullback (localDomainMap P Q φ W)).obj
        ((Scheme.Modules.pullback (sectionDomain P Q φ W).ι).obj (sectionSerreTwist Q W n)) :=
  let h := localDomainMap P Q φ W
  let j := (sectionDomain P Q φ W).ι
  (Scheme.Modules.pullbackCongr (localSourceInclusion_eq P Q φ W).symm).app _ ≪≫
    (Scheme.Modules.pullbackComp h (j ≫ sectionToSource Q W)).symm.app _ ≪≫
    (Scheme.Modules.pullback h).mapIso
      ((Scheme.Modules.pullbackComp j (sectionToSource Q W)).symm.app _) ≪≫
    (Scheme.Modules.pullback h).mapIso
      ((Scheme.Modules.pullback j).mapIso (sectionTwistComparisonIso Q W n))

/-- All integral relative twist maps on the local domain. Every transport is prescribed
by the presentation, the section comparison, or pullback functoriality. -/
def localTheta (W : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (localTargetMap P Q φ W)).obj (P.twist n) ⟶
      (Q.twist n).restrict (localSourceInclusion P Q φ W) :=
  (localTargetTwistIso P Q φ W n).hom ≫
    (Scheme.Modules.pullback (localDomainMap P Q φ W)).map (sectionTwistMap P Q φ W n) ≫
    (localSourceTwistIso P Q φ W n).inv ≫
    (Scheme.Modules.restrictFunctorIsoPullback (localSourceInclusion P Q φ W)).inv.app _

/-- The pullback version makes the unit and multiplication laws uniform in all degrees. -/
abbrev localThetaPullback (W : S.affineOpens) (n : ℤ) :=
  localTheta P Q φ W n ≫
    (Scheme.Modules.restrictFunctorIsoPullback (localSourceInclusion P Q φ W)).hom.app _

/-- Express the relative comparison in the specified absolute coordinates. -/
def localAbsoluteTheta (W : S.affineOpens) (n : ℤ) :=
  (localTargetTwistIso P Q φ W n).inv ≫ localThetaPullback P Q φ W n ≫
    (localSourceTwistIso P Q φ W n).hom

/-- Transport of the actual relative map recovers the absolute fraction-induced map. -/
theorem localTheta_transport (W : S.affineOpens) (n : ℤ) :
    localAbsoluteTheta P Q φ W n =
      (Scheme.Modules.pullback (localDomainMap P Q φ W)).map (sectionTwistMap P Q φ W n) := by
  simp [localAbsoluteTheta, localThetaPullback, localTheta, Category.assoc]

/-- Transport the local comparison to the image open in the original source. -/
def localThetaInSource (W : S.affineOpens) (n : ℤ) :
    (Scheme.Modules.pullback (localMapInSource P Q φ W)).obj (P.twist n) ⟶
      (Q.twist n).restrict (localDomainInSource P Q φ W).ι :=
  let e := (((pY ⁻¹ᵁ W.1).ι).isoImage (localDomain P Q φ W)).inv
  (Scheme.Modules.pullbackComp e (localTargetMap P Q φ W)).inv.app _ ≫
    (Scheme.Modules.pullback e).map (localThetaPullback P Q φ W n) ≫
    (Scheme.Modules.pullbackComp e (localSourceInclusion P Q φ W)).hom.app _ ≫
    (Scheme.Modules.pullbackCongr (localDomainInSource_ι P Q φ W)).hom.app _ ≫
    (Scheme.Modules.restrictFunctorIsoPullback (localDomainInSource P Q φ W).ι).inv.app _

/-- The full local triple, supported over the chosen affine open of the base.
It does not perform descent between different base opens. -/
def localTriple (W : S.affineOpens) : RelativeProjMap P Q φ where
  domain := localDomainInSource P Q φ W
  map := localMapInSource P Q φ W
  map_over_base := localMapInSource_over_base P Q φ W
  theta := localThetaInSource P Q φ W

/-- The original degree section is respected after transport to the relative twists. -/
theorem localTheta_degree (W : S.affineOpens) (n : ℕ) (x : Γ(P.algebra (n : ℤ), W.1)) :
    HEq
      (((localThetaPullback P Q φ W (n : ℤ)).val.app
          (op (localTargetMap P Q φ W ⁻¹ᵁ (pX ⁻¹ᵁ W.1)))).hom
        (((((Scheme.Modules.pullbackPushforwardAdjunction (localTargetMap P Q φ W)).unit.app
          (P.twist (n : ℤ))).val.app (op (pX ⁻¹ᵁ W.1))).hom)
            (((P.psi n).val.app (op W.1)).hom x)))
      (((((Scheme.Modules.pullbackPushforwardAdjunction (localSourceInclusion P Q φ W)).unit.app
          (Q.twist (n : ℤ))).val.app (op (pY ⁻¹ᵁ W.1))).hom)
            (((Q.psi n).val.app (op W.1)).hom
              (((φ.hom (n : ℤ)).val.app (op W.1)).hom x))) := by
  sorry

/-- The local relative comparison preserves the graded unit. -/
theorem localTheta_one (W : S.affineOpens)
    (U : ((localDomain P Q φ W).toScheme.Opens)ᵒᵖ) :
    ((localThetaPullback P Q φ W 0).val.app U).hom
        (Scheme.Modules.GradedAlgebra.pullbackOne (localTargetMap P Q φ W) P.twistAlgebra U) =
      Scheme.Modules.GradedAlgebra.pullbackOne (localSourceInclusion P Q φ W) Q.twistAlgebra U := by
  sorry

/-- The local relative comparisons preserve multiplication, including negative twists. -/
theorem localTheta_mul (W : S.affineOpens)
    (U : ((localDomain P Q φ W).toScheme.Opens)ᵒᵖ) (a b : ℤ)
    (x : Γ((Scheme.Modules.pullback (localTargetMap P Q φ W)).obj (P.twist a), U.unop))
    (y : Γ((Scheme.Modules.pullback (localTargetMap P Q φ W)).obj (P.twist b), U.unop)) :
    ((localThetaPullback P Q φ W (a + b)).val.app U).hom
        (Scheme.Modules.GradedAlgebra.pullbackMul (localTargetMap P Q φ W) P.twistAlgebra U a b x y) =
      Scheme.Modules.GradedAlgebra.pullbackMul (localSourceInclusion P Q φ W) Q.twistAlgebra U a b
        (((localThetaPullback P Q φ W a).val.app U).hom x)
        (((localThetaPullback P Q φ W b).val.app U).hom y) := by
  sorry


/-- The fraction-induced section on the absolute domain, with the canonical
restriction-to-pullback comparison. This is a forward construction on actual sections. -/
def sectionTwistImageSection (W : S.affineOpens) (n : ℤ)
    (U : (NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1).Opens)
    (s : Γ(sectionSerreTwist P W n, U)) :
    Γ((Scheme.Modules.pullback (sectionDomain P Q φ W).ι).obj (sectionSerreTwist Q W n),
      sectionSchemeMap P Q φ W ⁻¹ᵁ U) :=
  (((Scheme.Modules.restrictFunctorIsoPullback (sectionDomain P Q φ W).ι).hom.app
    (sectionSerreTwist Q W n)).val.app (op (sectionSchemeMap P Q φ W ⁻¹ᵁ U))).hom
    ((Scheme.Modules.restrictAppIso (sectionDomain P Q φ W).ι
      (sectionSerreTwist Q W n) (sectionSchemeMap P Q φ W ⁻¹ᵁ U)).inv.hom
        (SerrePresentationConstruction.Fractions.serreSectionMap
          (gradedSectionMap P Q φ W.1) n U s))

/-- The transported relative map computes on pullback-unit generators by the
same fraction section map. Together with linearity this specifies every local section.
The right side is the pullback of the actual pointwise numerator/denominator map,
not an independently supplied comparison. -/
theorem localTheta_fraction (W : S.affineOpens) (n : ℤ)
    (U : (NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1).Opens)
    (s : Γ(sectionSerreTwist P W n, U)) :
    HEq
      (((((Scheme.Modules.pullbackPushforwardAdjunction
          (localDomainMap P Q φ W ≫ sectionSchemeMap P Q φ W)).homEquiv _ _)
        ((Scheme.Modules.pullbackComp (localDomainMap P Q φ W)
          (sectionSchemeMap P Q φ W)).inv.app (sectionSerreTwist P W n) ≫
            localAbsoluteTheta P Q φ W n)).val.app (op U)).hom s)
      (((((Scheme.Modules.pullbackPushforwardAdjunction (localDomainMap P Q φ W)).unit.app
          ((Scheme.Modules.pullback (sectionDomain P Q φ W).ι).obj
            (sectionSerreTwist Q W n))).val.app
              (op (sectionSchemeMap P Q φ W ⁻¹ᵁ U))).hom
        (sectionTwistImageSection P Q φ W n U s))) := by
  sorry

set_option maxHeartbeats 800000 in
/-- The fraction section in `localTheta_fraction` sends a/t to φ(a)/φ(t).
This formula permits any representative of a homogeneous localized element and
makes no nonempty-chart or degree-one-generation assumption. -/
theorem sectionTwistImageSection_fraction (W : S.affineOpens) (n : ℤ)
    (U : (NatAffineOpenSectionProj.localProj (nonnegativeAlgebra P) W.1).Opens)
    (s : Γ(sectionSerreTwist P W n, U))
    (x : (sectionDomain P Q φ W).toScheme) (hx : sectionSchemeMap P Q φ W x ∈ U)
    (a : sectionRing P W.1)
    (t : (sectionSchemeMap P Q φ W x).asHomogeneousIdeal.toIdeal.primeCompl)
    (hs : (s.val ⟨sectionSchemeMap P Q φ W x, hx⟩).val = LocalizedModule.mk a t) :
    ((SerrePresentationConstruction.Fractions.serreSectionMap
        (gradedSectionMap P Q φ W.1) n U s).val
      ⟨(sectionDomain P Q φ W).ι x, ⟨x, hx, rfl⟩⟩).val =
      LocalizedModule.mk (sectionMap P Q φ W.1 a)
        ⟨sectionMap P Q φ W.1 (t : sectionRing P W.1),
          SerrePresentationConstruction.Fractions.target_maps_primeCompl
            (gradedSectionMap P Q φ W.1) x t⟩ := by
  change SerrePresentationConstruction.Fractions.ringFractionMap
    (gradedSectionMap P Q φ W.1) _ _
      (SerrePresentationConstruction.Fractions.target_maps_primeCompl
        (gradedSectionMap P Q φ W.1) x) _ = _
  exact (congrArg (SerrePresentationConstruction.Fractions.ringFractionMap
    (gradedSectionMap P Q φ W.1) _ _
      (SerrePresentationConstruction.Fractions.target_maps_primeCompl
        (gradedSectionMap P Q φ W.1) x)) hs).trans
    (SerrePresentationConstruction.Fractions.ringFractionMap_mk _ _ _ _ a t)

end AlgebraicGeometry.RelativeProjMap.AffineConstruction
