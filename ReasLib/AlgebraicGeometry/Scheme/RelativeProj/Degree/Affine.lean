module

public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineSectionRing
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedAlgebraSections
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineQuadruple

/-!
# Affine representability of fixed-degree relative projective functors

Over an affine base, the functor associated to fixed-degree relative projective quadruples is
represented by the corresponding fixed-degree open in the projective spectrum of the graded
global-section ring.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor

variable {S : Scheme.{u}}
variable (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf)
variable (d : ℕ)

/-- Forget scalars on the actual homogeneous summands, acting identically on sections. -/
def topSectionsForgetScalars [𝒜.IsCommutative] :
    RelativeProjAffineSectionRing.grading 𝒜 →+*ᵍ
      RingedSpace.GradedAlgebraSections.grading 𝒜 where
  toRingHom := RingHom.id _
  map_mem := fun h ↦ h

/-- Restore scalars on the same homogeneous summands. -/
def topSectionsRestoreScalars [𝒜.IsCommutative] :
    RingedSpace.GradedAlgebraSections.grading 𝒜 →+*ᵍ
      RelativeProjAffineSectionRing.grading 𝒜 where
  toRingHom := RingHom.id _
  map_mem := fun h ↦ h

/-- The identity on sections satisfies the irrelevant-ideal hypothesis for `Proj.map`. -/
theorem topSectionsForgetScalars_irrelevant [𝒜.IsCommutative] :
    HomogeneousIdeal.irrelevant (RingedSpace.GradedAlgebraSections.grading 𝒜) ≤
      (HomogeneousIdeal.irrelevant (RelativeProjAffineSectionRing.grading 𝒜)).map
        (topSectionsForgetScalars 𝒜) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn a ha
  exact Ideal.mem_map_of_mem (RingHom.id _)
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hn ha)

/-- The inverse identity on sections satisfies the same hypothesis. -/
theorem topSectionsRestoreScalars_irrelevant [𝒜.IsCommutative] :
    HomogeneousIdeal.irrelevant (RelativeProjAffineSectionRing.grading 𝒜) ≤
      (HomogeneousIdeal.irrelevant (RingedSpace.GradedAlgebraSections.grading 𝒜)).map
        (topSectionsRestoreScalars 𝒜) := by
  apply (HomogeneousIdeal.irrelevant_le _).mpr
  intro n hn a ha
  exact Ideal.mem_map_of_mem (RingHom.id _)
    (HomogeneousIdeal.mem_irrelevant_of_mem _ hn ha)

/-- Explicit maps in both directions compare the two gradings; no inverse is selected. -/
def topSectionsProjIso [𝒜.IsCommutative] :
    Proj (RelativeProjAffineSectionRing.grading 𝒜) ≅
      Proj (RingedSpace.GradedAlgebraSections.grading 𝒜) where
  hom := Proj.map (topSectionsRestoreScalars 𝒜) (topSectionsRestoreScalars_irrelevant 𝒜)
  inv := Proj.map (topSectionsForgetScalars 𝒜) (topSectionsForgetScalars_irrelevant 𝒜)
  hom_inv_id := by
    rw [← Proj.map_comp]
    exact Proj.map_id
  inv_hom_id := by
    rw [← Proj.map_comp]
    exact Proj.map_id

/-- The explicit comparison preserves the degree-open locus. -/
theorem topSectionsProjIso_preimage_degreeOpen [𝒜.IsCommutative] :
    (topSectionsProjIso 𝒜).hom ⁻¹ᵁ
      Proj.degreeOpen (RingedSpace.GradedAlgebraSections.grading 𝒜) d =
        Proj.degreeOpen (RelativeProjAffineSectionRing.grading 𝒜) d := by
  simp only [Proj.degreeOpen, Scheme.Hom.preimage_iSup, topSectionsProjIso,
    Proj.map_preimage_basicOpen]
  rfl

/-- The inverse comparison also preserves the actual degree-open locus. -/
theorem topSectionsProjIso_inv_preimage_degreeOpen [𝒜.IsCommutative] :
    (topSectionsProjIso 𝒜).inv ⁻¹ᵁ
      Proj.degreeOpen (RelativeProjAffineSectionRing.grading 𝒜) d =
        Proj.degreeOpen (RingedSpace.GradedAlgebraSections.grading 𝒜) d := by
  simp only [Proj.degreeOpen, Scheme.Hom.preimage_iSup, topSectionsProjIso,
    Proj.map_preimage_basicOpen]
  rfl

/-- Restrict both specified comparison maps; no inverse is extracted from an `IsIso` proof. -/
def topSectionsDegreeOpenIso [𝒜.IsCommutative] :
    (Proj.degreeOpen (RelativeProjAffineSectionRing.grading 𝒜) d).toScheme ≅
      (Proj.degreeOpen (RingedSpace.GradedAlgebraSections.grading 𝒜) d).toScheme where
  hom := (topSectionsProjIso 𝒜).hom.resLE _ _
    (topSectionsProjIso_preimage_degreeOpen 𝒜 d).ge
  inv := (topSectionsProjIso 𝒜).inv.resLE _ _
    (topSectionsProjIso_inv_preimage_degreeOpen 𝒜 d).ge
  hom_inv_id := by
    apply (cancel_mono (Proj.degreeOpen (RelativeProjAffineSectionRing.grading 𝒜) d).ι).mp
    simp
  inv_hom_id := by
    apply (cancel_mono (Proj.degreeOpen (RingedSpace.GradedAlgebraSections.grading 𝒜) d).ι).mp
    simp

section Classification

variable [𝒜.IsCommutative] [IsAffine S]
variable {d}
variable (F_d : Scheme.RelativeProjDegreeFunctor S 𝒜 d)
variable (hF : F_d.IsAssociatedToQuadruples)

/-- Classify the actual universal quadruple in the supplied functor. -/
def chartUniversalPoint : F_d.toFunctor.obj
    (op (RelativeProjAffineSectionRing.chart 𝒜 d)) :=
  hF.classify _ (RelativeProjAffineSectionRing.universalQuadruple 𝒜
    F_d.algebra_isQuasicoherent F_d.degree_pos)

/-- The inverse on points applies the fraction classifier to the specified representative. -/
def chartMorphismOfPoint {T : Scheme.{u}} (x : F_d.toFunctor.obj (op T)) :
    T ⟶ RelativeProjAffineSectionRing.chart 𝒜 d :=
  RelativeProjAffineSectionRing.classifyingMorphism 𝒜
    F_d.algebra_isQuasicoherent F_d.degree_pos (hF.quadrupleOf T x)

/-- The general universal point represents precisely the specified universal quadruple. -/
theorem chartUniversalPoint_associated :
    hF.associated _ (chartUniversalPoint 𝒜 F_d hF)
      (RelativeProjAffineSectionRing.universalQuadruple 𝒜
        F_d.algebra_isQuasicoherent F_d.degree_pos) :=
  hF.classify_spec _ _

/-- The inverse classifies the supplied representative, including all its homogeneous maps. -/
theorem chartMorphismOfPoint_spec {T : Scheme.{u}} (x : F_d.toFunctor.obj (op T)) :
    RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d (hF.quadrupleOf T x)
      (RelativeProjDegreeQuadruple.canonicalPullback (chartMorphismOfPoint 𝒜 F_d hF x)
        (RelativeProjAffineSectionRing.universalQuadruple 𝒜
          F_d.algebra_isQuasicoherent F_d.degree_pos)) :=
  RelativeProjAffineSectionRing.classifyingMorphism_spec 𝒜
    F_d.algebra_isQuasicoherent F_d.degree_pos (hF.quadrupleOf T x)

/-- Pulling back the classified universal family recovers the original point.
This requires comparison of the association's pullback with canonical module pullback. -/
theorem chartUniversalPoint_map_chartMorphismOfPoint {T : Scheme.{u}}
    (x : F_d.toFunctor.obj (op T)) :
    F_d.toFunctor.map (chartMorphismOfPoint 𝒜 F_d hF x).op
      (chartUniversalPoint 𝒜 F_d hF) = x := by
  let qx := hF.quadrupleOf T x
  let g := chartMorphismOfPoint 𝒜 F_d hF x
  let qpull := hF.pullbackQuadruple (RelativeProjAffineSectionRing.chart 𝒜 d) T g
    (RelativeProjAffineSectionRing.universalQuadruple 𝒜
      F_d.algebra_isQuasicoherent F_d.degree_pos)
  let qcan := RelativeProjDegreeQuadruple.canonicalPullback g
    (RelativeProjAffineSectionRing.universalQuadruple 𝒜
      F_d.algebra_isQuasicoherent F_d.degree_pos)
  have hx : hF.associated T x qx := hF.quadrupleOf_spec T x
  have hU : hF.associated (RelativeProjAffineSectionRing.chart 𝒜 d)
      (chartUniversalPoint 𝒜 F_d hF)
      (RelativeProjAffineSectionRing.universalQuadruple 𝒜
        F_d.algebra_isQuasicoherent F_d.degree_pos) :=
    chartUniversalPoint_associated 𝒜 F_d hF
  have hpull : hF.associated T
      (F_d.toFunctor.map g.op (chartUniversalPoint 𝒜 F_d hF)) qpull :=
    hF.associated_pullback _ _ _ _ _ hU
  have hcoh : RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d qpull qcan :=
    RelativeProjDegreeQuadruple.IsPullbackAlong.strictlyEquivalent
      (hF.pullback_spec _ _ _ _)
      (RelativeProjDegreeQuadruple.canonicalPullback_spec g
        (RelativeProjAffineSectionRing.universalQuadruple 𝒜
          F_d.algebra_isQuasicoherent F_d.degree_pos))
  have hp : hF.associated T
      (F_d.toFunctor.map g.op (chartUniversalPoint 𝒜 F_d hF)) qcan := by
    have heq := (hF.eq_iff T
      (F_d.toFunctor.map g.op (chartUniversalPoint 𝒜 F_d hF))
      (hF.classify T qcan) qpull qcan hpull (hF.classify_spec T qcan)).mpr hcoh
    exact heq ▸ hF.classify_spec T qcan
  have hstrict : RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d qx qcan := by
    simpa [qx, qcan, g] using
      (chartMorphismOfPoint_spec 𝒜 F_d hF x)
  exact ((hF.eq_iff T x
      (F_d.toFunctor.map g.op (chartUniversalPoint 𝒜 F_d hF)) qx qcan hx hp).mpr hstrict).symm

/-- Classifying any specified quadruple is pullback of the actual affine universal family
along its explicit fraction classifier. This is a rewriting of classification; it does not
assert that a supplied family of relative twist charts covers the full degree functor. -/
theorem classify_eq_map_chartUniversalPoint {T : Scheme.{u}}
    (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    hF.classify T q =
      F_d.toFunctor.map
        (RelativeProjAffineSectionRing.classifyingMorphism 𝒜
          F_d.algebra_isQuasicoherent F_d.degree_pos q).op
        (chartUniversalPoint 𝒜 F_d hF) := by
  have hstrict : RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d q
      (hF.quadrupleOf T (hF.classify T q)) :=
    (hF.eq_iff T _ _ _ _ (hF.classify_spec T q)
      (hF.quadrupleOf_spec T (hF.classify T q))).mp rfl
  rw [RelativeProjAffineSectionRing.classifyingMorphism_strictlyEquivalent
    𝒜 F_d.algebra_isQuasicoherent F_d.degree_pos hstrict]
  exact (chartUniversalPoint_map_chartMorphismOfPoint 𝒜 F_d hF (hF.classify T q)).symm

/-- The fraction classifier of a pulled-back universal family recovers its morphism. -/
theorem chartMorphismOfPoint_map_chartUniversalPoint {T : Scheme.{u}}
    (f : T ⟶ RelativeProjAffineSectionRing.chart 𝒜 d) :
    chartMorphismOfPoint 𝒜 F_d hF
      (F_d.toFunctor.map f.op (chartUniversalPoint 𝒜 F_d hF)) = f := by
  let p := F_d.toFunctor.map f.op (chartUniversalPoint 𝒜 F_d hF)
  let qx := hF.quadrupleOf T p
  let qpull := hF.pullbackQuadruple (RelativeProjAffineSectionRing.chart 𝒜 d) T f
    (RelativeProjAffineSectionRing.universalQuadruple 𝒜
      F_d.algebra_isQuasicoherent F_d.degree_pos)
  let qcan := RelativeProjDegreeQuadruple.canonicalPullback f
    (RelativeProjAffineSectionRing.universalQuadruple 𝒜
      F_d.algebra_isQuasicoherent F_d.degree_pos)
  have hpull : hF.associated T p qpull := by
    exact hF.associated_pullback _ _ _ _ _
      (chartUniversalPoint_associated 𝒜 F_d hF)
  have hcoh : RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d qpull qcan :=
    RelativeProjDegreeQuadruple.IsPullbackAlong.strictlyEquivalent
      (hF.pullback_spec _ _ _ _)
      (RelativeProjDegreeQuadruple.canonicalPullback_spec f
        (RelativeProjAffineSectionRing.universalQuadruple 𝒜
          F_d.algebra_isQuasicoherent F_d.degree_pos))
  have hp : hF.associated T p qcan := by
    have heq := (hF.eq_iff T p (hF.classify T qcan) qpull qcan hpull
      (hF.classify_spec T qcan)).mpr hcoh
    exact heq ▸ hF.classify_spec T qcan
  have hstrict : RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d qx qcan := by
    exact (hF.eq_iff T p p qx qcan (hF.quadrupleOf_spec T p) hp).mp rfl
  change RelativeProjAffineSectionRing.classifyingMorphism 𝒜
    F_d.algebra_isQuasicoherent F_d.degree_pos qx = f
  rw [RelativeProjAffineSectionRing.classifyingMorphism_strictlyEquivalent
    𝒜 F_d.algebra_isQuasicoherent F_d.degree_pos hstrict]
  exact RelativeProjAffineSectionRing.classifyingMorphism_canonicalPullback_universal
    𝒜 F_d.algebra_isQuasicoherent F_d.degree_pos f

/-- An explicit classification equivalence; both functions are specified before the laws. -/
def chartPointEquiv (T : Scheme.{u}) :
    (T ⟶ RelativeProjAffineSectionRing.chart 𝒜 d) ≃ F_d.toFunctor.obj (op T) where
  toFun f := F_d.toFunctor.map f.op (chartUniversalPoint 𝒜 F_d hF)
  invFun := chartMorphismOfPoint 𝒜 F_d hF
  left_inv := chartMorphismOfPoint_map_chartUniversalPoint 𝒜 F_d hF
  right_inv := chartUniversalPoint_map_chartMorphismOfPoint 𝒜 F_d hF

/-- The universal element on the section-submodule chart represents the general functor. -/
theorem chartUniversalPoint_isRepresentedBy :
    F_d.toFunctor.IsRepresentedBy (chartUniversalPoint 𝒜 F_d hF) :=
  ⟨(chartPointEquiv 𝒜 F_d hF _).bijective⟩

/-- Transport the classified family along the explicit comparison of the two gradings. -/
def topSectionsUniversalPoint : F_d.toFunctor.obj
    (op (Proj.degreeOpen (RingedSpace.GradedAlgebraSections.grading 𝒜) d).toScheme) :=
  F_d.toFunctor.map (topSectionsDegreeOpenIso 𝒜 d).inv.op
    (chartUniversalPoint 𝒜 F_d hF)

/-- The transported inverse is still the fraction classifier, followed by the comparison. -/
def topSectionsMorphismOfPoint {T : Scheme.{u}} (x : F_d.toFunctor.obj (op T)) :
    T ⟶ (Proj.degreeOpen (RingedSpace.GradedAlgebraSections.grading 𝒜) d).toScheme :=
  chartMorphismOfPoint 𝒜 F_d hF x ≫ (topSectionsDegreeOpenIso 𝒜 d).hom

/-- Evaluation of the transported family is evaluation after the specified inverse chart map. -/
theorem topSectionsUniversalPoint_map {T : Scheme.{u}}
    (f : T ⟶ (Proj.degreeOpen (RingedSpace.GradedAlgebraSections.grading 𝒜) d).toScheme) :
    F_d.toFunctor.map f.op (topSectionsUniversalPoint 𝒜 F_d hF) =
      F_d.toFunctor.map (f ≫ (topSectionsDegreeOpenIso 𝒜 d).inv).op
        (chartUniversalPoint 𝒜 F_d hF) :=
  (F_d.toFunctor.map_comp_apply (topSectionsDegreeOpenIso 𝒜 d).inv.op f.op
    (chartUniversalPoint 𝒜 F_d hF)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The transported bijection retains the explicitly constructed inverse function. -/
def topSectionsPointEquiv (T : Scheme.{u}) :
    (T ⟶ (Proj.degreeOpen (RingedSpace.GradedAlgebraSections.grading 𝒜) d).toScheme) ≃
      F_d.toFunctor.obj (op T) where
  toFun f := F_d.toFunctor.map f.op (topSectionsUniversalPoint 𝒜 F_d hF)
  invFun := topSectionsMorphismOfPoint 𝒜 F_d hF
  left_inv f := by
    change chartMorphismOfPoint 𝒜 F_d hF
      (F_d.toFunctor.map f.op (topSectionsUniversalPoint 𝒜 F_d hF)) ≫
        (topSectionsDegreeOpenIso 𝒜 d).hom = f
    rw [topSectionsUniversalPoint_map, chartMorphismOfPoint_map_chartUniversalPoint]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  right_inv x := by
    change F_d.toFunctor.map (topSectionsMorphismOfPoint 𝒜 F_d hF x).op
      (topSectionsUniversalPoint 𝒜 F_d hF) = x
    rw [topSectionsUniversalPoint_map]
    change F_d.toFunctor.map
      ((chartMorphismOfPoint 𝒜 F_d hF x ≫ (topSectionsDegreeOpenIso 𝒜 d).hom) ≫
        (topSectionsDegreeOpenIso 𝒜 d).inv).op (chartUniversalPoint 𝒜 F_d hF) = x
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact chartUniversalPoint_map_chartMorphismOfPoint 𝒜 F_d hF x

/-- Representability uses the explicit transported classification bijection. -/
theorem topSectionsUniversalPoint_isRepresentedBy :
    F_d.toFunctor.IsRepresentedBy (topSectionsUniversalPoint 𝒜 F_d hF) :=
  ⟨(topSectionsPointEquiv 𝒜 F_d hF _).bijective⟩

end Classification

/-- An affine fixed-degree relative projective functor associated to quadruples is represented
by the degree-`d` open of the projective spectrum of its graded global sections. -/
theorem isRepresentedByTopSectionsDegreeOpen
    [𝒜.IsCommutative] [IsAffine S]
    (F_d : Scheme.RelativeProjDegreeFunctor S 𝒜 d)
    (associatedToQuadruples : F_d.IsAssociatedToQuadruples) :
    ∃ x : F_d.toFunctor.obj
        (op (Proj.degreeOpen (RingedSpace.GradedAlgebraSections.grading 𝒜) d).toScheme),
      F_d.toFunctor.IsRepresentedBy x :=
  ⟨topSectionsUniversalPoint 𝒜 F_d associatedToQuadruples,
    topSectionsUniversalPoint_isRepresentedBy 𝒜 F_d associatedToQuadruples⟩

end AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor
