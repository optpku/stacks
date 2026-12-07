module

public import Mathlib.AlgebraicGeometry.Gluing
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Chart
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Overlap
import Mathlib.Tactic.CrossRefAttribute

/-!
# The standard gluing presentation of the projective line

This file packages the two standard coordinate charts as an open cover and uses Mathlib's
canonical `OpenCover.gluedCover` construction to recover the projective line.  It also exposes the
two chart-ring restriction maps to the common overlap.  Their distinguished coordinates map to
the two homogeneous-localization coordinates whose product is one, which is the formal transition
law corresponding to `x = y⁻¹`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLine

variable (R : Type u) [CommRing R]

/-- The two standard opens `D₊(X)` and `D₊(Y)`, indexed in that order. -/
@[stacks 01JE "standard projective-line indexed opens"]
def standardOpens : Fin 2 → (scheme R).Opens :=
  fun i ↦ (ProjectiveSpace.coordinateBasicOpen (R := R) 1 i : (scheme R).Opens)

/-- The zeroth member of the standard two-chart family is `D₊(X)`. -/
@[simp, stacks 01JE "standard projective-line X chart"]
theorem standardOpens_zero : standardOpens R 0 = chartX R := by
  rfl

/-- The first member of the standard two-chart family is `D₊(Y)`. -/
@[simp, stacks 01JE "standard projective-line Y chart"]
theorem standardOpens_one : standardOpens R 1 = chartY R := by
  rfl

/-- The standard two-chart family is an open cover of the projective line. -/
@[stacks 01JE "standard projective-line cover"]
theorem standardOpens_isOpenCover :
    TopologicalSpace.IsOpenCover (standardOpens R) := by
  change (⨆ i : Fin 2, Proj.basicOpen (grading R) (MvPolynomial.X i)) = ⊤
  apply Proj.iSup_basicOpen_eq_top'
  · intro i
    exact ⟨1, MvPolynomial.isHomogeneous_X R i⟩
  · apply top_unique
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C r =>
      exact (Algebra.adjoin (grading R 0)
        (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R))).algebraMap_mem
          (ProjectiveSpace.degreeZeroC R 1 r)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/- The scheme gluing construction requires its index universe to match the scheme universe. -/
/-- The standard two-chart family with the universe-lifted index used by `Scheme.GlueData`. -/
@[stacks 01JE "universe-lifted standard projective-line opens"]
def standardOpensLift : ULift.{u} (Fin 2) → (scheme R).Opens :=
  fun i ↦ standardOpens R i.down

/-- The universe-lifted standard family is still an open cover. -/
@[stacks 01JE "universe-lifted standard projective-line cover"]
theorem standardOpensLift_isOpenCover :
    TopologicalSpace.IsOpenCover (standardOpensLift R) := by
  simpa [TopologicalSpace.IsOpenCover, standardOpensLift] using standardOpens_isOpenCover R

/-- The standard two-chart cover of the projective line as a bundled scheme open cover. -/
@[stacks 01JE "standard projective-line open cover"]
def standardCover : (scheme R).OpenCover :=
  (scheme R).openCoverOfIsOpenCover (standardOpensLift R)
    (standardOpensLift_isOpenCover R)

/-- The canonical gluing datum associated with the two standard projective-line charts. -/
@[stacks 01JE "standard projective-line gluing datum"]
noncomputable abbrev glueData (R : Type u) [CommRing R] : Scheme.GlueData :=
  (standardCover R).gluedCover

/-- The canonical morphism from the scheme glued from the two standard charts to the projective
line. -/
@[stacks 01JE "standard projective-line gluing comparison"]
noncomputable abbrev fromGlued (R : Type u) [CommRing R] : (glueData R).glued ⟶ scheme R :=
  (standardCover R).fromGlued

/-- The concrete isomorphism from the canonically glued standard cover to the projective line. -/
@[stacks 01JE "standard projective-line gluing isomorphism"]
noncomputable abbrev gluedIso (R : Type u) [CommRing R] : (glueData R).glued ≅ scheme R :=
  asIso (fromGlued R)

/-- On each chart, the gluing comparison is the corresponding open immersion into the projective
line. -/
@[reassoc, stacks 01JE "standard projective-line gluing chart"]
theorem ι_fromGlued (i : ULift.{u} (Fin 2)) :
    (glueData R).ι i ≫ fromGlued R = (standardCover R).f i := by
  exact Scheme.Cover.ι_fromGlued (standardCover R) i

/-- The common overlap lies in the `X`-chart. -/
@[stacks 01JE "projective-line overlap in the X chart"]
theorem overlap_le_chartX : overlap R ≤ chartX R := by
  rw [overlap_eq_chart_inf]
  exact inf_le_left

/-- The common overlap lies in the `Y`-chart. -/
@[stacks 01JE "projective-line overlap in the Y chart"]
theorem overlap_le_chartY : overlap R ≤ chartY R := by
  rw [overlap_eq_chart_inf]
  exact inf_le_right

namespace XChart

/-- The restriction from the `X`-chart to the common overlap, retaining its natural algebra
homomorphism over the degree-zero homogeneous coordinate ring. -/
@[stacks 01JE "projective-line X-chart overlap restriction algebra map"]
noncomputable def toOverlapAlgHom :
    ring R →ₐ[grading R 0] Overlap.ring R :=
  HomogeneousLocalization.awayMapₐ (grading R)
    (f := x R) (g := y R) (x := x R * y R)
    (MvPolynomial.isHomogeneous_X R (1 : Fin 2)) rfl

/-- Restriction from the `X`-chart ring to the homogeneous-localization ring of the common
overlap. -/
@[stacks 01JE "projective-line X-chart overlap restriction"]
noncomputable abbrev toOverlap : ring R →+* Overlap.ring R :=
  (toOverlapAlgHom R).toRingHom

/-- The ring-hom presentation of the `X`-chart restriction is induced by its algebra-hom owner. -/
@[simp, stacks 01JE "projective-line X-chart restriction algebra-map bridge"]
theorem toOverlapAlgHom_toRingHom :
    (toOverlapAlgHom R).toRingHom = toOverlap R := rfl

/-- Restriction sends `Y / X` to the corresponding coordinate on the common overlap. -/
@[simp, stacks 01JE "X-chart coordinate on the overlap"]
theorem toOverlap_coordinate :
    toOverlap R (coordinate R) = Overlap.xChartCoordinate R := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers (x R * y R))
  simp [toOverlap, toOverlapAlgHom, coordinate, Overlap.xChartCoordinate,
    HomogeneousLocalization.awayMap_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul]
  ring

/-- The actual restriction of functions from the `X`-chart to the common overlap, expressed from
the canonical homogeneous-localization presentation of the chart ring. -/
@[stacks 01JE "X-chart sections restriction to the overlap"]
noncomputable def sectionsRestriction :
    CommRingCat.of (ring R) ⟶ Γ(scheme R, overlap R) :=
  sectionsComparison R ≫
    (scheme R).presheaf.map
      (homOfLE (ProjectiveSpectrum.basicOpen_mul_le_left
        (grading R) (x R) (y R))).op

/-- The sheaf-theoretic restriction from the `X`-chart agrees with homogeneous localization
followed by the common-overlap sections comparison. -/
@[stacks 01JE "X-chart overlap restriction comparison"]
theorem sectionsRestriction_eq :
    sectionsRestriction R =
      CommRingCat.ofHom (toOverlap R) ≫ Overlap.sectionsComparison R := by
  change
    Proj.awayToSection (grading R) (x R) ≫
        (Proj (grading R)).presheaf.map
          (homOfLE (ProjectiveSpectrum.basicOpen_mul_le_left
            (grading R) (x R) (y R))).op =
      CommRingCat.ofHom
          (HomogeneousLocalization.awayMap (grading R)
            (MvPolynomial.isHomogeneous_X R (1 : Fin 2)) rfl) ≫
        Proj.awayToSection (grading R) (x R * y R)
  exact (Proj.awayMap_awayToSection (𝒜 := grading R)
    (f := x R) (g := y R)
    (MvPolynomial.isHomogeneous_X R (1 : Fin 2)) (x := x R * y R) rfl).symm

/-- The restricted `X`-chart coordinate is the common-overlap coordinate `Y / X`. -/
@[simp, stacks 01JE "X-chart restricted coordinate"]
theorem sectionsRestriction_coordinate :
    (sectionsRestriction R).hom (coordinate R) =
      (Overlap.sectionsComparison R).hom (Overlap.xChartCoordinate R) := by
  rw [sectionsRestriction_eq]
  change (Overlap.sectionsComparison R).hom (toOverlap R (coordinate R)) = _
  rw [toOverlap_coordinate]

end XChart

namespace YChart

/-- The restriction from the `Y`-chart to the common overlap, retaining its natural algebra
homomorphism over the degree-zero homogeneous coordinate ring. -/
@[stacks 01JE "projective-line Y-chart overlap restriction algebra map"]
noncomputable def toOverlapAlgHom :
    ring R →ₐ[grading R 0] Overlap.ring R :=
  HomogeneousLocalization.awayMapₐ (grading R)
    (f := y R) (g := x R) (x := x R * y R)
    (MvPolynomial.isHomogeneous_X R (0 : Fin 2)) (mul_comm (x R) (y R))

/-- Restriction from the `Y`-chart ring to the homogeneous-localization ring of the common
overlap. -/
@[stacks 01JE "projective-line Y-chart overlap restriction"]
noncomputable abbrev toOverlap : ring R →+* Overlap.ring R :=
  (toOverlapAlgHom R).toRingHom

/-- The ring-hom presentation of the `Y`-chart restriction is induced by its algebra-hom owner. -/
@[simp, stacks 01JE "projective-line Y-chart restriction algebra-map bridge"]
theorem toOverlapAlgHom_toRingHom :
    (toOverlapAlgHom R).toRingHom = toOverlap R := rfl

/-- Restriction sends `X / Y` to the corresponding coordinate on the common overlap. -/
@[simp, stacks 01JE "Y-chart coordinate on the overlap"]
theorem toOverlap_coordinate :
    toOverlap R (coordinate R) = Overlap.yChartCoordinate R := by
  apply HomogeneousLocalization.val_injective (Submonoid.powers (x R * y R))
  simp [toOverlap, toOverlapAlgHom, coordinate, Overlap.yChartCoordinate,
    HomogeneousLocalization.awayMap_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [OneMemClass.coe_one, one_mul]
  ring

/-- The actual restriction of functions from the `Y`-chart to the common overlap, expressed from
the canonical homogeneous-localization presentation of the chart ring. -/
@[stacks 01JE "Y-chart sections restriction to the overlap"]
noncomputable def sectionsRestriction :
    CommRingCat.of (ring R) ⟶ Γ(scheme R, overlap R) :=
  sectionsComparison R ≫
    (scheme R).presheaf.map
      (homOfLE (ProjectiveSpectrum.basicOpen_mul_le_right
        (grading R) (x R) (y R))).op

/-- The sheaf-theoretic restriction from the `Y`-chart agrees with homogeneous localization
followed by the common-overlap sections comparison. -/
@[stacks 01JE "Y-chart overlap restriction comparison"]
theorem sectionsRestriction_eq :
    sectionsRestriction R =
      CommRingCat.ofHom (toOverlap R) ≫ Overlap.sectionsComparison R := by
  change
    Proj.awayToSection (grading R) (y R) ≫
        (Proj (grading R)).presheaf.map
          (homOfLE (ProjectiveSpectrum.basicOpen_mul_le_right
            (grading R) (x R) (y R))).op =
      CommRingCat.ofHom
          (HomogeneousLocalization.awayMap (grading R)
            (MvPolynomial.isHomogeneous_X R (0 : Fin 2))
            (mul_comm (x R) (y R))) ≫
        Proj.awayToSection (grading R) (x R * y R)
  exact (Proj.awayMap_awayToSection (𝒜 := grading R)
    (f := y R) (g := x R)
    (MvPolynomial.isHomogeneous_X R (0 : Fin 2))
    (x := x R * y R) (mul_comm (x R) (y R))).symm

/-- The restricted `Y`-chart coordinate is the common-overlap coordinate `X / Y`. -/
@[simp, stacks 01JE "Y-chart restricted coordinate"]
theorem sectionsRestriction_coordinate :
    (sectionsRestriction R).hom (coordinate R) =
      (Overlap.sectionsComparison R).hom (Overlap.yChartCoordinate R) := by
  rw [sectionsRestriction_eq]
  change (Overlap.sectionsComparison R).hom (toOverlap R (coordinate R)) = _
  rw [toOverlap_coordinate]

end YChart

/-- On the common overlap, the restrictions of the two affine chart coordinates multiply to one.
This is the coordinate-ring form of the transition law `x = y⁻¹`. -/
@[simp, stacks 01JE "projective-line chart transition by inversion"]
theorem restrictedCoordinates_mul :
    (XChart.sectionsRestriction R).hom (XChart.coordinate R) *
        (YChart.sectionsRestriction R).hom (YChart.coordinate R) = 1 := by
  rw [XChart.sectionsRestriction_coordinate, YChart.sectionsRestriction_coordinate,
    ← map_mul, Overlap.xChartCoordinate_mul_yChartCoordinate, map_one]


end AlgebraicGeometry.ProjectiveLine
