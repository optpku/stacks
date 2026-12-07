module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
import Mathlib.Tactic.CrossRefAttribute

/-!
# The affine complement of one in the projective line

This file owns the non-coordinate chart `D₊(Y - X)`, its explicit affine-line presentation, and
its relation to the standard points `0`, `∞`, and `1`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLine

section CommRing

variable (R : Type u) [CommRing R]

/-- The affine open `D₊(Y - X)` on the projective line. -/
@[stacks 01JE "standard affine complement of one"]
abbrev awayOne : (scheme R).Opens :=
  ProjectiveSpace.basicOpen (R := R) 1 (y R - x R)

/-- The linear form `Y - X` has degree one in the standard grading. -/
@[stacks 01JE "complement-of-one linear form degree"]
theorem y_sub_x_mem_grading_one : y R - x R ∈ grading R 1 := by
  exact sub_mem (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
    (MvPolynomial.isHomogeneous_X R (0 : Fin 2))

namespace AwayOne

/-- The degree-zero homogeneous localization defining `D₊(Y - X)`. -/
@[stacks 01JE "complement-of-one section ring"]
abbrev ring := HomogeneousLocalization.Away (grading R) (y R - x R)

/-- The ordinary localization of the homogeneous coordinate ring away from `Y - X`. -/
@[stacks 01JE "complement-of-one ordinary localization"]
abbrev localization := Localization.Away (y R - x R)

/-- The canonical map from the degree-zero homogeneous localization to the ordinary
localization. -/
@[stacks 01JE "complement-of-one localization comparison"]
abbrev toLocalization : ring R →+* localization R :=
  algebraMap (ring R) (localization R)

/-- The coefficient map into the degree-zero localization away from `Y - X`. -/
@[stacks 01JE "complement-of-one coefficient map"]
abbrev coefficientMap : R →+* ring R :=
  (HomogeneousLocalization.fromZeroRingHom
      (grading R) (Submonoid.powers (y R - x R))).comp
    (algebraMap R (grading R 0))

/-- The polynomial coordinate on the affine-line model of `D₊(Y - X)`. -/
@[stacks 01JE "complement-of-one affine coordinate"]
abbrev affineCoordinate : MvPolynomial (ULift.{u} (Fin 1)) R :=
  MvPolynomial.X (ULift.up (0 : Fin 1))

/-- Dehomogenization along `Y - X`, determined by `X ↦ s` and `Y ↦ s + 1`. -/
@[stacks 01JE "complement-of-one dehomogenization"]
noncomputable def dehomogenize :
    MvPolynomial (Fin 2) R →+* MvPolynomial (ULift.{u} (Fin 1)) R :=
  MvPolynomial.eval₂Hom (algebraMap R (MvPolynomial (ULift.{u} (Fin 1)) R)) fun i ↦
    if i = (0 : Fin 2) then affineCoordinate R else affineCoordinate R + 1

/-- Dehomogenization sends `X` to the affine coordinate `s`. -/
@[simp, stacks 01JE "complement-of-one dehomogenization on X"]
theorem dehomogenize_x : dehomogenize R (x R) = affineCoordinate R := by
  simp [dehomogenize, x, ProjectiveLine.coordinate, ProjectiveSpace.coordinate]

/-- Dehomogenization sends `Y` to `s + 1`. -/
@[simp, stacks 01JE "complement-of-one dehomogenization on Y"]
theorem dehomogenize_y : dehomogenize R (y R) = affineCoordinate R + 1 := by
  simp [dehomogenize, y, ProjectiveLine.coordinate, ProjectiveSpace.coordinate]

/-- The distinguished linear form `Y - X` becomes `1` under dehomogenization. -/
@[simp, stacks 01JE "complement-of-one dehomogenization denominator"]
theorem dehomogenize_linearForm : dehomogenize R (y R - x R) = 1 := by
  simp

/-- The distinguished linear form `Y - X` becomes a unit under dehomogenization. -/
@[stacks 01JE "complement-of-one dehomogenization unit"]
theorem dehomogenize_linearForm_isUnit :
    IsUnit (dehomogenize R (y R - x R)) := by
  rw [dehomogenize_linearForm]
  exact isUnit_one

/-- The affine coordinate `s = X / (Y - X)` in the degree-zero homogeneous localization. -/
@[stacks 01JE "complement-of-one localized coordinate"]
noncomputable def coordinate : ring R :=
  HomogeneousLocalization.Away.isLocalizationElem
    (sub_mem
      (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
      (MvPolynomial.isHomogeneous_X R (0 : Fin 2)))
    (MvPolynomial.isHomogeneous_X R (0 : Fin 2))

/-- The polynomial map sending the affine variable to `X / (Y - X)`. -/
@[stacks 01JE "complement-of-one chart homomorphism"]
noncomputable def chartHom : MvPolynomial (ULift.{u} (Fin 1)) R →+* ring R :=
  MvPolynomial.eval₂Hom (coefficientMap R) fun _ ↦ coordinate R

/-- The chart map sends its polynomial variable to `X / (Y - X)`. -/
@[simp, stacks 01JE "complement-of-one chart coordinate"]
theorem chartHom_X (i : ULift.{u} (Fin 1)) :
    chartHom R (MvPolynomial.X i) = coordinate R := by
  simp [chartHom]

/-- The explicit dehomogenization map from the chart ring of `D₊(Y - X)` to its affine
polynomial coordinates. -/
@[stacks 01JE "affine complement of one dehomogenization"]
noncomputable def dehomogenization :
    ring R →+* MvPolynomial (ULift.{u} (Fin 1)) R :=
  (Localization.awayLift (dehomogenize R) (y R - x R)
      (dehomogenize_linearForm_isUnit R)).comp (toLocalization R)

/-- Dehomogenization after substitution of the affine coordinate is the identity. -/
@[stacks 01JE "complement-of-one dehomogenization left inverse"]
theorem dehomogenization_comp_chartHom :
    (dehomogenization R).comp (chartHom R) =
      RingHom.id (MvPolynomial (ULift.{u} (Fin 1)) R) := by
  have hl (a : MvPolynomial (Fin 2) R) (m : ℕ) :
      Localization.awayLift (dehomogenize R) (y R - x R)
          (dehomogenize_linearForm_isUnit R)
          (Localization.mk a ⟨(y R - x R) ^ m, m, rfl⟩) =
        dehomogenize R a := by
    simpa using Localization.awayLift_mk (dehomogenize R)
      (y R - x R) a 1 (by simp) m
  have hl0 (a : MvPolynomial (Fin 2) R) :
      Localization.awayLift (dehomogenize R) (y R - x R)
        (dehomogenize_linearForm_isUnit R) (Localization.mk a ⟨1, 0, by simp⟩) =
          dehomogenize R a := by
    simpa only [pow_zero] using hl a 0
  have hl1 (a : MvPolynomial (Fin 2) R) :
      Localization.awayLift (dehomogenize R) (y R - x R)
        (dehomogenize_linearForm_isUnit R)
        (Localization.mk a ⟨y R - x R, 1, by simp⟩) =
          dehomogenize R a := by
    simpa only [pow_one] using hl a 1
  apply MvPolynomial.ringHom_ext
  · intro r
    suffices h : Localization.awayLift (dehomogenize R) (y R - x R)
        (dehomogenize_linearForm_isUnit R)
        (Localization.mk (MvPolynomial.C r) ⟨1, 0, by simp⟩) = MvPolynomial.C r by
      simpa [chartHom, coefficientMap, dehomogenization,
        toLocalization, HomogeneousLocalization.fromZeroRingHom,
        HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_mk] using h
    rw [hl0]
    simp [dehomogenize]
  · intro j
    suffices h : Localization.awayLift (dehomogenize R) (y R - x R)
        (dehomogenize_linearForm_isUnit R)
        (Localization.mk (x R) ⟨y R - x R, 1, by simp⟩) = MvPolynomial.X j by
      simpa [chartHom, coordinate, dehomogenization, toLocalization,
        HomogeneousLocalization.Away.isLocalizationElem,
        HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk] using h
    rw [hl1, dehomogenize_x]
    exact congrArg MvPolynomial.X (Subsingleton.elim _ _)

/-- Substitution of the affine coordinate after dehomogenization is the identity. -/
@[stacks 01JE "complement-of-one dehomogenization right inverse"]
theorem chartHom_comp_dehomogenization :
    (chartHom R).comp (dehomogenization R) = RingHom.id (ring R) := by
  classical
  let l := algebraMap (MvPolynomial (Fin 2) R) (localization R)
  let u : localization R := Localization.mk 1 ⟨y R - x R, 1, by simp⟩
  let H := ((toLocalization R).comp (chartHom R)).comp (dehomogenize R)
  have hC (r : R) : H (MvPolynomial.C r) = l (MvPolynomial.C r) := by
    simp [H, dehomogenize, chartHom, coefficientMap, toLocalization,
      HomogeneousLocalization.fromZeroRingHom, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.val_mk, l, ← Localization.mk_one_eq_algebraMap]
    rfl
  have hc : toLocalization R (coordinate R) = l (x R) * u := by
    simp [coordinate, toLocalization, HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
      l, u, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  have hu : l (y R - x R) * u = 1 := by
    simp [l, u, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul]
  have hX (j : Fin 2) : H (MvPolynomial.X j) = l (MvPolynomial.X j) * u := by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · change H (x R) = l (x R) * u
      simpa [H] using hc
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change H (y R) = l (y R) * u
      calc
        H (y R) = l (x R) * u + 1 := by
          simp only [H, RingHom.comp_apply, dehomogenize_y, map_add, map_one,
            affineCoordinate, chartHom_X, hc]
        _ = l (y R) * u := by
          rw [← hu, map_sub, sub_mul]
          ring
  have hp (m : ℕ) (p : MvPolynomial (Fin 2) R) (hm : p.IsHomogeneous m) :
      H p = l p * u ^ m := by
    conv_lhs => rw [← p.support_sum_monomial_coeff]
    rw [map_sum]
    conv_rhs => rw [← p.support_sum_monomial_coeff, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s hs
    have hd : s.degree = m := by
      rw [Finsupp.degree_eq_weight_one]
      exact hm (MvPolynomial.mem_support_iff.mp hs)
    simp only [MvPolynomial.monomial_eq, map_mul, hC, map_finsuppProd, map_pow, hX,
      mul_pow, Finsupp.prod_mul, ← mul_assoc]
    congr 1
    change (∏ j ∈ s.support, u ^ s j) = u ^ m
    rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hd]
  apply RingHom.ext
  intro z
  obtain ⟨m, p, hm, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (grading R)
    (y_sub_x_mem_grading_one R) z
  apply HomogeneousLocalization.val_injective (Submonoid.powers (y R - x R))
  change ((toLocalization R).comp (chartHom R))
    (Localization.awayLift (dehomogenize R) (y R - x R)
    (dehomogenize_linearForm_isUnit R)
    (Localization.mk p ⟨(y R - x R) ^ m, m, rfl⟩)) = _
  rw [show Localization.awayLift (dehomogenize R) (y R - x R)
      (dehomogenize_linearForm_isUnit R)
      (Localization.mk p ⟨(y R - x R) ^ m, m, rfl⟩) = dehomogenize R p by
    simpa using Localization.awayLift_mk (dehomogenize R)
      (y R - x R) p 1 (by simp) m]
  change H p = _
  rw [hp m p (by simpa using hm)]
  simp [l, u, ← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul,
    HomogeneousLocalization.Away.val_mk]
  rfl

/-- The explicit ring equivalence identifying the chart ring of `D₊(Y - X)` with an affine
polynomial ring. -/
@[stacks 01JE "affine complement of one chart ring equivalence"]
noncomputable def ringEquiv :
    ring R ≃+* MvPolynomial (ULift.{u} (Fin 1)) R :=
  RingEquiv.ofRingHom (dehomogenization R) (chartHom R)
    (dehomogenization_comp_chartHom R) (chartHom_comp_dehomogenization R)

/-- The forward homomorphism of the explicit chart-ring equivalence is dehomogenization. -/
@[simp, stacks 01JE "complement-of-one ring equivalence forward map"]
theorem ringEquiv_toRingHom :
    (ringEquiv R).toRingHom = dehomogenization R := rfl

/-- The inverse homomorphism of the explicit chart-ring equivalence substitutes the affine
coordinate by `X / (Y - X)`. -/
@[simp, stacks 01JE "complement-of-one ring equivalence inverse map"]
theorem ringEquiv_symm_toRingHom :
    (ringEquiv R).symm.toRingHom = chartHom R := rfl

/-- The inverse homomorphism of the explicit chart-ring equivalence, viewed in `CommRingCat`. -/
@[stacks 01JE "affine complement of one chart ring comparison"]
noncomputable abbrev ringComparison :
    CommRingCat.of (MvPolynomial (ULift.{u} (Fin 1)) R) ⟶ CommRingCat.of (ring R) :=
  (ringEquiv R).toCommRingCatIso.inv

/-- The chart-ring comparison is substitution of the affine coordinate by
`X / (Y - X)`. -/
@[simp, stacks 01JE "complement-of-one ring comparison map"]
theorem ringComparison_hom : (ringComparison R).hom = chartHom R := rfl

/-- The canonical homogeneous-localization identification of the section ring on
`D₊(Y - X)`. -/
@[stacks 01JE "affine complement of one localized sections"]
noncomputable def ringSectionsIso :
    CommRingCat.of (ring R) ≅ Γ(scheme R, awayOne R) :=
  Proj.basicOpenIsoAway (grading R) (y R - x R)
    (sub_mem
      (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
      (MvPolynomial.isHomogeneous_X R (0 : Fin 2)))
    Nat.zero_lt_one

/-- The forward map of the homogeneous-localization section-ring identification. -/
@[stacks 01JE "affine complement of one localized sections comparison"]
noncomputable abbrev ringSectionsComparison :
    CommRingCat.of (ring R) ⟶ Γ(scheme R, awayOne R) :=
  (ringSectionsIso R).hom

/-- The canonical localized comparison agrees with Mathlib's `Proj.awayToSection` map. -/
@[simp, stacks 01JE "affine complement localized sections comparison readout"]
theorem ringSectionsComparison_eq_awayToSection :
    ringSectionsComparison R = Proj.awayToSection (grading R) (y R - x R) := by
  exact Proj.basicOpenIsoAway_hom (grading R) (y R - x R)
    (y_sub_x_mem_grading_one R) Nat.zero_lt_one

/-- The canonical isomorphism from the affine polynomial ring to global sections on
`D₊(Y - X)`. -/
@[stacks 01JE "affine complement of one sections isomorphism"]
noncomputable def sectionsIso :
    CommRingCat.of (MvPolynomial (ULift.{u} (Fin 1)) R) ≅ Γ(scheme R, awayOne R) :=
  (ringEquiv R).toCommRingCatIso.symm ≪≫
    ringSectionsIso R

/-- The affine coordinate `s` as an actual section on `D₊(Y - X) = P¹ \ {1}`. -/
@[stacks 01JE "coordinate section on the complement of one"]
noncomputable def coordinateSection : Γ(scheme R, awayOne R) :=
  (sectionsIso R).hom (affineCoordinate R)

/-- The homogeneous-localization coordinate `X / (Y - X)` is the distinguished affine
coordinate section. -/
@[simp, stacks 01JE "complement-of-one localized coordinate section"]
theorem ringSectionsComparison_coordinate :
    (ringSectionsComparison R).hom (coordinate R) = coordinateSection R := by
  change (ringSectionsComparison R).hom (coordinate R) =
    (ringSectionsComparison R).hom (chartHom R (affineCoordinate R))
  rw [affineCoordinate, chartHom_X]

/-- Under the polynomial presentation of the section ring on `D₊(Y - X)`, the distinguished
section is the polynomial coordinate. -/
@[simp, stacks 01JE "complement-of-one polynomial coordinate section"]
theorem sectionsIso_affineCoordinate :
    (sectionsIso R).hom (affineCoordinate R) = coordinateSection R := rfl

/-- The forward map of the canonical affine-polynomial sections isomorphism. -/
@[stacks 01JE "affine complement of one sections comparison"]
noncomputable abbrev sectionsComparison :
    CommRingCat.of (MvPolynomial (ULift.{u} (Fin 1)) R) ⟶ Γ(scheme R, awayOne R) :=
  (sectionsIso R).hom

/-- The canonical affine-polynomial comparison is the composition of the polynomial
ring-equivalence comparison with the localized section comparison. -/
@[simp, stacks 01JE "affine complement sections comparison readout"]
theorem sectionsComparison_eq_comp :
    sectionsComparison R =
      (ringEquiv R).toCommRingCatIso.symm.hom ≫ ringSectionsComparison R := rfl

/-- The concrete identification of `D₊(Y - X)` with the affine-line model. -/
@[stacks 01JE "affine complement of one isomorphism"]
noncomputable def iso : (awayOne R).toScheme ≅ affineLine R :=
  Proj.basicOpenIsoSpec (grading R) (y R - x R)
      (sub_mem
        (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
        (MvPolynomial.isHomogeneous_X R (0 : Fin 2)))
      Nat.zero_lt_one ≪≫
    (Scheme.Spec.mapIso ((ringEquiv R).toCommRingCatIso.op)).symm ≪≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of R)).symm

/-- The forward morphism of the concrete `D₊(Y - X)` affine-line isomorphism. -/
@[stacks 01JE "affine complement of one comparison"]
noncomputable abbrev affineLineComparison : (awayOne R).toScheme ⟶ affineLine R :=
  (iso R).hom

/-- The affine-line comparison for `D₊(Y - X)` respects the structure maps to `Spec(R)`. -/
@[stacks 01JE "complement-of-one affine comparison over base"]
theorem affineLineComparison_toSpec :
    affineLineComparison R ≫ (affineLine R ↘ Spec (CommRingCat.of R)) =
      (awayOne R).ι ≫ toSpec R := by
  apply (cancel_epi (Proj.basicOpenIsoSpec (grading R) (y R - x R)
    (y_sub_x_mem_grading_one R) Nat.zero_lt_one).inv).mp
  simp only [affineLineComparison, iso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Category.assoc, Iso.inv_hom_id_assoc]
  erw [AffineSpace.SpecIso_inv_over (n := ULift.{u} (Fin 1)) (CommRingCat.of R)]
  erw [← Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  simp only [toSpec, ProjectiveSpace.toSpec, Proj.awayι_toSpecZero_assoc]
  simp only [Iso.symm_hom, Functor.mapIso_inv,
    Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op, ← Spec.map_comp]
  erw [← Spec.map_comp]
  congr 1
  ext r : 2
  change chartHom R (MvPolynomial.C r) = _
  simp [chartHom, coefficientMap]
  congr 1

end AwayOne

/-- The open `D₊(Y - X)` is affine. -/
@[stacks 01JE "complement-of-one affineness"]
theorem awayOne_isAffineOpen : IsAffineOpen (awayOne R) := by
  exact Proj.isAffineOpen_basicOpen (grading R) (y R - x R)
    (y_sub_x_mem_grading_one R) Nat.zero_lt_one

/-- The affine open `D₊(Y - X)` bundled with its affineness. -/
@[stacks 01JE "affine complement of one in the projective line"]
noncomputable def awayOneAffine : (scheme R).affineOpens :=
  ⟨awayOne R,
    Proj.isAffineOpen_basicOpen (grading R) (y R - x R)
      (sub_mem
        (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
        (MvPolynomial.isHomogeneous_X R (0 : Fin 2)))
      Nat.zero_lt_one⟩

end CommRing

section Field

variable (k : Type u) [Field k]

private theorem awayOne_constant_spec (a : Γ(Spec (CommRingCat.of k), ⊤)) :
    AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of k)))
        (fun _ : ULift.{u} (Fin 1) ↦ a) ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom =
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ (Scheme.ΓSpecIso (CommRingCat.of k)).hom a))) := by
  apply (cancel_mono (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply AffineSpace.hom_ext
  · simp only [AffineSpace.homOfVector_over,
      Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    symm
    rw [Spec.map_eq_id]
    ext r : 2
    simp
  · intro j
    rw [AffineSpace.homOfVector_appTop_coord,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    change a = (Scheme.ΓSpecIso (CommRingCat.of k)).inv
      ((MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ (Scheme.ΓSpecIso (CommRingCat.of k)).hom a)) (MvPolynomial.X j))
    simp

private theorem awayOne_chart_spec (i : Fin 2) :
    (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).hom ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom =
    (Proj.basicOpenIsoSpec (grading k) (ProjectiveLine.coordinate k i)
      (MvPolynomial.isHomogeneous_X k i) Nat.zero_lt_one).hom ≫
      Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.affineChartHom (R := k) 1 i Equiv.ulift.symm)) := by
  simp only [ProjectiveSpace.CoordinateChart.iso, ProjectiveSpace.CoordinateChart.isoWith,
    Iso.trans_hom, Iso.symm_hom, Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  rfl

private theorem awayOne_chartX_linearForm (q : (chartX k).toScheme) :
    AwayOne.affineCoordinate k - 1 ∈
      (((chartXIso k).hom ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom).base q).asIdeal ↔
      y k - x k ∈ q.1.asHomogeneousIdeal := by
  rw [show (chartXIso k).hom ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom = _ from awayOne_chart_spec k 0]
  let t : HomogeneousLocalization.NumDenSameDeg (grading k) (Submonoid.powers (x k)) :=
    ⟨1, ⟨y k - x k, y_sub_x_mem_grading_one k⟩,
      ⟨x k, MvPolynomial.isHomogeneous_X k (0 : Fin 2)⟩, ⟨1, by simp⟩⟩
  have ht : ProjectiveSpace.affineChartHom (R := k) 1 0 Equiv.ulift.symm
      (AwayOne.affineCoordinate k - 1) = HomogeneousLocalization.mk t := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers (x k))
    simpa [ProjectiveSpace.affineChartHom, ProjectiveSpace.coordinateRatio,
      HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.val_sub, HomogeneousLocalization.val_one,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk,
      AwayOne.affineCoordinate, t] using
      (map_sub (Localization.mkAddMonoidHom
        (⟨x k, 1, by simp⟩ : Submonoid.powers (x k))) (y k) (x k)).symm
  change ProjectiveSpace.affineChartHom (R := k) 1 0 Equiv.ulift.symm
    (AwayOne.affineCoordinate k - 1) ∈
      ((Proj.basicOpenIsoSpec (grading k) (x k)
        (MvPolynomial.isHomogeneous_X k (0 : Fin 2)) Nat.zero_lt_one).hom.base q).asIdeal ↔ _
  rw [ht]
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (grading k) q t

private theorem awayOne_chartY_linearForm (q : (chartY k).toScheme) :
    1 - AwayOne.affineCoordinate k ∈
      (((chartYIso k).hom ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom).base q).asIdeal ↔
      y k - x k ∈ q.1.asHomogeneousIdeal := by
  rw [show (chartYIso k).hom ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom = _ from awayOne_chart_spec k 1]
  let t : HomogeneousLocalization.NumDenSameDeg (grading k) (Submonoid.powers (y k)) :=
    ⟨1, ⟨y k - x k, y_sub_x_mem_grading_one k⟩,
      ⟨y k, MvPolynomial.isHomogeneous_X k (1 : Fin 2)⟩, ⟨1, by simp⟩⟩
  have ht : ProjectiveSpace.affineChartHom (R := k) 1 1 Equiv.ulift.symm
      (1 - AwayOne.affineCoordinate k) = HomogeneousLocalization.mk t := by
    apply HomogeneousLocalization.val_injective (Submonoid.powers (y k))
    simpa [ProjectiveSpace.affineChartHom, ProjectiveSpace.coordinateRatio,
      HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.val_sub, HomogeneousLocalization.val_one,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk,
      AwayOne.affineCoordinate, t] using
      (map_sub (Localization.mkAddMonoidHom
        (⟨y k, 1, by simp⟩ : Submonoid.powers (y k))) (y k) (x k)).symm
  change ProjectiveSpace.affineChartHom (R := k) 1 1 Equiv.ulift.symm
    (1 - AwayOne.affineCoordinate k) ∈
      ((Proj.basicOpenIsoSpec (grading k) (y k)
        (MvPolynomial.isHomogeneous_X k (1 : Fin 2)) Nat.zero_lt_one).hom.base q).asIdeal ↔ _
  rw [ht]
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply (grading k) q t

private theorem awayOne_eval_one_ker_le (P : Ideal (MvPolynomial (ULift.{u} (Fin 1)) k))
    (h : AwayOne.affineCoordinate k - 1 ∈ P) :
    RingHom.ker (MvPolynomial.eval₂Hom (RingHom.id k)
      (fun _ : ULift.{u} (Fin 1) ↦ 1)) ≤ P := by
  let e := MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : ULift.{u} (Fin 1) ↦ 1)
  let f := Ideal.Quotient.mk P
  have he : f = (f.comp MvPolynomial.C).comp e := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [e]
    · intro i
      have hi : i = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      have hh : f (AwayOne.affineCoordinate k - 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h
      simpa [e, f, AwayOne.affineCoordinate, sub_eq_zero] using hh
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f p = 0
  rw [he]
  change f (MvPolynomial.C (e p)) = 0
  rw [show e p = 0 from hp]
  simp

private theorem awayOne_constant_chart_point (i : Fin 2)
    (a : Γ(Spec (CommRingCat.of k), ⊤)) :
    (((ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).hom ≫
      (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom).base
      ((AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of k)))
          (fun _ : ULift.{u} (Fin 1) ↦ a) ≫
        (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).inv).base
        (IsLocalRing.closedPoint k))) =
    (Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ (Scheme.ΓSpecIso (CommRingCat.of k)).hom a)))).base
        (IsLocalRing.closedPoint k) := by
  have hm : (AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of k)))
        (fun _ : ULift.{u} (Fin 1) ↦ a) ≫
      (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).inv) ≫
      ((ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).hom ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ (Scheme.ΓSpecIso (CommRingCat.of k)).hom a))) := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, awayOne_constant_spec]
  exact congrArg (fun f : Spec (CommRingCat.of k) ⟶
    Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin 1)) k)) ↦
      f.base (IsLocalRing.closedPoint k)) hm

private theorem awayOne_onePoint_linearForm :
    y k - x k ∈ (onePoint k).asHomogeneousIdeal := by
  let q : (chartX k).toScheme :=
    (affineLineOne k ≫ (chartXIso k).inv).base (IsLocalRing.closedPoint k)
  change y k - x k ∈ q.1.asHomogeneousIdeal
  rw [← awayOne_chartX_linearForm k q]
  change AwayOne.affineCoordinate k - 1 ∈
    (((chartXIso k).hom ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom).base
      ((affineLineOne k ≫ (chartXIso k).inv).base (IsLocalRing.closedPoint k))).asIdeal
  erw [awayOne_constant_chart_point k 0 1]
  change (MvPolynomial.eval₂Hom (RingHom.id k)
      (fun _ : ULift.{u} (Fin 1) ↦ (Scheme.ΓSpecIso (CommRingCat.of k)).hom 1))
    (AwayOne.affineCoordinate k - 1) ∈ (IsLocalRing.closedPoint k).asIdeal
  simp [AwayOne.affineCoordinate]

private theorem awayOne_linearForm_eq_one (p : scheme k)
    (h : y k - x k ∈ p.asHomogeneousIdeal) : p = onePoint k := by
  have hx : p ∈ chartX k := by
    have hcover : p ∈ chartX k ∨ p ∈ chartY k := by
      change p ∈ chartX k ⊔ chartY k
      rw [charts_cover]
      trivial
    rcases hcover with hx | hy
    · exact hx
    · by_contra hx
      change ¬ x k ∉ p.asHomogeneousIdeal at hx
      have hxm : x k ∈ p.asHomogeneousIdeal := not_not.mp hx
      exact hy (by simpa using p.asHomogeneousIdeal.add_mem h hxm)
  let q : (chartX k).toScheme := ⟨p, hx⟩
  let e := (chartXIso k) ≪≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k))
  let z : PrimeSpectrum (MvPolynomial (ULift.{u} (Fin 1)) k) := e.hom.base q
  let ev := MvPolynomial.eval₂Hom (RingHom.id k) (fun _ : ULift.{u} (Fin 1) ↦ 1)
  have hs : AwayOne.affineCoordinate k - 1 ∈ z.asIdeal :=
    (awayOne_chartX_linearForm k q).mpr h
  have hm : (RingHom.ker ev).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev (fun a ↦ ⟨MvPolynomial.C a, by simp [ev]⟩)
  have hideal : z.asIdeal = RingHom.ker ev :=
    (hm.eq_of_le z.isPrime.ne_top (awayOne_eval_one_ker_le k z.asIdeal hs)).symm
  have hclosed : (IsLocalRing.closedPoint k).asIdeal = ⊥ := by
    rcases Ideal.eq_bot_or_top (IsLocalRing.closedPoint k).asIdeal with h | h
    · exact h
    · exact False.elim ((IsLocalRing.closedPoint k).isPrime.ne_top h)
  have hz : z = (Spec.map (CommRingCat.ofHom ev)).base (IsLocalRing.closedPoint k) := by
    apply PrimeSpectrum.ext
    change z.asIdeal = Ideal.comap ev (IsLocalRing.closedPoint k).asIdeal
    rw [hclosed]
    exact hideal
  have hq : q = (affineLineOne k ≫ (chartXIso k).inv).base (IsLocalRing.closedPoint k) := by
    apply e.hom.isOpenEmbedding.injective
    have hc := awayOne_constant_chart_point k 0 1
    simp only [map_one] at hc
    change e.hom.base ((affineLineOne k ≫ (chartXIso k).inv).base
      (IsLocalRing.closedPoint k)) =
      (Spec.map (CommRingCat.ofHom ev)).base (IsLocalRing.closedPoint k) at hc
    exact hz.trans hc.symm
  exact congrArg Subtype.val hq

/-- The affine open `D₊(Y - X)` is the complement of any point satisfying the canonical
`[1 : 1]` specification. -/
@[stacks 01JE "complement-of-one point specification"]
theorem IsOnePoint.awayOne_eq_compl {p : scheme k} (hp : IsOnePoint k p) :
    (awayOne k : Set (scheme k)) = ({p} : Set (scheme k))ᶜ := by
  rw [(isOnePoint_iff_eq k p).mp hp]
  ext q
  change y k - x k ∉ q.asHomogeneousIdeal ↔ q ≠ onePoint k
  apply not_congr
  constructor
  · exact awayOne_linearForm_eq_one k q
  · rintro rfl
    exact awayOne_onePoint_linearForm k

/-- A point satisfying the canonical `[1 : 1]` specification does not belong to its affine
complement. -/
@[stacks 01JE "one point outside complement-of-one"]
theorem IsOnePoint.not_mem_awayOne {p : scheme k} (hp : IsOnePoint k p) :
    p ∉ awayOne k := by
  rw [← SetLike.mem_coe, hp.awayOne_eq_compl k]
  simp

/-- A point satisfying the canonical `[1 : 0]` specification belongs to `D₊(Y - X)`. -/
@[stacks 01JE "zero point in complement-of-one"]
theorem IsZeroPoint.mem_awayOne {p : scheme k} (hp : IsZeroPoint k p) :
    p ∈ awayOne k := by
  rw [(isZeroPoint_iff_eq k p).mp hp]
  let q : (chartX k).toScheme :=
    (affineLineZero k ≫ (chartXIso k).inv).base (IsLocalRing.closedPoint k)
  change y k - x k ∉ q.1.asHomogeneousIdeal
  rw [← awayOne_chartX_linearForm k q]
  change AwayOne.affineCoordinate k - 1 ∉
    (((chartXIso k).hom ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom).base
      ((affineLineZero k ≫ (chartXIso k).inv).base (IsLocalRing.closedPoint k))).asIdeal
  erw [awayOne_constant_chart_point k 0 0]
  change (MvPolynomial.eval₂Hom (RingHom.id k)
      (fun _ : ULift.{u} (Fin 1) ↦ (Scheme.ΓSpecIso (CommRingCat.of k)).hom 0))
    (AwayOne.affineCoordinate k - 1) ∉ (IsLocalRing.closedPoint k).asIdeal
  simpa [AwayOne.affineCoordinate] using (IsLocalRing.closedPoint k).isPrime.one_notMem

/-- A point satisfying the canonical `[0 : 1]` specification belongs to `D₊(Y - X)`. -/
@[stacks 01JE "infinity point in complement-of-one"]
theorem IsInfinityPoint.mem_awayOne {p : scheme k} (hp : IsInfinityPoint k p) :
    p ∈ awayOne k := by
  rw [(isInfinityPoint_iff_eq k p).mp hp]
  let q : (chartY k).toScheme :=
    (affineLineZero k ≫ (chartYIso k).inv).base (IsLocalRing.closedPoint k)
  change y k - x k ∉ q.1.asHomogeneousIdeal
  rw [← awayOne_chartY_linearForm k q]
  change 1 - AwayOne.affineCoordinate k ∉
    (((chartYIso k).hom ≫ (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (.of k)).hom).base
      ((affineLineZero k ≫ (chartYIso k).inv).base (IsLocalRing.closedPoint k))).asIdeal
  erw [awayOne_constant_chart_point k 1 0]
  change (MvPolynomial.eval₂Hom (RingHom.id k)
      (fun _ : ULift.{u} (Fin 1) ↦ (Scheme.ΓSpecIso (CommRingCat.of k)).hom 0))
    (1 - AwayOne.affineCoordinate k) ∉ (IsLocalRing.closedPoint k).asIdeal
  simpa [AwayOne.affineCoordinate] using (IsLocalRing.closedPoint k).isPrime.one_notMem

/-- The affine open `D₊(Y - X)` is the complement of the canonical point `1 = [1 : 1]`. -/
@[stacks 01JE "affine complement of one"]
theorem awayOne_eq_compl_onePoint :
    (awayOne k : Set (scheme k)) = ({onePoint k} : Set (scheme k))ᶜ := by
  exact (onePoint_isOnePoint k).awayOne_eq_compl k

/-- The canonical point `1 = [1 : 1]` does not belong to `D₊(Y - X)`. -/
@[stacks 01JE "one point outside its affine complement"]
theorem onePoint_not_mem_awayOne : onePoint k ∉ awayOne k := by
  exact (onePoint_isOnePoint k).not_mem_awayOne k

/-- The canonical point `0 = [1 : 0]` belongs to `D₊(Y - X)`. -/
@[stacks 01JE "zero point in affine complement of one"]
theorem zeroPoint_mem_awayOne : zeroPoint k ∈ awayOne k := by
  exact (zeroPoint_isZeroPoint k).mem_awayOne k

/-- The canonical point `∞ = [0 : 1]` belongs to `D₊(Y - X)`. -/
@[stacks 01JE "infinity point in affine complement of one"]
theorem infinityPoint_mem_awayOne : infinityPoint k ∈ awayOne k := by
  exact (infinityPoint_isInfinityPoint k).mem_awayOne k

end Field
end AlgebraicGeometry.ProjectiveLine
