module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.AffineChart
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Actual charts of a coordinate-center blowup

For any coefficient ring `R`, the chart at `yᵢ` has polynomial coordinates
`yᵢ, tⱼ = yⱼ/yᵢ` (`j ≠ i`).  In Remark 37.17.2 take the coefficient ring
to be `MvPolynomial (Fin m) R`.  All maps below use the supplied blowup's
Rees presentation through `affineChartι`; no chart isomorphism is an input.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Blowup.CoordinateCenter.Charts

set_option backward.isDefEq.respectTransparency false

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The ambient polynomial ring, with the center coordinates as outer variables. -/
abbrev Base := MvPolynomial (Fin n) R

/-- The ambient affine scheme. -/
abbrev ambient : Scheme := Spec (.of (Base R n))

/-- The coordinate ideal sheaf on the actual ambient spectrum. -/
abbrev center : (ambient R n).IdealSheafData :=
  Scheme.idealSheafDataOfIdealOnSpec (MvPolynomial.idealOfVars (Fin n) R)

/-- The whole ambient scheme, regarded as an affine open. -/
def baseOpen : (ambient R n).affineOpens :=
  ⟨⊤, isAffineOpen_top _⟩

/-- Canonical identification of polynomials with sections of their spectrum. -/
def toSections : Base R n →+* Γ(ambient R n, ⊤) :=
  (Scheme.ΓSpecIso (.of (Base R n))).inv.hom

/-- Each coordinate defines a section of the center ideal. -/
theorem coordinate_mem (i : Fin n) :
    toSections R n (MvPolynomial.X i) ∈ (center R n).ideal (baseOpen R n) := by
  have htop : (center R n).ideal (baseOpen R n) =
      (MvPolynomial.idealOfVars (Fin n) R).comap
        (Scheme.ΓSpecIso (.of (Base R n))).hom.hom := by
    simp [center, Scheme.idealSheafDataOfIdealOnSpec, baseOpen]
  rw [htop]
  change (Scheme.ΓSpecIso (.of (Base R n))).hom
    ((Scheme.ΓSpecIso (.of (Base R n))).inv (MvPolynomial.X i)) ∈
      MvPolynomial.idealOfVars (Fin n) R
  simp only [Iso.inv_hom_id_apply]
  exact Ideal.subset_span (Set.mem_range_self i)

/-- The specified coordinate as an element of the actual ideal of sections. -/
def coordinate (i : Fin n) : (center R n).ideal (baseOpen R n) :=
  ⟨toSections R n (MvPolynomial.X i), coordinate_mem R n i⟩

/-- The actual homogeneous-localization chart used by `affineChartι`. -/
abbrev Actual (i : Fin n) :=
  affineBlowupChart ((center R n).ideal (baseOpen R n)) (coordinate R n i)

/-- Polynomial coordinates: `none` is `yᵢ`, and `some j` is `yⱼ/yᵢ`. -/
abbrev Model (i : Fin n) := MvPolynomial (Option {j : Fin n // j ≠ i}) R

/-- The exceptional parameter in the model. -/
def parameter (i : Fin n) : Model R n i := MvPolynomial.X none

/-- Ratios, including the convention `yᵢ/yᵢ = 1`. -/
def ratio (i j : Fin n) : Model R n i :=
  if h : j = i then 1 else MvPolynomial.X (some ⟨j, h⟩)

/-- Pullback of ambient polynomials: `yⱼ ↦ yᵢ tⱼ`. -/
def baseMap (i : Fin n) : Base R n →+* Model R n i :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j ↦ parameter R n i * ratio R n i j)

/-- Coefficients in the actual chart, transported through `ΓSpecIso`. -/
def scalarMap (i : Fin n) : Base R n →+* Actual R n i :=
  (AffineBlowupChart.algebraMap _ (coordinate R n i)).comp (toSections R n)

/-- Evaluation in the actual chart, sending each ratio variable to its homogeneous fraction. -/
def modelMap (i : Fin n) : Model R n i →+* Actual R n i :=
  MvPolynomial.eval₂Hom ((scalarMap R n i).comp MvPolynomial.C)
    (fun v ↦ match v with
      | none => scalarMap R n i (MvPolynomial.X i)
      | some j => AffineBlowupChart.basicFraction _ (coordinate R n i) (coordinate R n j.1))

/-- Evaluation of the exceptional parameter. -/
@[simp] theorem modelMap_parameter (i : Fin n) :
    modelMap R n i (parameter R n i) = scalarMap R n i (MvPolynomial.X i) := by
  simp [modelMap, parameter]

/-- Evaluation of every ratio coordinate. -/
@[simp] theorem modelMap_ratio_variable (i : Fin n) (j : {j : Fin n // j ≠ i}) :
    modelMap R n i (MvPolynomial.X (some j)) =
      AffineBlowupChart.basicFraction _ (coordinate R n i) (coordinate R n j.1) := by
  simp [modelMap]

/-- Ambient coefficients act through the displayed coordinate substitution. -/
theorem modelMap_baseMap (i : Fin n) :
    (modelMap R n i).comp (baseMap R n i) = scalarMap R n i := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [baseMap, modelMap]
  · intro j
    by_cases h : j = i
    · subst j
      simp [baseMap, ratio, parameter, modelMap]
    · simp only [RingHom.comp_apply, baseMap, MvPolynomial.eval₂Hom_X', map_mul]
      rw [modelMap_parameter]
      simp only [ratio, dif_neg h, modelMap_ratio_variable]
      change AffineBlowupChart.algebraMap _ (coordinate R n i) (coordinate R n i).1 *
        AffineBlowupChart.basicFraction _ (coordinate R n i) (coordinate R n j) = _
      rw [mul_comm, AffineBlowupChart.basicFraction_mul_parameter]
      rfl

/-- Monomial dehomogenization: cancel the denominator's degree from the total
outer-variable degree and put all remaining degree in the exceptional parameter. -/
def dehomogenize (i : Fin n) (d : ℕ) (p : Base R n) : Model R n i :=
  (AddMonoidAlgebra.coeff p).sum fun e r ↦
    MvPolynomial.C r * parameter R n i ^ (e.sum (fun _ k ↦ k) - d) *
      ∏ j : {j : Fin n // j ≠ i}, ratio R n i j.1 ^ e j.1

/-- Explicit inverse on a homogeneous fraction representative, after converting
its coefficient section back to an ambient polynomial. -/
def inverseRepresentative (i : Fin n)
    (p : HomogeneousLocalization.NumDenSameDeg
      (ReesAlgebra.Grading.grade ((center R n).ideal (baseOpen R n)))
      (Submonoid.powers (ReesAlgebra.Grading.degreeOne _ (coordinate R n i)))) :
    Model R n i :=
  dehomogenize R n i p.deg
    ((Scheme.ΓSpecIso (.of (Base R n))).hom.hom (p.num.val.val.coeff p.deg))

/-- Monomial dehomogenization is independent of the homogeneous fraction representative. -/
theorem inverseRepresentative_eq_of_rel (i : Fin n)
    (p q : HomogeneousLocalization.NumDenSameDeg
      (ReesAlgebra.Grading.grade ((center R n).ideal (baseOpen R n)))
      (Submonoid.powers (ReesAlgebra.Grading.degreeOne _ (coordinate R n i))))
    (h : HomogeneousLocalization.NumDenSameDeg.embedding _ _ p =
      HomogeneousLocalization.NumDenSameDeg.embedding _ _ q) :
    inverseRepresentative R n i p = inverseRepresentative R n i q := sorry

/-- The inverse is a quotient lift of the displayed formula, with no selected preimages. -/
def modelInverse (i : Fin n) : Actual R n i → Model R n i :=
  Quotient.lift (inverseRepresentative R n i) (inverseRepresentative_eq_of_rel R n i)

/-- The inverse computes on each homogeneous fraction by monomial dehomogenization. -/
@[simp] theorem modelInverse_mk (i : Fin n)
    (p : HomogeneousLocalization.NumDenSameDeg
      (ReesAlgebra.Grading.grade ((center R n).ideal (baseOpen R n)))
      (Submonoid.powers (ReesAlgebra.Grading.degreeOne _ (coordinate R n i)))) :
    modelInverse R n i (HomogeneousLocalization.mk p) = inverseRepresentative R n i p := rfl

/-- Dehomogenization after evaluation fixes every model polynomial. -/
theorem modelInverse_modelMap (i : Fin n) (p : Model R n i) :
    modelInverse R n i (modelMap R n i p) = p := sorry

/-- Evaluation after dehomogenization fixes every actual chart element. -/
theorem modelMap_modelInverse (i : Fin n) (p : Actual R n i) :
    modelMap R n i (modelInverse R n i p) = p := sorry

/-- Actual chart identification, with an explicit inverse rather than a chosen bijection. -/
def modelEquiv (i : Fin n) : Model R n i ≃+* Actual R n i :=
  { modelMap R n i with
    invFun := modelInverse R n i
    left_inv := modelInverse_modelMap R n i
    right_inv := modelMap_modelInverse R n i }

/-- The equivalence's forward map is the specified coordinate evaluation. -/
@[simp] theorem modelEquiv_apply (i : Fin n) (p : Model R n i) :
    modelEquiv R n i p = modelMap R n i p := rfl

/-- The inverse equivalence is the explicit dehomogenization formula. -/
@[simp] theorem modelEquiv_symm_apply (i : Fin n) (p : Actual R n i) :
    (modelEquiv R n i).symm p = modelInverse R n i p := rfl

/-- The model identifies with the spectrum of the actual `A[I/yᵢ]` ring. -/
def modelSpecIso (i : Fin n) :
    Spec (.of (Model R n i)) ≅ Spec (.of (Actual R n i)) :=
  (Scheme.Spec.mapIso (modelEquiv R n i).toCommRingCatIso.op).symm

variable (π : Blowup (ambient R n) (center R n))

/-- The model chart map into the given blowup uses its specified Rees presentation. -/
def chartι (i : Fin n) : Spec (.of (Model R n i)) ⟶ π.scheme :=
  (modelSpecIso R n i).hom ≫ π.affineChartι (baseOpen R n) (coordinate R n i)

instance chartι_isOpenImmersion (i : Fin n) : IsOpenImmersion (chartι R n π i) := by
  dsimp only [chartι]
  infer_instance

/-- The actual open represented by the polynomial model. -/
def chartOpen (i : Fin n) : π.scheme.Opens := (chartι R n π i).opensRange

/-- The polynomial chart has exactly the range of the existing affine-chart immersion. -/
theorem chartOpen_eq_affineChartOpen (i : Fin n) :
    chartOpen R n π i = π.affineChartOpen (baseOpen R n) (coordinate R n i) := by
  have hsurj : Function.Surjective
      ((modelSpecIso R n i).hom : Spec (.of (Model R n i)) → Spec (.of (Actual R n i))) :=
    (modelSpecIso R n i).hom.homeomorph.surjective
  apply TopologicalSpace.Opens.ext
  change Set.range ((π.affineChartι (baseOpen R n) (coordinate R n i)) ∘
    (modelSpecIso R n i).hom) =
      Set.range (π.affineChartι (baseOpen R n) (coordinate R n i))
  exact hsurj.range_comp _

/-- The structure morphism in polynomial coordinates, with its coordinate substitution explicit. -/
theorem chartι_over (i : Fin n) :
    chartι R n π i ≫ π.hom = Spec.map (CommRingCat.ofHom (baseMap R n i)) := by
  have hscalar : (modelEquiv R n i).symm.toRingHom.comp (scalarMap R n i) =
      baseMap R n i := by
    apply RingHom.ext
    intro p
    change modelInverse R n i (scalarMap R n i p) = baseMap R n i p
    rw [← RingHom.congr_fun (modelMap_baseMap R n i) p]
    exact modelInverse_modelMap R n i _
  change Spec.map (CommRingCat.ofHom (modelEquiv R n i).symm.toRingHom) ≫
    (π.affineChartι (baseOpen R n) (coordinate R n i) ≫ π.hom) = _
  rw [affineChartι_over]
  change Spec.map (CommRingCat.ofHom (modelEquiv R n i).symm.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (AffineBlowupChart.algebraMap _ (coordinate R n i))) ≫
      (isAffineOpen_top (ambient R n)).fromSpec = _
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact hscalar

/-- The coordinate charts cover the given blowup (also valid for `n = 0`, when it is empty). -/
theorem iSup_chartOpen : (⨆ i : Fin n, chartOpen R n π i) = ⊤ := sorry

/-- The overlap with the `j`-chart is precisely where `yⱼ/yᵢ` is invertible. -/
theorem chartι_preimage_chartOpen (i j : Fin n) :
    chartι R n π i ⁻¹ᵁ chartOpen R n π j = PrimeSpectrum.basicOpen (ratio R n i j) := by
  by_cases h : j = i
  · subst j
    simp [chartOpen, Scheme.Hom.preimage_opensRange, ratio]
  · rw [chartOpen_eq_affineChartOpen, chartι, Scheme.Hom.comp_preimage,
      affineChartι_preimage_affineChartOpen]
    change Spec.map (CommRingCat.ofHom (modelEquiv R n i).symm.toRingHom) ⁻¹ᵁ
      PrimeSpectrum.basicOpen (AffineBlowupChart.basicFraction _
        (coordinate R n i) (coordinate R n j)) = _
    rw [SpecMap_preimage_basicOpen]
    congr 1
    change (modelEquiv R n i).symm
      (AffineBlowupChart.basicFraction _ (coordinate R n i) (coordinate R n j)) = _
    apply (modelEquiv R n i).injective
    rw [RingEquiv.apply_symm_apply, modelEquiv_apply]
    simp [ratio, h]

/-- Coordinate ring of the overlap, viewed from the `i`-chart. -/
abbrev Overlap (i j : Fin n) := Localization.Away (ratio R n i j)

/-- Explicit overlap substitution from the `j`-chart:
`yⱼ ↦ yᵢ tⱼ`, `yₖ/yⱼ ↦ tₖ/tⱼ`. -/
def overlapMap (i j : Fin n) : Model R n j →+* Overlap R n i j :=
  MvPolynomial.eval₂Hom
    ((algebraMap (Model R n i) (Overlap R n i j)).comp MvPolynomial.C)
    (fun v ↦ match v with
      | none => algebraMap (Model R n i) (Overlap R n i j)
          (parameter R n i * ratio R n i j)
      | some k => algebraMap (Model R n i) (Overlap R n i j) (ratio R n i k.1) *
          IsLocalization.Away.invSelf (ratio R n i j))

/-- On an overlap the exceptional parameters satisfy `yⱼ = yᵢ tⱼ`. -/
@[simp] theorem overlapMap_parameter (i j : Fin n) :
    overlapMap R n i j (parameter R n j) =
      algebraMap (Model R n i) (Overlap R n i j)
        (parameter R n i * ratio R n i j) := by
  simp [overlapMap, parameter]

/-- On an overlap each `j`-chart ratio is `tₖ/tⱼ` in the `i`-chart. -/
@[simp] theorem overlapMap_ratio_variable (i j : Fin n) (k : {k : Fin n // k ≠ j}) :
    overlapMap R n i j (MvPolynomial.X (some k)) =
      algebraMap (Model R n i) (Overlap R n i j) (ratio R n i k.1) *
        IsLocalization.Away.invSelf (ratio R n i j) := by
  simp [overlapMap]

/-- The explicit substitution is the actual transition inside the given blowup. -/
theorem overlapMap_over (i j : Fin n) :
    Spec.map (CommRingCat.ofHom (overlapMap R n i j)) ≫ chartι R n π j =
      Spec.map (CommRingCat.ofHom (algebraMap (Model R n i) (Overlap R n i j))) ≫
        chartι R n π i := sorry

end AlgebraicGeometry.Blowup.CoordinateCenter.Charts
