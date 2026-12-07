module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.AlgebraicGeometry.GluedCrossedAxes.Gluing
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Gluing

/-!
# Projective-line components of glued crossed axes

The two axes glue through inversion to closed projective-line components.
Their images cover the glued scheme, and their scheme-theoretic intersection
consists of two distinct rational points, corresponding to zero and infinity.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GluedCrossedAxes

/-- Comparison of a standard `ℙ¹` chart with the spectrum of its affine coordinate ring. -/
private def chartToAffineSpec (k : Type u) [Field k] (i : Fin 2) :
    (ProjectiveLine.standardOpens k i).toScheme ⟶
      Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) k)) :=
  (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).hom ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of k)).hom

private theorem affineLineZero_spec_components (k : Type u) [Field k] :
    ProjectiveLine.affineLineZero k ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of k)).hom =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom (RingHom.id k)
          (fun _ : ULift.{u} (Fin 1) ↦ 0))) := by
  apply (cancel_mono
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of k)).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply AffineSpace.hom_ext
  · simp only [ProjectiveLine.affineLineZero, AffineSpace.homOfVector_over,
      Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    symm
    rw [Spec.map_eq_id]
    ext r : 2
    simp
  · intro j
    rw [ProjectiveLine.affineLineZero,
      AffineSpace.homOfVector_appTop_coord,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    change 0 = (Scheme.ΓSpecIso (CommRingCat.of k)).inv
      ((MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ 0)) (MvPolynomial.X j))
    simp only [MvPolynomial.eval₂Hom_X', map_zero]

private theorem xAxisHom_comp_zeroEval (k : Type u) [Field k] :
    (MvPolynomial.eval₂Hom (RingHom.id k)
          (fun _ : ULift.{u} (Fin 1) ↦ 0)).comp (xAxisHom k).toRingHom =
      (originEval k).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    change (MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ 0))
        (xAxisHom k (Ideal.Quotient.mk (Ideal.span {relation k}) (MvPolynomial.C r))) =
      originEval k (Ideal.Quotient.mk (Ideal.span {relation k}) (MvPolynomial.C r))
    have hmk :
        (Ideal.Quotient.mk (Ideal.span {relation k})) (MvPolynomial.C r) =
          algebraMap k (CoordinateRing k) r := by
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    rw [hmk]
    simp [AlgHom.commutes]
  · intro i
    fin_cases i
    · change (MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ 0)) (xAxisHom k (coordX k)) =
      originEval k (coordX k)
      rw [xAxisHom_coordX, originEval_coordX]
      simp
    · change (MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ 0)) (xAxisHom k (coordY k)) =
      originEval k (coordY k)
      rw [xAxisHom_coordY, originEval_coordY]
      simp

private theorem yAxisHom_comp_zeroEval (k : Type u) [Field k] :
    (MvPolynomial.eval₂Hom (RingHom.id k)
          (fun _ : ULift.{u} (Fin 1) ↦ 0)).comp (yAxisHom k).toRingHom =
      (originEval k).toRingHom := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    change (MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ 0))
        (yAxisHom k (Ideal.Quotient.mk (Ideal.span {relation k}) (MvPolynomial.C r))) =
      originEval k (Ideal.Quotient.mk (Ideal.span {relation k}) (MvPolynomial.C r))
    have hmk :
        (Ideal.Quotient.mk (Ideal.span {relation k})) (MvPolynomial.C r) =
          algebraMap k (CoordinateRing k) r := by
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    rw [hmk]
    simp [AlgHom.commutes]
  · intro i
    fin_cases i
    · change (MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ 0)) (yAxisHom k (coordX k)) =
      originEval k (coordX k)
      rw [yAxisHom_coordX, originEval_coordX]
      simp
    · change (MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ 0)) (yAxisHom k (coordY k)) =
      originEval k (coordY k)
      rw [yAxisHom_coordY, originEval_coordY]
      simp

private theorem affineLineZero_axis_map (k : Type u) [Field k] (i : Fin 2)
    (axis : CoordinateRing k →ₐ[k] MvPolynomial (ULift.{u} (Fin 1)) k)
    (haxis :
      (MvPolynomial.eval₂Hom (RingHom.id k)
        (fun _ : ULift.{u} (Fin 1) ↦ 0)).comp axis.toRingHom =
          (originEval k).toRingHom) :
    ProjectiveLine.affineLineZero k ≫
        (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).inv ≫
        chartToAffineSpec k i ≫
        Spec.map (CommRingCat.ofHom axis.toRingHom) = crossedAxesOriginSection k := by
  change ProjectiveLine.affineLineZero k ≫
      (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).inv ≫
      ((ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).hom ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of k)).hom) ≫
      Spec.map (CommRingCat.ofHom axis.toRingHom) = crossedAxesOriginSection k
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    affineLineZero_spec_components, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : CoordinateRing k →+* k ↦ Spec.map (CommRingCat.ofHom f)) haxis

/-- The first component sends the `X`-chart of `ℙ¹` into `Spec(A)` and the `Y`-chart into
`Spec(B)`, along the `x`-axes. -/
private def firstComponentChartMap (k : Type u) [Field k]
    (chart : (ProjectiveLine.standardCover k).I₀) :
    (ProjectiveLine.standardCover k).X chart ⟶ scheme k :=
  chartToAffineSpec k chart.down ≫
    Spec.map (CommRingCat.ofHom (xAxisHom k).toRingHom) ≫
      if chart.down = 0 then chartA k else chartB k

/-- The two `x`-axis chart maps agree on pairwise overlaps. -/
private theorem firstComponentChartMap_compatible (k : Type u) [Field k]
    (i j : (ProjectiveLine.standardCover k).I₀) :
    pullback.fst ((ProjectiveLine.standardCover k).f i)
        ((ProjectiveLine.standardCover k).f j) ≫
      firstComponentChartMap k i =
    pullback.snd ((ProjectiveLine.standardCover k).f i)
        ((ProjectiveLine.standardCover k).f j) ≫
      firstComponentChartMap k j := sorry

/-- The closed immersion of the first `ℙ¹` component, glued from the two `x`-axes. -/
@[no_expose]
def firstComponent (k : Type u) [Field k] :
    ProjectiveLine.scheme k ⟶ scheme k :=
  (ProjectiveLine.standardCover k).glueMorphisms
    (firstComponentChartMap k) (firstComponentChartMap_compatible k)

/-- The first component is a closed immersion. -/
instance firstComponent_isClosedImmersion (k : Type u) [Field k] :
    IsClosedImmersion (firstComponent k) := sorry

/-- The second component sends the `X`-chart of `ℙ¹` into `Spec(A)` and the `Y`-chart into
`Spec(B)`, along the `y`-axes. -/
private def secondComponentChartMap (k : Type u) [Field k]
    (chart : (ProjectiveLine.standardCover k).I₀) :
    (ProjectiveLine.standardCover k).X chart ⟶ scheme k :=
  chartToAffineSpec k chart.down ≫
    Spec.map (CommRingCat.ofHom (yAxisHom k).toRingHom) ≫
      if chart.down = 0 then chartA k else chartB k

/-- The two `y`-axis chart maps agree on pairwise overlaps. -/
private theorem secondComponentChartMap_compatible (k : Type u) [Field k]
    (i j : (ProjectiveLine.standardCover k).I₀) :
    pullback.fst ((ProjectiveLine.standardCover k).f i)
        ((ProjectiveLine.standardCover k).f j) ≫
      secondComponentChartMap k i =
    pullback.snd ((ProjectiveLine.standardCover k).f i)
        ((ProjectiveLine.standardCover k).f j) ≫
      secondComponentChartMap k j := sorry

/-- The closed immersion of the second `ℙ¹` component, glued from the two `y`-axes. -/
@[no_expose]
def secondComponent (k : Type u) [Field k] :
    ProjectiveLine.scheme k ⟶ scheme k :=
  (ProjectiveLine.standardCover k).glueMorphisms
    (secondComponentChartMap k) (secondComponentChartMap_compatible k)

/-- The second component is a closed immersion. -/
instance secondComponent_isClosedImmersion (k : Type u) [Field k] :
    IsClosedImmersion (secondComponent k) := sorry

/-- The first component sends the standard zero section of `ℙ¹` to the first chart origin. -/
theorem firstComponent_comp_zeroSection (k : Type u) [Field k] :
    ProjectiveLine.zeroSection k ≫ firstComponent k = originASection k := by
  change ProjectiveLine.affineLineZero k ≫
      (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv ≫
      (ProjectiveLine.chartX k).ι ≫ firstComponent k =
    crossedAxesOriginSection k ≫ chartA k
  let c₀ : (ProjectiveLine.standardCover k).I₀ := ULift.up (0 : Fin 2)
  have hc₀ : (ProjectiveLine.chartX k).ι =
      (ProjectiveLine.standardCover k).f c₀ := by
    rfl
  have hι : (ProjectiveLine.standardCover k).f c₀ ≫ firstComponent k =
      firstComponentChartMap k c₀ := by
    simpa [firstComponent] using (ProjectiveLine.standardCover k).ι_glueMorphisms
      (firstComponentChartMap k) (firstComponentChartMap_compatible k)
      c₀
  calc
    ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv ≫
          (ProjectiveLine.chartX k).ι ≫ firstComponent k =
        (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv) ≫
          ((ProjectiveLine.chartX k).ι ≫ firstComponent k) := by
            simp only [Category.assoc]
    _ = (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv) ≫
          ((ProjectiveLine.standardCover k).f c₀ ≫ firstComponent k) := by
            rw [hc₀]
    _ = (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv) ≫
          (firstComponentChartMap k c₀) := by
            exact congrArg (fun q ↦
              (ProjectiveLine.affineLineZero k ≫
                (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv) ≫ q) hι
    _ = crossedAxesOriginSection k ≫ chartA k := by
      dsimp [c₀]
      simp only [firstComponentChartMap,
        if_pos (show (0 : Fin 2) = 0 by rfl), if_true, Category.assoc]
      rw [← Category.assoc]
      exact congrArg (fun q ↦ q ≫ chartA k)
        (affineLineZero_axis_map k 0 (xAxisHom k) (xAxisHom_comp_zeroEval k))

/-- The second component sends the standard zero section of `ℙ¹` to the first chart origin. -/
theorem secondComponent_comp_zeroSection (k : Type u) [Field k] :
    ProjectiveLine.zeroSection k ≫ secondComponent k = originASection k := by
  change ProjectiveLine.affineLineZero k ≫
      (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv ≫
      (ProjectiveLine.chartX k).ι ≫ secondComponent k =
    crossedAxesOriginSection k ≫ chartA k
  let c₀ : (ProjectiveLine.standardCover k).I₀ := ULift.up (0 : Fin 2)
  have hc₀ : (ProjectiveLine.chartX k).ι =
      (ProjectiveLine.standardCover k).f c₀ := by
    rfl
  have hι : (ProjectiveLine.standardCover k).f c₀ ≫ secondComponent k =
      secondComponentChartMap k c₀ := by
    simpa [secondComponent] using (ProjectiveLine.standardCover k).ι_glueMorphisms
      (secondComponentChartMap k) (secondComponentChartMap_compatible k)
      c₀
  calc
    ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv ≫
          (ProjectiveLine.chartX k).ι ≫ secondComponent k =
        (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv) ≫
          ((ProjectiveLine.chartX k).ι ≫ secondComponent k) := by
            simp only [Category.assoc]
    _ = (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv) ≫
          ((ProjectiveLine.standardCover k).f c₀ ≫ secondComponent k) := by
            rw [hc₀]
    _ = (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv) ≫
          (secondComponentChartMap k c₀) := by
            exact congrArg (fun q ↦
              (ProjectiveLine.affineLineZero k ≫
                (ProjectiveSpace.CoordinateChart.iso (R := k) 1 0).inv) ≫ q) hι
    _ = crossedAxesOriginSection k ≫ chartA k := by
      dsimp [c₀]
      simp only [secondComponentChartMap,
        if_pos (show (0 : Fin 2) = 0 by rfl), if_true, Category.assoc]
      rw [← Category.assoc]
      exact congrArg (fun q ↦ q ≫ chartA k)
        (affineLineZero_axis_map k 0 (yAxisHom k) (yAxisHom_comp_zeroEval k))

/-- The first component sends the standard infinity section of `ℙ¹` to the second chart origin. -/
theorem firstComponent_comp_infinitySection (k : Type u) [Field k] :
    ProjectiveLine.infinitySection k ≫ firstComponent k = originBSection k := by
  change ProjectiveLine.affineLineZero k ≫
      (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv ≫
      (ProjectiveLine.chartY k).ι ≫ firstComponent k =
    crossedAxesOriginSection k ≫ chartB k
  let c₁ : (ProjectiveLine.standardCover k).I₀ := ULift.up (1 : Fin 2)
  have hc₁ : (ProjectiveLine.chartY k).ι =
      (ProjectiveLine.standardCover k).f c₁ := by
    rfl
  have hι : (ProjectiveLine.standardCover k).f c₁ ≫ firstComponent k =
      firstComponentChartMap k c₁ := by
    simpa [firstComponent] using (ProjectiveLine.standardCover k).ι_glueMorphisms
      (firstComponentChartMap k) (firstComponentChartMap_compatible k)
      c₁
  calc
    ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv ≫
          (ProjectiveLine.chartY k).ι ≫ firstComponent k =
        (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv) ≫
          ((ProjectiveLine.chartY k).ι ≫ firstComponent k) := by
            simp only [Category.assoc]
    _ = (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv) ≫
          ((ProjectiveLine.standardCover k).f c₁ ≫ firstComponent k) := by
            rw [hc₁]
    _ = (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv) ≫
          (firstComponentChartMap k c₁) := by
            exact congrArg (fun q ↦
              (ProjectiveLine.affineLineZero k ≫
                (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv) ≫ q) hι
    _ = crossedAxesOriginSection k ≫ chartB k := by
      dsimp [c₁]
      simp only [firstComponentChartMap,
        if_neg (show (1 : Fin 2) ≠ 0 by decide), Category.assoc]
      rw [← Category.assoc]
      exact congrArg (fun q ↦ q ≫ chartB k)
        (affineLineZero_axis_map k 1 (xAxisHom k) (xAxisHom_comp_zeroEval k))

/-- The second component sends the standard infinity section of `ℙ¹` to the second chart origin. -/
theorem secondComponent_comp_infinitySection (k : Type u) [Field k] :
    ProjectiveLine.infinitySection k ≫ secondComponent k = originBSection k := by
  change ProjectiveLine.affineLineZero k ≫
      (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv ≫
      (ProjectiveLine.chartY k).ι ≫ secondComponent k =
    crossedAxesOriginSection k ≫ chartB k
  let c₁ : (ProjectiveLine.standardCover k).I₀ := ULift.up (1 : Fin 2)
  have hc₁ : (ProjectiveLine.chartY k).ι =
      (ProjectiveLine.standardCover k).f c₁ := by
    rfl
  have hι : (ProjectiveLine.standardCover k).f c₁ ≫ secondComponent k =
      secondComponentChartMap k c₁ := by
    simpa [secondComponent] using (ProjectiveLine.standardCover k).ι_glueMorphisms
      (secondComponentChartMap k) (secondComponentChartMap_compatible k)
      c₁
  calc
    ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv ≫
          (ProjectiveLine.chartY k).ι ≫ secondComponent k =
        (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv) ≫
          ((ProjectiveLine.chartY k).ι ≫ secondComponent k) := by
            simp only [Category.assoc]
    _ = (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv) ≫
          ((ProjectiveLine.standardCover k).f c₁ ≫ secondComponent k) := by
            rw [hc₁]
    _ = (ProjectiveLine.affineLineZero k ≫
          (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv) ≫
          (secondComponentChartMap k c₁) := by
            exact congrArg (fun q ↦
              (ProjectiveLine.affineLineZero k ≫
                (ProjectiveSpace.CoordinateChart.iso (R := k) 1 1).inv) ≫ q) hι
    _ = crossedAxesOriginSection k ≫ chartB k := by
      dsimp [c₁]
      simp only [secondComponentChartMap,
        if_neg (show (1 : Fin 2) ≠ 0 by decide), Category.assoc]
      rw [← Category.assoc]
      exact congrArg (fun q ↦ q ≫ chartB k)
        (affineLineZero_axis_map k 1 (yAxisHom k) (yAxisHom_comp_zeroEval k))

/-- The first component sends `0 ∈ ℙ¹` to the first chart origin. -/
theorem firstComponent_zeroPoint (k : Type u) [Field k] :
    (firstComponent k).base (ProjectiveLine.zeroPoint k) = originA k := by
  change (ProjectiveLine.zeroSection k ≫ firstComponent k).base
      (IsLocalRing.closedPoint k) = _
  rw [firstComponent_comp_zeroSection]
  rfl

/-- The first component sends `∞ ∈ ℙ¹` to the second chart origin. -/
theorem firstComponent_infinityPoint (k : Type u) [Field k] :
    (firstComponent k).base (ProjectiveLine.infinityPoint k) = originB k := by
  change (ProjectiveLine.infinitySection k ≫ firstComponent k).base
      (IsLocalRing.closedPoint k) = _
  rw [firstComponent_comp_infinitySection]
  rfl

/-- The second component sends `0 ∈ ℙ¹` to the first chart origin. -/
theorem secondComponent_zeroPoint (k : Type u) [Field k] :
    (secondComponent k).base (ProjectiveLine.zeroPoint k) = originA k := by
  change (ProjectiveLine.zeroSection k ≫ secondComponent k).base
      (IsLocalRing.closedPoint k) = _
  rw [secondComponent_comp_zeroSection]
  rfl

/-- The second component sends `∞ ∈ ℙ¹` to the second chart origin. -/
theorem secondComponent_infinityPoint (k : Type u) [Field k] :
    (secondComponent k).base (ProjectiveLine.infinityPoint k) = originB k := by
  change (ProjectiveLine.infinitySection k ≫ secondComponent k).base
      (IsLocalRing.closedPoint k) = _
  rw [secondComponent_comp_infinitySection]
  rfl

/-- The two zero sections agree after mapping into `X`. -/
private theorem zeroSection_components_compat (k : Type u) [Field k] :
    ProjectiveLine.zeroSection k ≫ firstComponent k =
      ProjectiveLine.zeroSection k ≫ secondComponent k := by
  rw [firstComponent_comp_zeroSection, secondComponent_comp_zeroSection]

/-- The two infinity sections agree after mapping into `X`. -/
private theorem infinitySection_components_compat (k : Type u) [Field k] :
    ProjectiveLine.infinitySection k ≫ firstComponent k =
      ProjectiveLine.infinitySection k ≫ secondComponent k := by
  rw [firstComponent_comp_infinitySection, secondComponent_comp_infinitySection]

/-- The two `k`-points at which the components meet, as a morphism from `Spec k ⨿ Spec k`. -/
@[no_expose]
def componentsIntersection (k : Type u) [Field k] :
    Spec (.of k) ⨿ Spec (.of k) ⟶
      pullback (firstComponent k) (secondComponent k) :=
  coprod.desc
    (pullback.lift (ProjectiveLine.zeroSection k) (ProjectiveLine.zeroSection k)
      (zeroSection_components_compat k))
    (pullback.lift (ProjectiveLine.infinitySection k) (ProjectiveLine.infinitySection k)
      (infinitySection_components_compat k))

/-- The two components meet exactly at two `k`-points. -/
instance componentsIntersection_isIso (k : Type u) [Field k] :
    IsIso (componentsIntersection k) := sorry

/-- geometrically, `X` is the union of two copies of `ℙ¹_k`. -/
theorem isUnionOfTwoProjectiveLines (k : Type u) [Field k] :
    Function.Surjective (coprod.desc (firstComponent k) (secondComponent k)).base := sorry

end AlgebraicGeometry.GluedCrossedAxes
