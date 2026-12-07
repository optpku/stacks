module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Data.Complex.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Product
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus
public import ReasLib.CategoryTheory.Limits.Over.Products
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RamificationIndex
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.FunctionField

/-!
# The (4,3)-curve in ℙ¹ ×_ℂ ℙ¹

This file constructs the scheme-theoretic closure of the affine hypersurface
`y³(x⁴ + 1) = x⁴ - 1` in the product of two complex projective lines.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.CubicQuartic

private theorem coordinateChart_toSpec (i : Fin 2) :
    (ProjectiveSpace.CoordinateChart.iso (R := ℂ) 1 i).hom ≫
      (𝔸(ULift (Fin 1); Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) =
      (ProjectiveSpace.coordinateBasicOpen (R := ℂ) 1 i).1.ι ≫
        ProjectiveSpace.toSpec ℂ 1 := by
  apply (cancel_epi (Proj.basicOpenIsoSpec (ProjectiveSpace.grading ℂ 1)
    (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X ℂ i) Nat.zero_lt_one).inv).mp
  simp only [ProjectiveSpace.CoordinateChart.iso, ProjectiveSpace.CoordinateChart.isoWith,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map,
    Category.assoc, Iso.inv_hom_id_assoc]
  erw [AffineSpace.SpecIso_inv_over (n := ULift (Fin 1)) (CommRingCat.of ℂ)]
  erw [← Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
  simp only [ProjectiveSpace.toSpec, Proj.awayι_toSpecZero_assoc]
  simp only [ProjectiveSpace.degreeZeroSpecIso, Iso.symm_hom, Functor.mapIso_inv,
    Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op, ← Spec.map_comp]
  erw [← Spec.map_comp]
  congr 1
  ext r : 2
  change ProjectiveSpace.affineChartHom (R := ℂ) 1 i Equiv.ulift.symm (MvPolynomial.C r) = _
  simp [ProjectiveSpace.affineChartHom, ProjectiveSpace.coefficientToCoordinateAway,
    ProjectiveSpace.degreeZeroRingEquiv, ProjectiveSpace.degreeZeroC]
  congr 1

/-- The complex projective line. -/
abbrev line : Scheme := ProjectiveLine.scheme ℂ

/-- The complex projective line as a scheme over `Spec ℂ`. -/
abbrev lineOver : SchemeOverField ℂ := ProjectiveSpace.schemeOver ℂ 1

/-- The product `ℙ¹_ℂ ×_{Spec ℂ} ℙ¹_ℂ` as a scheme over `Spec ℂ`. -/
abbrev ambientOver : SchemeOverField ℂ := lineOver ⨯ lineOver

/-- The underlying scheme of `ℙ¹_ℂ ×_{Spec ℂ} ℙ¹_ℂ`. -/
abbrev ambient : Scheme := ambientOver.left

/-- Projection of the product onto the first factor. -/
def fst : ambient ⟶ line := (prod.fst : ambientOver ⟶ lineOver).left

/-- Projection of the product onto the second factor. -/
def snd : ambient ⟶ line := (prod.snd : ambientOver ⟶ lineOver).left

/-- The standard affine chart `D₊(T_i)` of the complex projective line. -/
def lineChart (i : Fin 2) : line.Opens :=
  if i = 0 then ProjectiveLine.chartX ℂ else ProjectiveLine.chartY ℂ

/-- The product chart `D₊(X_i) × D₊(Y_j)` in `ℙ¹ × ℙ¹`. -/
def affineOpen (i j : Fin 2) : ambient.Opens :=
  fst ⁻¹ᵁ lineChart i ⊓ snd ⁻¹ᵁ lineChart j

/-- The first product chart, with coordinate ring `ℂ[x, y]`. -/
abbrev firstOpen : ambient.Opens := affineOpen 0 0

/-- The second product chart, with coordinate ring `ℂ[x⁻¹, y]`. -/
abbrev secondOpen : ambient.Opens := affineOpen 1 0

/-- The third product chart, with coordinate ring `ℂ[x, y⁻¹]`. -/
abbrev thirdOpen : ambient.Opens := affineOpen 0 1

/-- The last product chart, with coordinate ring `ℂ[x⁻¹, y⁻¹]`. -/
abbrev lastOpen : ambient.Opens := affineOpen 1 1

/-- The affine equation `y³(x⁴ + 1) - (x⁴ - 1)` in coordinates `(x, y)`. -/
def equation : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X (1 : Fin 2) ^ 3 * (MvPolynomial.X (0 : Fin 2) ^ 4 + 1) -
    (MvPolynomial.X (0 : Fin 2) ^ 4 - 1)

/-- Unfolding of the first-chart affine equation. -/
theorem equation_def :
    equation =
      MvPolynomial.X (1 : Fin 2) ^ 3 * (MvPolynomial.X (0 : Fin 2) ^ 4 + 1) -
        (MvPolynomial.X (0 : Fin 2) ^ 4 - 1) := rfl

/-- The last-chart affine equation `v³(1 - u⁴) - (1 + u⁴)` in coordinates `(u, v) = (x⁻¹, y⁻¹)`. -/
def lastEquation : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X (1 : Fin 2) ^ 3 * (1 - MvPolynomial.X (0 : Fin 2) ^ 4) -
    (1 + MvPolynomial.X (0 : Fin 2) ^ 4)

/-- Unfolding of the last-chart affine equation. -/
theorem lastEquation_def :
    lastEquation =
      MvPolynomial.X (1 : Fin 2) ^ 3 * (1 - MvPolynomial.X (0 : Fin 2) ^ 4) -
        (1 + MvPolynomial.X (0 : Fin 2) ^ 4) := rfl

/-- The bihomogeneous form `Y₁³(X₁⁴ + X₀⁴) - Y₀³(X₁⁴ - X₀⁴)`, with
`X₀ = T(0,0)`, `X₁ = T(0,1)`, `Y₀ = T(1,0)`, and `Y₁ = T(1,1)`. -/
def bihomogeneousEquation : MvPolynomial (Fin 2 × Fin 2) ℂ :=
  MvPolynomial.X (1, 1) ^ 3 *
      (MvPolynomial.X (0, 1) ^ 4 + MvPolynomial.X (0, 0) ^ 4) -
    MvPolynomial.X (1, 0) ^ 3 *
      (MvPolynomial.X (0, 1) ^ 4 - MvPolynomial.X (0, 0) ^ 4)

/-- Unfolding of the bihomogeneous `(4, 3)` equation. -/
theorem bihomogeneousEquation_def :
    bihomogeneousEquation =
      MvPolynomial.X (1, 1) ^ 3 *
          (MvPolynomial.X (0, 1) ^ 4 + MvPolynomial.X (0, 0) ^ 4) -
        MvPolynomial.X (1, 0) ^ 3 *
          (MvPolynomial.X (0, 1) ^ 4 - MvPolynomial.X (0, 0) ^ 4) := rfl

/-- The principal ideal generated by the first-chart affine equation. -/
def affineIdeal : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {equation}

/-- The affine coordinate ring `ℂ[x, y] ⧸ (y³(x⁴ + 1) - (x⁴ - 1))`. -/
abbrev affineCoordinateRing : Type := MvPolynomial (Fin 2) ℂ ⧸ affineIdeal

/-- The closed subscheme of the first affine plane cut out by `equation`. -/
abbrev affineClosed : Scheme := Spec (CommRingCat.of affineCoordinateRing)

/-- `affineClosed` is the spectrum of the first-chart coordinate ring. -/
theorem affineClosed_spec : affineClosed = Spec (CommRingCat.of affineCoordinateRing) := rfl

/-- The structure morphism of the affine closed subscheme to `Spec ℂ`. -/
def affineClosedToSpec : affineClosed ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ affineCoordinateRing))

/-- The affine closed subscheme as a scheme over `Spec ℂ`. -/
abbrev affineClosedOver : SchemeOverField ℂ := Over.mk affineClosedToSpec

/-- The first affine plane `𝔸²_ℂ` with coordinates `(x, y)`. -/
abbrev affinePlane : Scheme := 𝔸(Fin 2; Spec (CommRingCat.of ℂ))

/-- The first affine plane as a scheme over `Spec ℂ`. -/
abbrev affinePlaneOver : SchemeOverField ℂ :=
  Over.mk (affinePlane ↘ Spec (CommRingCat.of ℂ))

/-- The closed immersion of the affine hypersurface into `Spec ℂ[x, y]`. -/
def affineClosedToPolynomialSpec :
    affineClosed ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk affineIdeal))

/-- The closed immersion of the affine hypersurface into the first affine plane. -/
def affineClosedToPlane : affineClosed ⟶ affinePlane :=
  affineClosedToPolynomialSpec ≫ (AffineSpace.SpecIso (Fin 2) (CommRingCat.of ℂ)).inv

/-- The affine-plane immersion lies over `Spec ℂ`. -/
theorem affineClosedToPlane_toSpec :
    affineClosedToPlane ≫ (affinePlane ↘ Spec (CommRingCat.of ℂ)) = affineClosedToSpec := by
  simp only [affineClosedToPlane, Category.assoc, AffineSpace.SpecIso_inv_over,
    affineClosedToPolynomialSpec, affineClosedToSpec, ← Spec.map_comp]
  rfl

/-- The closed immersion of the affine hypersurface into the first affine plane, over `Spec ℂ`. -/
def affineClosedToPlaneOver : affineClosedOver ⟶ affinePlaneOver :=
  Over.homMk affineClosedToPlane affineClosedToPlane_toSpec

/-- The map from the first affine plane to `ℙ¹` selecting the `i`-th coordinate through `D₊(X)`. -/
def planeToChartX (i : Fin 2) : affinePlane ⟶ line :=
  AffineSpace.reindex (fun _ : ULift (Fin 1) ↦ i) (Spec (CommRingCat.of ℂ)) ≫
    (ProjectiveLine.chartXIso ℂ).inv ≫ (ProjectiveLine.chartX ℂ).ι

/-- Each first-chart coordinate map from the affine plane lies over `Spec ℂ`. -/
theorem planeToChartX_toSpec (i : Fin 2) :
    planeToChartX i ≫ ProjectiveLine.toSpec ℂ =
      affinePlane ↘ Spec (CommRingCat.of ℂ) := by
  unfold planeToChartX
  rw [Category.assoc, Category.assoc, ← coordinateChart_toSpec 0]
  simp only [Iso.inv_hom_id_assoc, AffineSpace.reindex_over]

/-- The first-chart coordinate map from the affine plane, as a morphism over `Spec ℂ`. -/
def planeToChartXOver (i : Fin 2) : affinePlaneOver ⟶ lineOver :=
  Over.homMk (planeToChartX i) (planeToChartX_toSpec i)

/-- The open immersion of the first affine plane into `ℙ¹ × ℙ¹` through the two `X`-charts. -/
def affinePlaneInclusionOver : affinePlaneOver ⟶ ambientOver :=
  prod.lift (planeToChartXOver 0) (planeToChartXOver 1)

/-- The underlying scheme morphism of the first affine-plane inclusion. -/
def affinePlaneInclusion : affinePlane ⟶ ambient := affinePlaneInclusionOver.left

/-- The map from the last affine plane to `ℙ¹` selecting the `i`-th coordinate through `D₊(Y)`. -/
def planeToChartY (i : Fin 2) : affinePlane ⟶ line :=
  AffineSpace.reindex (fun _ : ULift (Fin 1) ↦ i) (Spec (CommRingCat.of ℂ)) ≫
    (ProjectiveLine.chartYIso ℂ).inv ≫ (ProjectiveLine.chartY ℂ).ι

/-- Each last-chart coordinate map from the affine plane lies over `Spec ℂ`. -/
theorem planeToChartY_toSpec (i : Fin 2) :
    planeToChartY i ≫ ProjectiveLine.toSpec ℂ =
      affinePlane ↘ Spec (CommRingCat.of ℂ) := by
  unfold planeToChartY
  rw [Category.assoc, Category.assoc, ← coordinateChart_toSpec 1]
  simp only [Iso.inv_hom_id_assoc, AffineSpace.reindex_over]

/-- The last-chart coordinate map from the affine plane, as a morphism over `Spec ℂ`. -/
def planeToChartYOver (i : Fin 2) : affinePlaneOver ⟶ lineOver :=
  Over.homMk (planeToChartY i) (planeToChartY_toSpec i)

/-- The open immersion of the last affine plane into `ℙ¹ × ℙ¹` through the two `Y`-charts. -/
def lastPlaneInclusionOver : affinePlaneOver ⟶ ambientOver :=
  prod.lift (planeToChartYOver 0) (planeToChartYOver 1)

/-- The underlying scheme morphism of the last affine-plane inclusion. -/
def lastPlaneInclusion : affinePlane ⟶ ambient := lastPlaneInclusionOver.left

/-- The generating morphism of the affine hypersurface into the product, over `Spec ℂ`. -/
def generatingOver : affineClosedOver ⟶ ambientOver :=
  affineClosedToPlaneOver ≫ affinePlaneInclusionOver

/-- The generating morphism of the affine hypersurface into `ℙ¹ × ℙ¹`. -/
def generatingMap : affineClosed ⟶ ambient := generatingOver.left

/-- The generating morphism is the closed immersion into the first affine plane followed by
the first product-chart inclusion. -/
theorem generatingMap_spec :
    generatingMap = affineClosedToPlane ≫ affinePlaneInclusion := rfl

/-- The scheme-theoretic closure of the affine hypersurface in `ℙ¹ × ℙ¹`. -/
abbrev scheme : Scheme := generatingMap.image

/-- The curve is the scheme-theoretic image of `generatingMap`. -/
theorem scheme_eq_image : scheme = generatingMap.image := rfl

/-- The curve as a scheme over `Spec ℂ`. -/
abbrev schemeOver : SchemeOverField ℂ := Scheme.Hom.imageOver generatingOver

/-- The closed immersion of the curve into `ℙ¹ × ℙ¹`. -/
abbrev ι : scheme ⟶ ambient := generatingMap.imageι

/-- The closed immersion is the image inclusion of `generatingMap`. -/
theorem ι_eq_imageι : ι = generatingMap.imageι := rfl

/-- The first-factor projection `X ⟶ ℙ¹`. -/
def xProjection : scheme ⟶ line := ι ≫ fst

/-- The first-factor projection is the composite of `ι` with the first product projection. -/
theorem xProjection_comp_ι : xProjection = ι ≫ fst := rfl

/-- On the first affine piece, the first-factor projection is the coordinate map `(x, y) ↦ x`. -/
theorem xProjection_comp_toImage :
    generatingMap.toImage ≫ xProjection = affineClosedToPlane ≫ planeToChartX 0 := by
  rw [xProjection, ← Category.assoc, Scheme.Hom.toImage_imageι]
  change (generatingOver ≫ prod.fst).left = _
  simp only [generatingOver, affinePlaneInclusionOver, Category.assoc, prod.lift_fst]
  rfl

/-- The scheme-theoretic closure is an integral scheme. -/
instance instIsIntegral_scheme : IsIntegral scheme := sorry

/-- The first-factor projection is dominant. -/
instance instIsDominant_xProjection : IsDominant xProjection := sorry

/-- The curve is geometrically irreducible over `ℂ`. -/
instance instGeometricallyIrreducible : GeometricallyIrreducible schemeOver.hom := sorry

/-- The global section of `Spec ℂ` associated to a complex number. -/
def specSection (a : ℂ) : Γ(Spec (CommRingCat.of ℂ), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv a

/-- The `k`-point `[1 : a]` of the projective line, via the standard `X`-chart. -/
def xChartPoint (a : ℂ) : Spec (CommRingCat.of ℂ) ⟶ line :=
  AffineSpace.homOfVector (𝟙 _) (fun _ ↦ specSection a) ≫
    (ProjectiveLine.chartXIso ℂ).inv ≫ (ProjectiveLine.chartX ℂ).ι

/-- Each `X`-chart rational point lies over `Spec ℂ`. -/
theorem xChartPoint_toSpec (a : ℂ) :
    xChartPoint a ≫ ProjectiveLine.toSpec ℂ = 𝟙 _ := by
  unfold xChartPoint
  rw [Category.assoc, Category.assoc, ← coordinateChart_toSpec 0]
  simp only [Iso.inv_hom_id_assoc, AffineSpace.homOfVector_over]

/-- The spectrum of `ℂ` as a scheme over itself. -/
abbrev specOver : SchemeOverField ℂ := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))

/-- The rational point `[1 : a]` as a morphism over `Spec ℂ`. -/
def xChartPointOver (a : ℂ) : specOver ⟶ lineOver :=
  Over.homMk (xChartPoint a) (xChartPoint_toSpec a)

/-- The product point `(a, 0)` in `ℙ¹ × ℙ¹`. -/
def firstAmbientOver (a : ℂ) : specOver ⟶ ambientOver :=
  prod.lift (xChartPointOver a)
    (Over.homMk (ProjectiveLine.zeroSection ℂ) (ProjectiveLine.zeroSection_toSpec ℂ))

/-- The underlying morphism of the product point `(a, 0)`. -/
def firstAmbientPoint (a : ℂ) : Spec (CommRingCat.of ℂ) ⟶ ambient :=
  (firstAmbientOver a).left

/-- The product point `(a, ∞)` in `ℙ¹ × ℙ¹`. -/
def lastAmbientOver (a : ℂ) : specOver ⟶ ambientOver :=
  prod.lift (xChartPointOver a)
    (Over.homMk (ProjectiveLine.infinitySection ℂ) (ProjectiveLine.infinitySection_toSpec ℂ))

/-- The underlying morphism of the product point `(a, ∞)`. -/
def lastAmbientPoint (a : ℂ) : Spec (CommRingCat.of ℂ) ⟶ ambient :=
  (lastAmbientOver a).left

/-- For `a⁴ = 1`, the point `(a, 0)` lies on the curve. -/
theorem firstAmbientPoint_ker (a : ℂ) (ha : a ^ 4 = 1) :
    ι.ker ≤ (firstAmbientPoint a).ker := by
  let ev : MvPolynomial (Fin 2) ℂ →+* ℂ :=
    MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun i ↦ if i = 0 then a else 0)
  have hev : affineIdeal ≤ RingHom.ker ev := by
    rw [affineIdeal, Ideal.span_le, Set.singleton_subset_iff]
    change ev equation = 0
    simp [ev, equation, ha]
  let q : affineCoordinateRing →+* ℂ := Ideal.Quotient.lift affineIdeal ev hev
  let p : Spec (CommRingCat.of ℂ) ⟶ affineClosed := Spec.map (CommRingCat.ofHom q)
  have hpoly : p ≫ affineClosedToPolynomialSpec = Spec.map (CommRingCat.ofHom ev) := by
    rw [affineClosedToPolynomialSpec, ← Spec.map_comp]
    rfl
  let t : Spec (CommRingCat.of ℂ) ⟶ affinePlane :=
    AffineSpace.homOfVector (𝟙 _) (fun i ↦ specSection (if i = 0 then a else 0))
  have hplane : p ≫ affineClosedToPlane = t := by
    rw [affineClosedToPlane, ← Category.assoc, hpoly]
    apply AffineSpace.hom_ext
    · simp only [Category.assoc, AffineSpace.SpecIso_inv_over,
        AffineSpace.homOfVector_over, t, ← Spec.map_comp]
      rw [Spec.map_eq_id]
      ext r : 2
      simp [ev]
    · intro i
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
        ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
      simp [t, specSection, ev, AffineSpace.homOfVector_appTop_coord]
  have ht : t ≫ (affinePlane ↘ Spec (CommRingCat.of ℂ)) = 𝟙 _ :=
    AffineSpace.homOfVector_over _ _
  have hamb : (Over.homMk t ht : specOver ⟶ affinePlaneOver) ≫
      affinePlaneInclusionOver = firstAmbientOver a := by
    apply prod.hom_ext
    · simp only [affinePlaneInclusionOver, firstAmbientOver, Category.assoc, prod.lift_fst]
      apply Over.OverMorphism.ext
      change t ≫ planeToChartX 0 = xChartPoint a
      simp [planeToChartX, xChartPoint, t, AffineSpace.reindex,
        AffineSpace.comp_homOfVector_assoc, Function.comp_def, AffineSpace.homOfVector_over,
        AffineSpace.homOfVector_appTop_coord]
    · simp only [affinePlaneInclusionOver, firstAmbientOver, Category.assoc, prod.lift_snd]
      apply Over.OverMorphism.ext
      change t ≫ planeToChartX 1 = ProjectiveLine.zeroSection ℂ
      simp [planeToChartX, ProjectiveLine.zeroSection, ProjectiveLine.affineLineZero,
        t, AffineSpace.reindex, AffineSpace.comp_homOfVector_assoc, Function.comp_def,
        AffineSpace.homOfVector_over, AffineSpace.homOfVector_appTop_coord,
        specSection]
  have hp : p ≫ generatingMap = firstAmbientPoint a := by
    rw [generatingMap_spec, ← Category.assoc, hplane]
    exact congrArg (fun f : specOver ⟶ ambientOver ↦ f.left) hamb
  rw [← hp]
  exact (by simpa only [Scheme.IdealSheafData.ker_subschemeι] using
    (p.le_ker_comp generatingMap))

/-- For `a⁴ = -1`, the point `(a, ∞)` lies on the curve. -/
theorem lastAmbientPoint_ker (a : ℂ) (ha : a ^ 4 = -1) :
    ι.ker ≤ (lastAmbientPoint a).ker := sorry

/-- The ramification point of `xProjection` in the first chart with coordinates `(a, 0)`. -/
def firstRamificationPoint (a : ℂ) (ha : a ^ 4 = 1) :
    Spec (CommRingCat.of ℂ) ⟶ scheme :=
  IsClosedImmersion.lift ι (firstAmbientPoint a) (firstAmbientPoint_ker a ha)

/-- The ramification point of `xProjection` in the last chart, corresponding to `(x, y) = (a, ∞)`. -/
def lastRamificationPoint (a : ℂ) (ha : a ^ 4 = -1) :
    Spec (CommRingCat.of ℂ) ⟶ scheme :=
  IsClosedImmersion.lift ι (lastAmbientPoint a) (lastAmbientPoint_ker a ha)

/-- First-chart ramification points have ramification index three. -/
theorem ramificationIndexAt_first (a : ℂ) (ha : a ^ 4 = 1) :
    xProjection.ramificationIndexAt
      ((firstRamificationPoint a ha).base (IsLocalRing.closedPoint ℂ)) = 3 := sorry

/-- Last-chart ramification points have ramification index three. -/
theorem ramificationIndexAt_last (a : ℂ) (ha : a ^ 4 = -1) :
    xProjection.ramificationIndexAt
      ((lastRamificationPoint a ha).base (IsLocalRing.closedPoint ℂ)) = 3 := sorry

/-- The curve lies in the union of the first and last product charts. -/
theorem subset_firstOpen_sup_lastOpen : ι ⁻¹ᵁ (firstOpen ⊔ lastOpen) = ⊤ := sorry

/-- The scheme-theoretic closure is a curve over `ℂ`. -/
instance instCurve : Curve schemeOver := sorry

/-- The curve is smooth over `ℂ`. -/
instance instSmooth : Smooth schemeOver.hom := sorry

/-- The curve is projective over `ℂ`. -/
instance instProjective : Projective schemeOver.hom := sorry

/-- The first-factor projection has degree three. -/
theorem xProjection_degree_eq_three : xProjection.inducedFunctionFieldDegree = 3 := sorry

/-- The ramification index of the first-factor projection is three exactly over the
finite eighth roots of unity, and one at every other closed point. -/
theorem ramificationIndexAt_xProjection (x : closedPoints scheme) {n : ℕ} :
    xProjection.ramificationIndexAt x.1 = n ↔
      n = 3 ∧ (∃ a : ℂ, a ^ 8 = 1 ∧
          xProjection.base x.1 = (xChartPoint a).base (IsLocalRing.closedPoint ℂ)) ∨
      n = 1 ∧ (∀ a : ℂ, a ^ 8 = 1 →
          xProjection.base x.1 ≠ (xChartPoint a).base (IsLocalRing.closedPoint ℂ)) := sorry

/-- The curve has genus six. -/
theorem genus_eq_six : Curve.genus schemeOver = 6 := sorry

end AlgebraicGeometry.CubicQuartic
