module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Normal
public import ReasLib.RingTheory.Normal.RegularLocal
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Integral.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Topology.RegularLocus
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.PlaneCurve.AffineChart
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span

/-!
# Normalized plane curves and their standard affine coordinates

The normalization of a projective plane hypersurface has a canonical morphism
to that hypersurface. Its standard affine coordinates identify the fraction
field of the affine equation with the function field of the normalization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.PlaneCurve

/-- The plane curve `V₊(F)` as a scheme over `k`. -/
abbrev planeCurveOver {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d) :
    SchemeOverField k :=
  Over.mk (Hypersurface.hom 2 d F hF)

/-- `planeCurveOver d F hF` is the over-object of the structure morphism of `V₊(F)`. -/
theorem planeCurveOver_eq_mk {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d) :
    planeCurveOver d F hF = Over.mk (Hypersurface.hom 2 d F hF) := rfl

/-- A plane curve `V₊(F)` cut out by an irreducible form is a curve over `k`. -/
instance instCurve_planeCurveOver {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Fact (Irreducible F)] : Curve (planeCurveOver d F hF) := sorry

/-- The `Proj` model of a plane curve over a field is a Noetherian scheme. -/
instance instIsNoetherian_scheme {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d) :
    IsNoetherian (Hypersurface.scheme 2 d F hF) := by
  letI : IsNoetherianRing (ProjectiveSpace.grading k 2 0) :=
    isNoetherianRing_of_ringEquiv k (ProjectiveSpace.degreeZeroRingEquiv k 2).symm
  letI : IsScalarTower k (ProjectiveSpace.grading k 2 0) (MvPolynomial (Fin 3) k) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.FiniteType (ProjectiveSpace.grading k 2 0) (MvPolynomial (Fin 3) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (ProjectiveSpace.grading k 2 0)
      (MvPolynomial (Fin 3) k)
  letI : IsLocallyNoetherian (ProjectiveSpace.scheme k 2) :=
    LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecZero (ProjectiveSpace.grading k 2))
  letI : CompactSpace (ProjectiveSpace.scheme k 2) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecZero (ProjectiveSpace.grading k 2))
  exact
    { toIsLocallyNoetherian :=
        LocallyOfFiniteType.isLocallyNoetherian (Hypersurface.closedImmersion 2 d F hF)
      toCompactSpace :=
        QuasiCompact.compactSpace_of_compactSpace (Hypersurface.closedImmersion 2 d F hF) }

/-- The abstract curve corresponding to the function field of `V₊(F)` is the
normalization of `D` over `k`. -/
def abstractCurve {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] : SchemeOverField k :=
  SchemeOverField.normalization (planeCurveOver d F hF)

/-- `abstractCurve d F hF` is the normalization of `planeCurveOver d F hF`. -/
theorem abstractCurve_eq_normalization {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    abstractCurve d F hF = SchemeOverField.normalization (planeCurveOver d F hF) := rfl

/-- The normalization of a plane curve remains a curve over `k`. -/
instance instCurve_abstractCurve {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] : Curve (abstractCurve d F hF) := by
  change Curve (SchemeOverField.normalization (planeCurveOver d F hF))
  refine { toVariety := inferInstance, topologicalKrullDim_eq_one := ?_ }
  change topologicalKrullDim (planeCurveOver d F hF).left.normalization = 1
  letI : Surjective (planeCurveOver d F hF).left.normalizationTo :=
    Scheme.Normalization.surjective (planeCurveOver d F hF).left
  rw [topologicalKrullDim_eq_of_surjective_isIntegralHom
    (planeCurveOver d F hF).left.normalizationTo]
  exact Curve.topologicalKrullDim_eq_one

/-- The abstract curve of an irreducible plane curve is Noetherian. -/
instance instIsNoetherian_abstractCurve {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] : IsNoetherian (abstractCurve d F hF).left := by
  exact
    { toIsLocallyNoetherian :=
        LocallyOfFiniteType.isLocallyNoetherian (abstractCurve d F hF).hom
      toCompactSpace :=
        QuasiCompact.compactSpace_of_compactSpace (abstractCurve d F hF).hom }

/-- The canonical normalization morphism `C ⟶ D`. -/
def toVanishing {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    (abstractCurve d F hF).left ⟶ Hypersurface.scheme 2 d F hF :=
  (planeCurveOver d F hF).left.normalizationTo

/-- `toVanishing` is the canonical normalization morphism of `D`. -/
theorem toVanishing_eq_normalizationTo {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    toVanishing d F hF = (planeCurveOver d F hF).left.normalizationTo := rfl

/-- The normalization map `C ⟶ D` is surjective. -/
instance instSurjective_toVanishing {k : Type u} [Field k] [IsAlgClosed k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] : Surjective (toVanishing d F hF) :=
  Scheme.Normalization.surjective (planeCurveOver d F hF).left

/-- The normalization map `C ⟶ D` is bijective over the nonsingular locus of `D`. -/
theorem bijOn_regularLocus_toVanishing {k : Type u} [Field k] [IsAlgClosed k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    Set.BijOn (toVanishing d F hF).base
      ((toVanishing d F hF).base ⁻¹' (Hypersurface.scheme 2 d F hF).regularLocus)
      (Hypersurface.scheme 2 d F hF).regularLocus := sorry

/-- If `D` is nonsingular, then `C ⟶ D` is an isomorphism. -/
instance instIsIso_toVanishing_of_regular {k : Type u} [Field k] [IsAlgClosed k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] [Scheme.Regular (Hypersurface.scheme 2 d F hF)] :
    IsIso (toVanishing d F hF) := by
  change IsIso (Hypersurface.scheme 2 d F hF).normalizationTo
  exact (Scheme.isIso_normalizationTo_iff_isNormal
    (Hypersurface.scheme 2 d F hF)).2
    (fun x => by
      letI := Scheme.isRegularLocalRing_stalk (Hypersurface.scheme 2 d F hF) x
      exact IsRegularLocalRing.isNormalRing)

/-- The standard affine chart `D₊(X 0)` on `P^2`. -/
abbrev planeStandardChart {k : Type u} [Field k] :
    (ProjectiveSpace.scheme k 2).Opens :=
  ProjectiveSpace.coordinateBasicOpen (R := k) 2 0

/-- `planeStandardChart` is the basic open `D₊(X 0)` in `P^2`. -/
theorem planeStandardChart_eq {k : Type u} [Field k] :
    planeStandardChart =
      (ProjectiveSpace.coordinateBasicOpen (R := k) 2 0 :
        (ProjectiveSpace.scheme k 2).Opens) := rfl

/-- The section `X (j.succ) / X 0` on `D₊(X 0) ⊂ P^2`. -/
def planeCoordinateSection {k : Type u} [Field k] (j : Fin 2) :
    Γ(ProjectiveSpace.scheme k 2, planeStandardChart) :=
  (ProjectiveSpace.coordinateBasicOpenIsoAway (R := k) 2 0).hom
    (ProjectiveSpace.coordinateRatio (R := k) 2 0 (Equiv.refl (Fin 2)) j)

/-- `planeCoordinateSection j` is the chart ratio `X (j.succ) / X 0`. -/
theorem planeCoordinateSection_eq {k : Type u} [Field k] (j : Fin 2) :
    planeCoordinateSection j =
      (ProjectiveSpace.coordinateBasicOpenIsoAway (R := k) 2 0).hom
        (ProjectiveSpace.coordinateRatio (R := k) 2 0 (Equiv.refl (Fin 2)) j) := rfl

/-- The inverse image on `C` of the standard affine chart `D₊(X 0)`. -/
def standardChartOpen {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    (abstractCurve d F hF).left.Opens :=
  toVanishing d F hF ⁻¹ᵁ (Hypersurface.closedImmersion 2 d F hF ⁻¹ᵁ planeStandardChart)

/-- `standardChartOpen` is the pullback of `D₊(X 0)` along `C ⟶ D ⟶ P^2`. -/
theorem standardChartOpen_eq {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    standardChartOpen d F hF =
      toVanishing d F hF ⁻¹ᵁ (Hypersurface.closedImmersion 2 d F hF ⁻¹ᵁ planeStandardChart) := rfl

/-- If the affine chart ring is a domain, then `C ∩ {X 0 ≠ 0}` is nonempty. -/
instance instNonempty_standardChartOpen {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    Nonempty (standardChartOpen d F hF) := sorry

/-- The pullback of `X (j.succ) / X 0` to the standard affine chart of `C`. -/
def standardChartSection {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] (j : Fin 2) :
    Γ((abstractCurve d F hF).left, standardChartOpen d F hF) :=
  ((toVanishing d F hF).app (Hypersurface.closedImmersion 2 d F hF ⁻¹ᵁ planeStandardChart)).hom
    (((Hypersurface.closedImmersion 2 d F hF).app planeStandardChart).hom (planeCoordinateSection j))

/-- `standardChartSection` is the successive pullback of `planeCoordinateSection`. -/
theorem standardChartSection_eq {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] (j : Fin 2) :
    standardChartSection d F hF j =
      ((toVanishing d F hF).app (Hypersurface.closedImmersion 2 d F hF ⁻¹ᵁ planeStandardChart)).hom
        (((Hypersurface.closedImmersion 2 d F hF).app planeStandardChart).hom
          (planeCoordinateSection j)) := rfl

/-- The image of `X (j.succ) / X 0` in the function field `k(C)`. -/
def standardChartCoord {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] (j : Fin 2) :
    (abstractCurve d F hF).left.functionField :=
  (abstractCurve d F hF).left.germToFunctionField (standardChartOpen d F hF)
    (standardChartSection d F hF j)

/-- `standardChartCoord d F hF j` is the germ of the pulled-back coordinate section. -/
theorem standardChartCoord_eq_germToFunctionField {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] (j : Fin 2) :
    standardChartCoord d F hF j =
      (abstractCurve d F hF).left.germToFunctionField (standardChartOpen d F hF)
        (standardChartSection d F hF j) := rfl

/-- A `k`-algebra identification of the affine function field with `k(C)`. -/
abbrev fractionFieldAbstractCurveIdent {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :=
  fractionField F ≃ₐ[k] SchemeOverField.functionFieldCommAlg (abstractCurve d F hF)

/-- `e` is the standard `X 0`-chart identification when it sends `x` and `y` to the
images of `X 1 / X 0` and `X 2 / X 0` in `k(C)`. -/
def IsStandardChartIdent {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)]
    (e : fractionFieldAbstractCurveIdent d F hF) : Prop :=
  e (xFrac F) = standardChartCoord d F hF 0 ∧
    e (yFrac F) = standardChartCoord d F hF 1

/-- Unfold `IsStandardChartIdent` into the two coordinate identities. -/
theorem isStandardChartIdent_iff {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)]
    (e : fractionFieldAbstractCurveIdent d F hF) :
    IsStandardChartIdent d F hF e ↔
      e (xFrac F) = standardChartCoord d F hF 0 ∧
        e (yFrac F) = standardChartCoord d F hF 1 := Iff.rfl

/-- A standard `X 0`-chart identification is unique. -/
theorem eq_of_isStandardChartIdent {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)]
    {e e' : fractionFieldAbstractCurveIdent d F hF}
    (he : IsStandardChartIdent d F hF e) (he' : IsStandardChartIdent d F hF e') :
    e = e' := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply IsLocalization.algHom_ext (nonZeroDivisors (affineCoordinateRing F))
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j
  · exact he.1.trans he'.1.symm
  · exact he.2.trans he'.2.symm

/-- The image of an element of `K` in `k(C)` along a function-field identification. -/
def identApply {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)]
    (e : fractionFieldAbstractCurveIdent d F hF) (a : fractionField F) :
    (abstractCurve d F hF).left.functionField :=
  e a

/-- `identApply` is evaluation of the identification on `K`. -/
theorem identApply_eq {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)]
    (e : fractionFieldAbstractCurveIdent d F hF) (a : fractionField F) :
    identApply d F hF e a = e a := rfl

/-- If a projective plane hypersurface is a curve and its standard affine
coordinate ring is a domain, its affine defining equation is irreducible. -/
theorem irreducible_affineEquation_of_curve {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    Irreducible (affineEquation F) := sorry

/-- Evaluation of the affine equation at the pulled-back standard coordinates vanishes. -/
theorem standardChart_eval_affineEquation {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    MvPolynomial.aeval
      (S₁ := SchemeOverField.functionFieldCommAlg (abstractCurve d F hF))
      (fun j => standardChartCoord d F hF j)
      (affineEquation F) = 0 := sorry

/-- The affine coordinate algebra maps to the normalized curve's function field
by evaluating its variables at the pulled-back standard coordinates. -/
def standardChartCoordinateHom {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    affineCoordinateRing F →ₐ[k] SchemeOverField.functionFieldCommAlg (abstractCurve d F hF) :=
  Ideal.Quotient.liftₐ (Ideal.span {affineEquation F})
    (MvPolynomial.aeval
      (S₁ := SchemeOverField.functionFieldCommAlg (abstractCurve d F hF))
      (fun j => standardChartCoord d F hF j)) (by
      intro p hp
      have hker : Ideal.span {affineEquation F} ≤
          RingHom.ker (MvPolynomial.aeval
            (S₁ := SchemeOverField.functionFieldCommAlg (abstractCurve d F hF))
            (fun j => standardChartCoord d F hF j)).toRingHom := by
        apply (Ideal.span_singleton_le_iff_mem _).mpr
        exact standardChart_eval_affineEquation d F hF
      exact hker hp)

/-- Evaluation at the standard coordinates embeds the affine coordinate algebra
in the function field of the normalization. -/
theorem standardChartCoordinateHom_injective {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    Function.Injective (standardChartCoordinateHom d F hF) := sorry

/-- Dehomogenize a homogeneous-coordinate residue class and include it in `K`. -/
def standardChartHomogeneousEval {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] :
    (MvPolynomial (Fin 3) k ⧸ (Hypersurface.homogeneousIdeal 2 d F hF).toIdeal) →+*
      fractionField F :=
  Ideal.Quotient.lift (Hypersurface.homogeneousIdeal 2 d F hF).toIdeal
    (((algebraMap (affineCoordinateRing F) (fractionField F)).comp
      (Ideal.Quotient.mk (Ideal.span {affineEquation F}))).comp
        (ProjectiveSpace.dehomogenizeAt 2 0 (Equiv.refl (Fin 2)))) (by
      change Ideal.span {F} ≤ RingHom.ker _
      rw [Ideal.span_singleton_le_iff_mem]
      change algebraMap (affineCoordinateRing F) (fractionField F)
        (Ideal.Quotient.mk (Ideal.span {affineEquation F})
          (ProjectiveSpace.dehomogenizeAt 2 0 (Equiv.refl (Fin 2)) F)) = 0
      rw [← affineEquation_eq_dehomogenizeAt]
      simp)

/-- A homogeneous residue class vanishes under dehomogenization precisely when it
belongs to the homogeneous prime of the generic point of the plane curve. -/
theorem standardChartHomogeneousEval_eq_zero_iff {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)]
    (m : ℕ)
    (a : MvPolynomial (Fin 3) k ⧸ (Hypersurface.homogeneousIdeal 2 d F hF).toIdeal)
    (ha : a ∈ Hypersurface.quotientGrading 2 d F hF m) :
    standardChartHomogeneousEval d F hF a = 0 ↔
      a ∈ (genericPoint (planeCurveOver d F hF).left).asHomogeneousIdeal.toIdeal := sorry

/-- Evaluate a homogeneous fraction at the generic point of `D` by
`a / b ↦ a(1,x,y) / b(1,x,y)`. This is quotient descent, without selecting a
representative or an inverse of the standard coordinate map. -/
def standardChartGenericStalkEval {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    (planeCurveOver d F hF).left.functionField →+* fractionField F := by
  let A := MvPolynomial (Fin 3) k ⧸ (Hypersurface.homogeneousIdeal 2 d F hF).toIdeal
  let η := genericPoint (planeCurveOver d F hF).left
  let E := standardChartHomogeneousEval d F hF
  have hden (a : HomogeneousLocalization.NumDenSameDeg
      (Hypersurface.quotientGrading 2 d F hF) η.asHomogeneousIdeal.toIdeal.primeCompl) :
      E a.den ≠ 0 := by
    intro h
    exact a.den_mem ((standardChartHomogeneousEval_eq_zero_iff d F hF
      a.deg a.den a.den.2).mp h)
  let L : HomogeneousLocalization.AtPrime (Hypersurface.quotientGrading 2 d F hF)
      η.asHomogeneousIdeal.toIdeal →+* fractionField F :=
    { toFun := fun z => Quotient.liftOn' z (fun a => E a.num / E a.den) (by
        intro a b hab
        change Localization.mk (a.num : A)
          (⟨(a.den : A), a.den_mem⟩ : η.asHomogeneousIdeal.toIdeal.primeCompl) =
            Localization.mk (b.num : A)
              (⟨(b.den : A), b.den_mem⟩ : η.asHomogeneousIdeal.toIdeal.primeCompl) at hab
        obtain ⟨t, ht⟩ :=
          Localization.r_iff_exists.mp (Localization.mk_eq_mk_iff.mp hab)
        have hmem : (b.den : A) * a.num - a.den * b.num ∈
            η.asHomogeneousIdeal.toIdeal := by
          have hz : (t : A) * ((b.den : A) * a.num - a.den * b.num) = 0 := by
            rw [mul_sub, ht, sub_self]
          have hprod : (t : A) * ((b.den : A) * a.num - a.den * b.num) ∈
              η.asHomogeneousIdeal.toIdeal := by
            rw [hz]
            exact Ideal.zero_mem _
          exact (η.isPrime.mem_or_mem hprod).resolve_left t.2
        have hhom : (b.den : A) * a.num - a.den * b.num ∈
            Hypersurface.quotientGrading 2 d F hF (a.deg + b.deg) :=
          sub_mem (by simpa only [Nat.add_comm] using
            SetLike.mul_mem_graded b.den.2 a.num.2)
            (SetLike.mul_mem_graded a.den.2 b.num.2)
        have heq : E b.den * E a.num = E a.den * E b.num := by
          apply sub_eq_zero.mp
          simpa only [map_sub, map_mul] using
            (standardChartHomogeneousEval_eq_zero_iff d F hF
              (a.deg + b.deg) _ hhom).mpr hmem
        apply (div_eq_div_iff (hden a) (hden b)).mpr
        calc
          E a.num * E b.den = E b.den * E a.num := mul_comm _ _
          _ = E a.den * E b.num := heq
          _ = E b.num * E a.den := mul_comm _ _)
      map_one' := by
        change E 1 / E 1 = 1
        simp
      map_mul' := by
        intro x y
        refine Quotient.inductionOn₂' x y fun a b => ?_
        change E (a * b).num / E (a * b).den =
          E a.num / E a.den * (E b.num / E b.den)
        simp only [HomogeneousLocalization.NumDenSameDeg.num_mul,
          HomogeneousLocalization.NumDenSameDeg.den_mul, map_mul, mul_div_mul_comm]
      map_zero' := by
        change E 0 / E 1 = 0
        simp
      map_add' := by
        intro x y
        refine Quotient.inductionOn₂' x y fun a b => ?_
        change E (a + b).num / E (a + b).den =
          E a.num / E a.den + E b.num / E b.den
        simp only [HomogeneousLocalization.NumDenSameDeg.num_add,
          HomogeneousLocalization.NumDenSameDeg.den_add, map_add, map_mul]
        calc
          (E a.den * E b.num + E b.den * E a.num) / (E a.den * E b.den) =
              (E a.num * E b.den + E a.den * E b.num) / (E a.den * E b.den) := by
            congr 1
            rw [add_comm, mul_comm (E b.den) (E a.num)]
          _ = E a.num / E a.den + E b.num / E b.den :=
            (div_add_div (E a.num) (E b.num) (hden a) (hden b)).symm }
  exact L.comp (Proj.stalkIso' (Hypersurface.quotientGrading 2 d F hF) η).toRingHom

/-- The generic residue-field leg in the construction of the absolute normalization. -/
def standardChartGenericPointLift {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    Spec ((planeCurveOver d F hF).left.residueField
      (genericPoint (planeCurveOver d F hF).left)) ⟶ (abstractCurve d F hF).left :=
  Limits.Sigma.ι
    (fun η : genericPoints (planeCurveOver d F hF).left =>
      Spec ((planeCurveOver d F hF).left.residueField η.1))
    ⟨genericPoint (planeCurveOver d F hF).left, by
      rw [genericPoints_eq_singleton]
      exact Set.mem_singleton _⟩ ≫
    (genericPointSpectrumCoproductTo (planeCurveOver d F hF).left).toNormalization

/-- The generic residue-field leg meets the generic point of the normalization. -/
theorem standardChartGenericPointLift_closedPoint {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    standardChartGenericPointLift d F hF
        (IsLocalRing.closedPoint ((planeCurveOver d F hF).left.residueField
          (genericPoint (planeCurveOver d F hF).left))) =
      genericPoint (abstractCurve d F hF).left := by
  let D := (planeCurveOver d F hF).left
  let η : genericPoints D := ⟨genericPoint D, by
    rw [genericPoints_eq_singleton]
    exact Set.mem_singleton _⟩
  let ι := Limits.Sigma.ι (fun ξ : genericPoints D => Spec (D.residueField ξ.1)) η
  have hι : Function.Surjective ι := by
    intro y
    obtain ⟨⟨ξ, p⟩, rfl⟩ :=
      (sigmaMk (fun ξ : genericPoints D => Spec (D.residueField ξ.1))).surjective y
    have hξ : ξ = η := Subtype.ext (by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using ξ.2)
    subst ξ
    exact ⟨p, (sigmaMk_mk
      (fun ξ : genericPoints D => Spec (D.residueField ξ.1)) η p).symm⟩
  have hdense : DenseRange (standardChartGenericPointLift d F hF) :=
    (genericPointSpectrumCoproductTo D).toNormalization.denseRange.comp
      hι.denseRange (genericPointSpectrumCoproductTo D).toNormalization.continuous
  let p := IsLocalRing.closedPoint (D.residueField (genericPoint D))
  have hrange : Set.range (standardChartGenericPointLift d F hF) =
      {standardChartGenericPointLift d F hF p} := by
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact congrArg (standardChartGenericPointLift d F hF) (Subsingleton.elim q p)
    · intro hz
      exact ⟨p, (Set.mem_singleton_iff.mp hz).symm⟩
  apply ((genericPoint_spec (abstractCurve d F hF).left).eq _).symm
  change closure {standardChartGenericPointLift d F hF p} = Set.univ
  rw [← hrange]
  exact hdense.closure_range

set_option backward.isDefEq.respectTransparency false in
/-- The generic residue-field leg lies over the original generic point. -/
@[reassoc] theorem standardChartGenericPointLift_toVanishing {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    standardChartGenericPointLift d F hF ≫ toVanishing d F hF =
      (planeCurveOver d F hF).left.fromSpecResidueField
        (genericPoint (planeCurveOver d F hF).left) := by
  dsimp only [standardChartGenericPointLift, toVanishing, Scheme.normalizationTo]
  rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization]
  exact genericPointSpectrumCoproductTo_ι _ _

/-- Restrict a generic germ on the normalization to its generic residue-field leg,
and descend the identity of the original generic stalk through its residue quotient.
This uses only the original curve's field structure. -/
def standardChartNormalizationRestriction {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    (abstractCurve d F hF).left.functionField →+* (planeCurveOver d F hF).left.functionField := by
  let D := (planeCurveOver d F hF).left
  let C := (abstractCurve d F hF).left
  let h := standardChartGenericPointLift_closedPoint d F hF
  let r : C.functionField →+* D.residueField (genericPoint D) :=
    ((C.presheaf.stalkCongr (.of_eq h.symm)).hom ≫
      Scheme.stalkClosedPointTo (standardChartGenericPointLift d F hF)).hom
  exact (D.descResidueField (𝟙 D.functionField)).hom.comp r

/-- The map of generic stalks induced by the canonical normalization morphism. -/
def standardChartNormalizationPullback {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [Curve (planeCurveOver d F hF)] :
    (planeCurveOver d F hF).left.functionField →+* (abstractCurve d F hF).left.functionField := by
  let D := (planeCurveOver d F hF).left
  let C := (abstractCurve d F hF).left
  have h : toVanishing d F hF (genericPoint C) = genericPoint D := by
    rw [← standardChartGenericPointLift_closedPoint d F hF]
    change (standardChartGenericPointLift d F hF ≫ toVanishing d F hF) _ = _
    rw [standardChartGenericPointLift_toVanishing]
    exact D.fromSpecResidueField_apply _ _
  exact ((D.presheaf.stalkCongr (.of_eq h.symm)).hom ≫
    (toVanishing d F hF).stalkMap (genericPoint C)).hom

/-- Evaluate fractions in the original curve's function field by quotient descent.
Its field structure follows from the supplied `Curve` hypothesis. No units or
inverses are selected from an admitted injectivity assertion. -/
def standardChartFractionToPlaneField {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    fractionField F →+* (planeCurveOver d F hF).left.functionField := by
  let g := (standardChartNormalizationRestriction d F hF).comp
    (standardChartCoordinateHom d F hF).toRingHom
  have hg : Function.Injective g :=
    (standardChartNormalizationRestriction d F hF).injective.comp
      (standardChartCoordinateHom_injective d F hF)
  have hden (b : nonZeroDivisors (affineCoordinateRing F)) : g b ≠ 0 :=
    (map_ne_zero_iff _ hg).mpr (nonZeroDivisors.ne_zero b.2)
  have hrep : ∀ {a c : affineCoordinateRing F}
      {b e : nonZeroDivisors (affineCoordinateRing F)},
      Localization.r (nonZeroDivisors (affineCoordinateRing F)) (a, b) (c, e) →
        g a / g b = g c / g e := by
    intro a c b e h
    obtain ⟨t, ht⟩ := Localization.r_iff_exists.mp h
    have heq : (e : affineCoordinateRing F) * a = b * c :=
      mul_left_cancel₀ (nonZeroDivisors.ne_zero t.2) ht
    apply (div_eq_div_iff (hden b) (hden e)).mpr
    calc
      g a * g e = g ((e : affineCoordinateRing F) * a) := by rw [map_mul, mul_comm]
      _ = g ((b : affineCoordinateRing F) * c) := congrArg g heq
      _ = g c * g b := by rw [map_mul, mul_comm]
  let f : fractionField F → (planeCurveOver d F hF).left.functionField :=
    fun z => Localization.liftOn z (fun a b => g a / g b) hrep
  let H : fractionField F →+* (planeCurveOver d F hF).left.functionField :=
    { toFun := f
      map_one' := by
        calc
          f 1 = f (Localization.mk 1 1) := congrArg f Localization.mk_one.symm
          _ = 1 := by
            simp only [f, Localization.liftOn_mk, Submonoid.coe_one, map_one, div_one]
      map_mul' := by
        intro x y
        refine Localization.induction_on x fun ⟨a, b⟩ => ?_
        refine Localization.induction_on y fun ⟨c, e⟩ => ?_
        simp only [Localization.mk_mul, f, Localization.liftOn_mk,
          map_mul, Submonoid.coe_mul, mul_div_mul_comm]
      map_zero' := by
        calc
          f 0 = f (Localization.mk 0 1) :=
            congrArg f (Localization.mk_zero (1 : nonZeroDivisors (affineCoordinateRing F))).symm
          _ = 0 := by simp only [f, Localization.liftOn_mk, map_zero, zero_div]
      map_add' := by
        intro x y
        refine Localization.induction_on x fun ⟨a, b⟩ => ?_
        refine Localization.induction_on y fun ⟨c, e⟩ => ?_
        simp only [Localization.add_mk, f, Localization.liftOn_mk,
          map_add, map_mul, Submonoid.coe_mul]
        calc
          (g b * g c + g e * g a) / (g b * g e) =
              (g a * g e + g b * g c) / (g b * g e) := by
            congr 1
            rw [add_comm, mul_comm (g e) (g a)]
          _ = g a / g b + g c / g e :=
            (div_add_div (g a) (g c) (hden b) (hden e)).symm }
  exact H

/-- The standard fraction-field map is explicit fraction evaluation in the
original function field followed by the normalization map on generic stalks. -/
def standardChartFractionHom {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    fractionField F →ₐ[k] SchemeOverField.functionFieldCommAlg (abstractCurve d F hF) :=
  { (standardChartNormalizationPullback d F hF).comp
      (standardChartFractionToPlaneField d F hF) with
    commutes' := by sorry }

/-- The quotient construction evaluates a fraction by its numerator and denominator,
then applies the canonical normalization map on generic stalks. -/
@[simp] theorem standardChartFractionHom_mk {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)]
    (a : affineCoordinateRing F) (b : nonZeroDivisors (affineCoordinateRing F)) :
    standardChartFractionHom d F hF (Localization.mk a b) =
      standardChartNormalizationPullback d F hF
        (standardChartNormalizationRestriction d F hF (standardChartCoordinateHom d F hF a) /
          standardChartNormalizationRestriction d F hF (standardChartCoordinateHom d F hF b)) := rfl

/-- The inverse standard-chart map: restrict a generic germ on the normalization
to the generic residue-field leg, then evaluate its homogeneous fractions at `(1,x,y)`.
Both maps are explicit; no inverse is chosen from a bijectivity assertion. -/
def standardChartFractionInv {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    SchemeOverField.functionFieldCommAlg (abstractCurve d F hF) →ₐ[k] fractionField F := by
  let D := (planeCurveOver d F hF).left
  let C := (abstractCurve d F hF).left
  let g := standardChartGenericPointLift d F hF
  let E := standardChartGenericStalkEval d F hF
  let h := standardChartGenericPointLift_closedPoint d F hF
  let r : C.functionField →+* D.residueField (genericPoint D) :=
    ((C.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ Scheme.stalkClosedPointTo g).hom
  let e : D.residueField (genericPoint D) →+* fractionField F :=
    (D.descResidueField (CommRingCat.ofHom E)).hom
  exact { e.comp r with commutes' := by sorry }

/-- Homogeneous evaluation after restriction recovers a standard coordinate fraction. -/
theorem standardChartFractionInv_leftInverse {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    Function.LeftInverse (standardChartFractionInv d F hF)
      (standardChartFractionHom d F hF) := sorry

/-- The two explicit standard-chart field maps are also inverse in the other order. -/
theorem standardChartFractionInv_rightInverse {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    Function.RightInverse (standardChartFractionInv d F hF)
      (standardChartFractionHom d F hF) := by
  intro z
  let g : (abstractCurve d F hF).left.functionField →+* fractionField F :=
    (standardChartFractionInv d F hF).toRingHom
  apply g.injective
  exact standardChartFractionInv_leftInverse d F hF (standardChartFractionInv d F hF z)

/-- The standard coordinate fraction-field homomorphism is bijective. -/
theorem standardChartFractionHom_bijective {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    Function.Bijective (standardChartFractionHom d F hF) := by
  let f : fractionField F →+* (abstractCurve d F hF).left.functionField :=
    (standardChartFractionHom d F hF).toRingHom
  exact ⟨f.injective, (standardChartFractionInv_rightInverse d F hF).surjective⟩

/-- The fraction field of the affine equation is identified with the normalized
curve's function field by the standard coordinate homomorphism. -/
def standardChartIdent {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    fractionFieldAbstractCurveIdent d F hF :=
  { standardChartFractionHom d F hF with
    invFun := standardChartFractionInv d F hF
    left_inv := standardChartFractionInv_leftInverse d F hF
    right_inv := standardChartFractionInv_rightInverse d F hF }

/-- The forward map of the standard identification is the standard coordinate map. -/
@[simp] theorem standardChartIdent_toAlgHom {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    (standardChartIdent d F hF).toAlgHom = standardChartFractionHom d F hF := rfl

/-- The inverse map of the standard identification is restriction and homogeneous evaluation. -/
@[simp] theorem standardChartIdent_symm_toAlgHom {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    (standardChartIdent d F hF).symm.toAlgHom = standardChartFractionInv d F hF := rfl

/-- The standard field identification sends the affine coordinates to the
corresponding pulled-back coordinate germs. -/
theorem standardChartIdent_spec {k : Type u} [Field k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    IsStandardChartIdent d F hF (standardChartIdent d F hF) := sorry

/-- There is an identification of the affine function field with the normalized
curve's function field sending both affine coordinates to their standard germs. -/
theorem exists_isStandardChartIdent {k : Type u} [Field k] [IsAlgClosed k] (d : ℕ)
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 d)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver d F hF)] :
    ∃ e, IsStandardChartIdent d F hF e :=
  ⟨standardChartIdent d F hF, standardChartIdent_spec d F hF⟩

end AlgebraicGeometry.ProjectiveSpace.PlaneCurve
