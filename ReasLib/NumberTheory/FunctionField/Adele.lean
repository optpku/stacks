module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ClosedPoint
public import ReasLib.NumberTheory.FunctionField.Adeles

/-!
# Function-field adeles of a smooth projective curve

Local completions `K_v` and integers `O_v` at closed points of a geometrically
irreducible smooth projective curve, together with the restricted product
`A = Πʳ_v K_v` and the integral adeles `O = Π_v O_v`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open IsDedekindDomain Matrix
open scoped RestrictedProduct

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)

section PlaceCenterDiagram

attribute [local instance] functionFieldAlgebra

/-- Constants in a place, with their specified embedding into the function field.
This restriction uses the defining containment, without choosing any preimages. -/
def placeConstants [Variety X] (v : FunctionField.Place k X.left.functionField) :
    k →+* v.valuationSubring :=
  (algebraMap k X.left.functionField).codRestrict _ v.containsConstants

@[simp] theorem placeConstants_coe [Variety X]
    (v : FunctionField.Place k X.left.functionField) (a : k) :
    (placeConstants X v a : X.left.functionField) = functionFieldAlgebraMap X a := rfl

/-- The canonical diagram whose lifts are centers of a place on `X`.
Its construction needs neither properness nor a rational parameter. -/
def placeValuativeCommSq [Variety X]
    (v : FunctionField.Place k X.left.functionField) : ValuativeCommSq X.hom where
  R := v.valuationSubring
  K := X.left.functionField
  i₁ := X.left.fromSpecStalk (genericPoint X.left)
  i₂ := Spec.map (CommRingCat.ofHom (placeConstants X v))
  commSq := ⟨by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq,
      ← Spec.map_comp, ← Spec.map_comp]
    rfl⟩

/-- Separatedness makes a center lift unique, independently of its existence. -/
theorem placeValuativeCommSq_lift_subsingleton [Variety X]
    (v : FunctionField.Place k X.left.functionField) :
    Subsingleton (placeValuativeCommSq X v).commSq.LiftStruct :=
  IsSeparated.valuativeCriterion X.hom (placeValuativeCommSq X v)

end PlaceCenterDiagram

/-- The stalk of a smooth curve at a closed point is a discrete valuation ring. -/
instance instIsDiscreteValuationRing_closedPointStalk [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) :
    IsDiscreteValuationRing (X.left.presheaf.stalk v.1) := by
  obtain ⟨U, hvU, hU⟩ :=
    (Scheme.Hom.regular_of_smooth_over_field X.hom).out v.1
  letI : IsRegularRing Γ(X.left, (U : X.left.Opens)) := hU
  letI : Algebra Γ(X.left, (U : X.left.Opens)) (X.left.presheaf.stalk v.1) :=
    TopCat.Presheaf.algebra_section_stalk X.left.presheaf ⟨v.1, hvU⟩
  let p := U.2.primeIdealOf ⟨v.1, hvU⟩
  letI : IsLocalization.AtPrime (X.left.presheaf.stalk v.1) p.asIdeal :=
    U.2.isLocalization_stalk ⟨v.1, hvU⟩
  haveI : IsRegularLocalRing (X.left.presheaf.stalk v.1) :=
    IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv p.asIdeal.primeCompl
        (Localization.AtPrime p.asIdeal) (X.left.presheaf.stalk v.1)).toRingEquiv
  apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
  have hdim := (IsRegularLocalRing.iff_finrank_cotangentSpace
    (X.left.presheaf.stalk v.1)).mp inferInstance
  rw [Curve.ClosedPoint.ringKrullDim_stalk_eq_one X v.1 v.2] at hdim
  exact_mod_cast hdim

/-- The stalk of a smooth curve at a closed point is a Dedekind domain. -/
instance instIsDedekindDomain_closedPointStalk [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) :
    IsDedekindDomain (X.left.presheaf.stalk v.1) := by
  -- A DVR is a PID; use mathlib's canonical PID-to-Dedekind instance.
  infer_instance

/-- The height-one prime of the local ring at a closed point of a smooth curve. -/
def place [Curve X] [Smooth X.hom] (v : closedPoints X.left) :
    HeightOneSpectrum (X.left.presheaf.stalk v.1) :=
  IsDiscreteValuationRing.maximalIdeal (X.left.presheaf.stalk v.1)

/-- `place X v` is the maximal ideal of the stalk at `v`. -/
theorem place_asIdeal [Curve X] [Smooth X.hom] (v : closedPoints X.left) :
    (place X v).asIdeal = IsLocalRing.maximalIdeal (X.left.presheaf.stalk v.1) := rfl

/-- The place at a closed point is a nonzero ideal. -/
theorem place_ne_bot [Curve X] [Smooth X.hom] (v : closedPoints X.left) :
    (place X v).asIdeal ≠ ⊥ := (place X v).ne_bot

/-- The canonical stalk map is a bijection onto its image in the function field. -/
theorem closedPointStalk_rangeRestrict_bijective [IsIntegral X.left]
    (v : closedPoints X.left) :
    Function.Bijective
      (algebraMap (X.left.presheaf.stalk v.1) X.left.functionField).rangeRestrict := by
  constructor
  · intro a b h
    exact IsFractionRing.injective (X.left.presheaf.stalk v.1) X.left.functionField
      (congrArg Subtype.val h)
  · exact RingHom.rangeRestrict_surjective _

/-- The place of `k(X) / k` at a closed point. Its subring is explicitly the
image of the stalk in `k(X)`, with the scalar structure induced by the structure
morphism of `X`. No rational parameter or choice of a valuation center is involved. -/
def closedPointPlace [Curve X] [Smooth X.hom] (v : closedPoints X.left) :
    @FunctionField.Place k X.left.functionField _ _ (functionFieldAlgebra X) := by
  letI : Algebra k X.left.functionField := functionFieldAlgebra X
  exact {
    valuationSubring :=
      { (algebraMap (X.left.presheaf.stalk v.1) X.left.functionField).range with
        mem_or_inv_mem' := ValuationRing.isInteger_or_isInteger (X.left.presheaf.stalk v.1) }
    containsConstants := by
      intro x
      let h := (genericPoint_spec X.left).specializes (Set.mem_univ v.1)
      have heq :
          algebraMap (X.left.presheaf.stalk v.1) X.left.functionField
            ((X.hom.stalkMap v.1).hom
              ((StructureSheaf.toStalk k (X.hom v.1)).hom x)) =
            functionFieldAlgebraMap X x := by
        change X.left.presheaf.stalkSpecializes h
          (X.hom.stalkMap v.1 ((StructureSheaf.toStalk k (X.hom v.1)).hom x)) = _
        rw [← X.hom.stalkSpecializes_stalkMap_apply (genericPoint X.left) v.1 h]
        have ht := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
          (StructureSheaf.toStalk_stalkSpecializes (R := k)
            (X.hom.base.hom.map_specializes h))) x
        exact congrArg (X.hom.stalkMap (genericPoint X.left)) ht
      exact ⟨_, heq⟩
    isDiscreteValuationRing := by
      exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
        (RingEquiv.ofBijective
          (algebraMap (X.left.presheaf.stalk v.1) X.left.functionField).rangeRestrict
          (closedPointStalk_rangeRestrict_bijective X v)) }

/-- The valuation subring attached to a closed point is exactly the image of
its stalk in the function field. This characterizes the forward comparison
without selecting a point from an existence theorem. -/
theorem mem_closedPointPlace_iff [Curve X] [Smooth X.hom] (v : closedPoints X.left)
    (f : X.left.functionField) :
    letI : Algebra k X.left.functionField := functionFieldAlgebra X
    f ∈ (closedPointPlace X v).valuationSubring ↔
      ∃ a : X.left.presheaf.stalk v.1,
        algebraMap (X.left.presheaf.stalk v.1) X.left.functionField a = f := Iff.rfl

section ClosedPointComparison

attribute [local instance] functionFieldAlgebra

/-- The stalk is canonically isomorphic to the valuation subring of its place.
The bijectivity certificate is proved from the fraction-ring embedding. -/
def closedPointStalkEquiv [Curve X] [Smooth X.hom] (v : closedPoints X.left) :
    X.left.presheaf.stalk v.1 ≃+* (closedPointPlace X v).valuationSubring :=
  RingEquiv.ofBijective
    (algebraMap (X.left.presheaf.stalk v.1) X.left.functionField).rangeRestrict
    (closedPointStalk_rangeRestrict_bijective X v)

/-- The stalk comparison is the original embedding into the function field. -/
@[simp] theorem closedPointStalkEquiv_apply [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) (a : X.left.presheaf.stalk v.1) :
    (closedPointStalkEquiv X v a : X.left.functionField) =
      algebraMap (X.left.presheaf.stalk v.1) X.left.functionField a := rfl

/-- The canonical map from the spectrum of the place ring back to the curve.
It is induced by the proved stalk equivalence and the canonical stalk morphism. -/
def closedPointCenterMap [Curve X] [Smooth X.hom] (v : closedPoints X.left) :
    Spec (CommRingCat.of (closedPointPlace X v).valuationSubring) ⟶ X.left :=
  Spec.map (CommRingCat.ofHom (closedPointStalkEquiv X v).toRingHom) ≫
    X.left.fromSpecStalk v.1

/-- On the generic point the closed-point center map is the original function-field map. -/
theorem closedPointCenterMap_generic [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) :
    Spec.map (CommRingCat.ofHom
        (algebraMap (closedPointPlace X v).valuationSubring X.left.functionField)) ≫
      closedPointCenterMap X v = X.left.fromSpecStalk (genericPoint X.left) := by
  rw [closedPointCenterMap, ← Spec.map_comp_assoc]
  have h : CommRingCat.ofHom (closedPointStalkEquiv X v).toRingHom ≫
      CommRingCat.ofHom
        (algebraMap (closedPointPlace X v).valuationSubring X.left.functionField) =
      CommRingCat.ofHom
        (algebraMap (X.left.presheaf.stalk v.1) X.left.functionField) := by
    rfl
  rw [h]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec X.left).specializes (Set.mem_univ v.1))

/-- The closed point of the place ring maps to the specified closed point of the curve. -/
@[simp] theorem closedPointCenterMap_closedPoint [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) :
    closedPointCenterMap X v
      (IsLocalRing.closedPoint (closedPointPlace X v).valuationSubring) = v.1 := by
  letI : IsLocalHom (closedPointStalkEquiv X v).toRingHom :=
    IsLocalHom.of_surjective _ (closedPointStalkEquiv X v).surjective
  change X.left.fromSpecStalk v.1
    (PrimeSpectrum.comap (closedPointStalkEquiv X v).toRingHom
      (IsLocalRing.closedPoint (closedPointPlace X v).valuationSubring)) = v.1
  rw [IsLocalRing.comap_closedPoint, Scheme.fromSpecStalk_closedPoint]

/-- The closed-point center map respects the given structure morphism to `Spec k`. -/
theorem closedPointCenterMap_over [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) :
    closedPointCenterMap X v ≫ X.hom =
      (placeValuativeCommSq X (closedPointPlace X v)).i₂ := by
  change _ = Spec.map (CommRingCat.ofHom (placeConstants X (closedPointPlace X v)))
  rw [closedPointCenterMap, Category.assoc,
    ← Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.fromSpecStalk_eq,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  change algebraMap (X.left.presheaf.stalk v.1) X.left.functionField
    ((X.hom.stalkMap v.1).hom
      ((StructureSheaf.toStalk k (X.hom v.1)).hom a)) = functionFieldAlgebraMap X a
  let h := (genericPoint_spec X.left).specializes (Set.mem_univ v.1)
  change X.left.presheaf.stalkSpecializes h
    (X.hom.stalkMap v.1 ((StructureSheaf.toStalk k (X.hom v.1)).hom a)) = _
  rw [← X.hom.stalkSpecializes_stalkMap_apply (genericPoint X.left) v.1 h]
  have ht := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
    (StructureSheaf.toStalk_stalkSpecializes (R := k)
      (X.hom.base.hom.map_specializes h))) a
  exact congrArg (X.hom.stalkMap (genericPoint X.left)) ht

/-- A closed point supplies an explicit center lift for its place. -/
def closedPointCenterLift [Curve X] [Smooth X.hom] (v : closedPoints X.left) :
    (placeValuativeCommSq X (closedPointPlace X v)).commSq.LiftStruct where
  l := closedPointCenterMap X v
  fac_left := closedPointCenterMap_generic X v
  fac_right := closedPointCenterMap_over X v

/-- Any center lift of a place already coming from a closed point recovers that point. -/
theorem closedPointCenterLift_point [Curve X] [Smooth X.hom]
    (v : FunctionField.Place k X.left.functionField) (x : closedPoints X.left)
    (hx : closedPointPlace X x = v)
    (L : (placeValuativeCommSq X v).commSq.LiftStruct) :
    L.l (IsLocalRing.closedPoint v.valuationSubring) = x.1 := by
  subst v
  have h := @Subsingleton.elim _ (placeValuativeCommSq_lift_subsingleton X _)
    L (closedPointCenterLift X x)
  rw [h]
  exact closedPointCenterMap_closedPoint X x

/-- Distinct closed points give distinct places; properness is needed only for surjectivity. -/
theorem closedPointPlace_injective [Curve X] [Smooth X.hom] :
    Function.Injective (closedPointPlace X) := by
  intro x y h
  apply Subtype.ext
  exact (closedPointCenterMap_closedPoint X x).symm.trans
    (closedPointCenterLift_point X (closedPointPlace X x) y h.symm
      (closedPointCenterLift X x))

/-- Normalized additive orders on DVRs are preserved by ring isomorphisms. -/
theorem closedPointPlace_addVal_map {A B : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] (e : A ≃+* B) (a : A) :
    IsDiscreteValuationRing.addVal B (e a) = IsDiscreteValuationRing.addVal A a := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, z, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  rw [IsDiscreteValuationRing.addVal_def' z hπ n]
  have h := IsDiscreteValuationRing.addVal_def' (Units.map e.toMonoidHom z)
    ((MulEquiv.irreducible_iff e).mpr hπ) n
  change IsDiscreteValuationRing.addVal B (e (z : A) * e π ^ n) = (n : ℕ∞) at h
  simpa only [map_mul, map_pow] using h

/-- The normalized integer valuations agree under the canonical stalk comparison. -/
theorem closedPointPlace_intValuation [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) (a : X.left.presheaf.stalk v.1) :
    letI := (closedPointPlace X v).isDiscreteValuationRing
    (FunctionField.Place.maximalIdeal k X.left.functionField (closedPointPlace X v)).intValuation
        (closedPointStalkEquiv X v a) = (place X v).intValuation a := by
  letI := (closedPointPlace X v).isDiscreteValuationRing
  change (IsDiscreteValuationRing.maximalIdeal _).intValuation _ =
    (IsDiscreteValuationRing.maximalIdeal _).intValuation _
  rw [IsDiscreteValuationRing.intValuation_maximalIdeal,
    IsDiscreteValuationRing.intValuation_maximalIdeal,
    closedPointPlace_addVal_map (closedPointStalkEquiv X v)]

/-- The two presentations give the same normalized valuation on the function field. -/
theorem closedPointPlace_valuation [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) :
    letI := (closedPointPlace X v).isDiscreteValuationRing
    (FunctionField.Place.maximalIdeal k X.left.functionField (closedPointPlace X v)).valuation
        X.left.functionField = (place X v).valuation X.left.functionField := by
  letI := (closedPointPlace X v).isDiscreteValuationRing
  ext f
  obtain ⟨a, b, hb, rfl⟩ :=
    IsFractionRing.div_surjective (X.left.presheaf.stalk v.1) f
  have hmap (a : X.left.presheaf.stalk v.1) :
      algebraMap (closedPointPlace X v).valuationSubring X.left.functionField
        (closedPointStalkEquiv X v a) =
      algebraMap (X.left.presheaf.stalk v.1) X.left.functionField a := rfl
  rw [map_div₀, map_div₀, ← hmap a, ← hmap b,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap,
    closedPointPlace_intValuation, closedPointPlace_intValuation, hmap a, hmap b,
    HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]

end ClosedPointComparison

/-- The completion `K_v` of the function field at a closed point. -/
abbrev completion [Curve X] [Smooth X.hom] (v : closedPoints X.left) :=
  (place X v).adicCompletion X.left.functionField

/-- `completion X v` is the adic completion of `k(X)` at `place X v`. -/
theorem completion_eq [Curve X] [Smooth X.hom] (v : closedPoints X.left) :
    completion X v = (place X v).adicCompletion X.left.functionField := sorry

/-- The integer ring `O_v` in the local completion `K_v`. -/
abbrev completionIntegers [Curve X] [Smooth X.hom] (v : closedPoints X.left) :=
  (place X v).adicCompletionIntegers X.left.functionField

/-- Membership in `O_v` is the valuation inequality `Valued.v x ≤ 1`. -/
theorem mem_completionIntegers [Curve X] [Smooth X.hom] (v : closedPoints X.left)
    (x : completion X v) :
    x ∈ completionIntegers X v ↔ Valued.v x ≤ 1 := Iff.rfl

section ClosedPointCompletionComparison

attribute [local instance] functionFieldAlgebra FunctionField.Place.isDiscreteValuationRing

/-- The maximal-ideal completion of the valuation subring at a closed point.
This is the intrinsic adic completion, without a chosen rational parameter. -/
abbrev closedPointPlaceCompletion [Curve X] [Smooth X.hom] (v : closedPoints X.left) :=
  (FunctionField.Place.maximalIdeal k X.left.functionField (closedPointPlace X v)).adicCompletion
    X.left.functionField

/-- The integer subring of the intrinsic place completion. -/
abbrev closedPointPlaceCompletionIntegers [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) :=
  (FunctionField.Place.maximalIdeal k X.left.functionField (closedPointPlace X v)).adicCompletionIntegers
    X.left.functionField

/-- Compatibility with the place-completion facade when a rational presentation is supplied.
The intrinsic completion and its comparison do not require that presentation. -/
theorem closedPointPlaceCompletion_eq [Curve X] [Smooth X.hom]
    [Algebra (RatFunc k) X.left.functionField]
    [IsScalarTower k (RatFunc k) X.left.functionField]
    [FunctionField k X.left.functionField] (v : closedPoints X.left) :
    closedPointPlaceCompletion X v =
      FunctionField.Place.completion k X.left.functionField (closedPointPlace X v) := rfl

/-- The intrinsic and presented place completions have the same integer subring. -/
theorem closedPointPlaceCompletionIntegers_eq [Curve X] [Smooth X.hom]
    [Algebra (RatFunc k) X.left.functionField]
    [IsScalarTower k (RatFunc k) X.left.functionField]
    [FunctionField k X.left.functionField] (v : closedPoints X.left) :
    closedPointPlaceCompletionIntegers X v =
      FunctionField.Place.completionIntegers k X.left.functionField (closedPointPlace X v) := rfl

def closedPointValuationCompletionCongr {K : Type u} [Field K]
    (v w : Valuation K (WithZero (Multiplicative ℤ))) (h : v = w) :
    v.Completion ≃+* w.Completion := by
  subst w
  exact RingEquiv.refl _

theorem closedPointValuationCompletionCongr_coe {K : Type u} [Field K]
    (v w : Valuation K (WithZero (Multiplicative ℤ))) (h : v = w) (a : K) :
    closedPointValuationCompletionCongr v w h (a : v.Completion) = (a : w.Completion) := by
  subst w
  rfl

theorem closedPointValuationCompletionCongr_valuation {K : Type u} [Field K]
    (v w : Valuation K (WithZero (Multiplicative ℤ))) (h : v = w) (a : v.Completion) :
    Valued.v (closedPointValuationCompletionCongr v w h a) = Valued.v a := by
  subst w
  rfl

theorem closedPointValuationCompletionCongr_continuous {K : Type u} [Field K]
    (v w : Valuation K (WithZero (Multiplicative ℤ))) (h : v = w) :
    Continuous (closedPointValuationCompletionCongr v w h) := by
  subst w
  exact continuous_id

/-- The local comparison is induced by the identity on the function field,
using equality of the normalized valuations, rather than an arbitrary field isomorphism. -/
def closedPointCompletionEquiv [Curve X] [Smooth X.hom] (v : closedPoints X.left) :
    completion X v ≃+*
      closedPointPlaceCompletion X v :=
  (HeightOneSpectrum.adicCompletion.equiv X.left.functionField (place X v)).trans
    ((closedPointValuationCompletionCongr _ _ (closedPointPlace_valuation X v).symm).trans
      (HeightOneSpectrum.adicCompletion.equiv X.left.functionField
        (FunctionField.Place.maximalIdeal k X.left.functionField
          (closedPointPlace X v))).symm)

/-- The local comparison preserves the embedding of the function field. -/
@[simp] theorem closedPointCompletionEquiv_algebraMap [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) (f : X.left.functionField) :
    closedPointCompletionEquiv X v (algebraMap X.left.functionField (completion X v) f) =
      algebraMap X.left.functionField
        (closedPointPlaceCompletion X v) f := by
  apply HeightOneSpectrum.adicCompletion.ext
  exact closedPointValuationCompletionCongr_coe _ _ _ f

/-- The completion comparison as an isomorphism of algebras over the function field. -/
def closedPointCompletionAlgEquiv [Curve X] [Smooth X.hom] (v : closedPoints X.left) :
    completion X v ≃ₐ[X.left.functionField] closedPointPlaceCompletion X v where
  __ := closedPointCompletionEquiv X v
  commutes' := closedPointCompletionEquiv_algebraMap X v

/-- The local comparison is continuous for the completion topologies. -/
theorem closedPointCompletionEquiv_continuous [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) : Continuous (closedPointCompletionEquiv X v) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion _ _).comp
    ((closedPointValuationCompletionCongr_continuous _ _ _).comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion _ _))

/-- The local comparison preserves the normalized valuation, including its scale. -/
@[simp] theorem closedPointCompletionEquiv_valuation [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) (a : completion X v) :
    Valued.v (closedPointCompletionEquiv X v a) = Valued.v a :=
  closedPointValuationCompletionCongr_valuation _ _ _ a.toCompletion

/-- The local comparison identifies the two integer subrings. -/
@[simp] theorem closedPointCompletionEquiv_mem_integers [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) (a : completion X v) :
    closedPointCompletionEquiv X v a ∈
        closedPointPlaceCompletionIntegers X v ↔
      a ∈ completionIntegers X v := by
  change Valued.v (closedPointCompletionEquiv X v a) ≤ 1 ↔ Valued.v a ≤ 1
  rw [closedPointCompletionEquiv_valuation]

/-- The canonical isomorphism of the integer subrings of the local completions. -/
def closedPointCompletionIntegersEquiv [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) :
    completionIntegers X v ≃+*
      closedPointPlaceCompletionIntegers X v where
  toFun a := ⟨closedPointCompletionEquiv X v a,
    (closedPointCompletionEquiv_mem_integers X v a).mpr a.2⟩
  invFun a := ⟨(closedPointCompletionEquiv X v).symm a,
    (closedPointCompletionEquiv_mem_integers X v _).mp (by simpa using a.2)⟩
  left_inv a := Subtype.ext ((closedPointCompletionEquiv X v).symm_apply_apply a)
  right_inv a := Subtype.ext ((closedPointCompletionEquiv X v).apply_symm_apply a)
  map_mul' a b := Subtype.ext ((closedPointCompletionEquiv X v).map_mul a b)
  map_add' a b := Subtype.ext ((closedPointCompletionEquiv X v).map_add a b)

/-- The integer-ring comparison is the restriction of the completion comparison. -/
@[simp] theorem closedPointCompletionIntegersEquiv_coe [Curve X] [Smooth X.hom]
    (v : closedPoints X.left) (a : completionIntegers X v) :
    (closedPointCompletionIntegersEquiv X v a :
        closedPointPlaceCompletion X v) =
      closedPointCompletionEquiv X v a := rfl

end ClosedPointCompletionComparison

/-- The adele ring `A = Πʳ_v K_v` of the function field of `X`. -/
abbrev adeleRing [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] :=
  Πʳ v : closedPoints X.left, [completion X v, completionIntegers X v]

/-- `adeleRing X` is the restricted product of the local completions `K_v`. -/
theorem adeleRing_eq [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] :
    adeleRing X =
      RestrictedProduct (fun v ↦ completion X v) (fun v ↦ completionIntegers X v)
        Filter.cofinite := sorry

namespace adeleRing

/-- The diagonal embedding of the function field into the adele ring. -/
def algebraMap [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] :
    X.left.functionField →+* adeleRing X where
  toFun k := ⟨fun v ↦ Algebra.algebraMap X.left.functionField (completion X v) k, sorry⟩
  map_one' := sorry
  map_mul' := sorry
  map_zero' := sorry
  map_add' := sorry

/-- The `v`-component of `adeleRing.algebraMap X k` is the local algebra map into `K_v`. -/
theorem algebraMap_apply [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] (k : X.left.functionField)
    (v : closedPoints X.left) :
    algebraMap X k v = Algebra.algebraMap X.left.functionField (completion X v) k := sorry

end adeleRing

/-- The function field acts on the adele ring through the diagonal embedding. -/
instance instAlgebra_adeleRing [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] :
    Algebra X.left.functionField (adeleRing X) :=
  (adeleRing.algebraMap X).toAlgebra

/-- The integral adele ring `O = Π_v O_v`. -/
abbrev integerAdeleRing [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] :=
  (v : closedPoints X.left) → completionIntegers X v

/-- An integral adele is a family of local integers `O_v`. -/
theorem integerAdeleRing_eq [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] :
    integerAdeleRing X = ((v : closedPoints X.left) → completionIntegers X v) := sorry

namespace integerAdeleRing

/-- The inclusion of integral adeles into the restricted product of completions. -/
def toAdeleRing [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] :
    integerAdeleRing X →+* adeleRing X where
  toFun x := ⟨fun v ↦ (x v : completion X v), Filter.Eventually.of_forall fun v ↦ SetLike.coe_mem (x v)⟩
  map_one' := sorry
  map_mul' := sorry
  map_zero' := sorry
  map_add' := sorry

/-- The `v`-component of `toAdeleRing x` is the underlying local integer at `v`. -/
theorem toAdeleRing_apply [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] (x : integerAdeleRing X)
    (v : closedPoints X.left) :
    toAdeleRing X x v = (x v : completion X v) := sorry

end integerAdeleRing

/-- The embedding `GL (Fin 2) K →* GL (Fin 2) A` induced by `K → A`. -/
def functionFieldGL [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] :
    GL (Fin 2) X.left.functionField →* GL (Fin 2) (adeleRing X) :=
  GeneralLinearGroup.map (adeleRing.algebraMap X)

/-- `functionFieldGL` is `GeneralLinearGroup.map` along the diagonal embedding. -/
theorem functionFieldGL_apply [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] (γ : GL (Fin 2) X.left.functionField) :
    functionFieldGL X γ = GeneralLinearGroup.map (adeleRing.algebraMap X) γ := sorry

/-- The embedding `GL (Fin 2) O →* GL (Fin 2) A` induced by `O → A`. -/
def integerAdeleGL [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] :
    GL (Fin 2) (integerAdeleRing X) →* GL (Fin 2) (adeleRing X) :=
  GeneralLinearGroup.map (integerAdeleRing.toAdeleRing X)

/-- `integerAdeleGL` is `GeneralLinearGroup.map` along `O → A`. -/
theorem integerAdeleGL_apply [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] (u : GL (Fin 2) (integerAdeleRing X)) :
    integerAdeleGL X u = GeneralLinearGroup.map (integerAdeleRing.toAdeleRing X) u := sorry

/-- The principal adeles, i.e. the image of `K` in `A`. -/
def principalAdeles [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] : AddSubgroup (adeleRing X) :=
  (RingHom.range (adeleRing.algebraMap X)).toAddSubgroup

/-- Membership in the principal adeles is being in the image of `K → A`. -/
theorem mem_principalAdeles [Curve X] [Smooth X.hom] [Projective X.hom]
    [GeometricallyIrreducible X.hom] (x : adeleRing X) :
    x ∈ principalAdeles X ↔
      ∃ k : X.left.functionField, adeleRing.algebraMap X k = x := sorry

end AlgebraicGeometry.SchemeOverField
