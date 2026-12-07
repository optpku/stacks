module

public import Mathlib.Algebra.Ring.MinimalAxioms
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.Operations

/-!
# The ring of rational functions on an algebraic space

The affine line `𝔸¹_S` is a ring object over `S`. Rational functions on an algebraic space
`X` over `S` are rational maps `X ⤏ 𝔸¹_S`, and they inherit addition and multiplication from
this ring-object structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TypeCat
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Addition of morphisms into the affine line. -/
instance instAddHomAffineLine {X : AlgebraicSpace S} : Add (X ⟶ affineLine S) where
  add := homAdd

/-- Multiplication of morphisms into the affine line. -/
instance instMulHomAffineLine {X : AlgebraicSpace S} : Mul (X ⟶ affineLine S) where
  mul := homMul

/-- Negation of morphisms into the affine line. -/
instance instNegHomAffineLine {X : AlgebraicSpace S} : Neg (X ⟶ affineLine S) where
  neg := homNeg

/-- The zero morphism into the affine line. -/
instance instZeroHomAffineLine {X : AlgebraicSpace S} : Zero (X ⟶ affineLine S) where
  zero := homZero X

/-- The unit morphism into the affine line. -/
instance instOneHomAffineLine {X : AlgebraicSpace S} : One (X ⟶ affineLine S) where
  one := homOne X

/-- Addition of morphisms into the affine line is associative. -/
theorem homAdd_assoc {X : AlgebraicSpace S} (f g h : X ⟶ affineLine S) :
    f + g + h = f + (g + h) := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  change (homAdd (homAdd f g) h).app T x = (homAdd f (homAdd g h)).app T x
  simp only [homAdd_app, coordHom_homOfCoord, add_assoc]

/-- The zero morphism is a left identity for addition into the affine line. -/
theorem homZero_add {X : AlgebraicSpace S} (f : X ⟶ affineLine S) :
    0 + f = f := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  change (homAdd (homZero X) f).app T x = f.app T x
  simp only [homAdd_app, homZero_app, coordHom_homOfCoord, zero_add,
    homOfCoord_coordHom]

/-- A morphism into the affine line added to its negative is zero. -/
theorem homNeg_add_cancel {X : AlgebraicSpace S} (f : X ⟶ affineLine S) :
    -f + f = 0 := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  change (homAdd (homNeg f) f).app T x = (homZero X).app T x
  simp only [homAdd_app, homNeg_app, homZero_app, coordHom_homOfCoord,
    neg_add_cancel]

/-- Multiplication of morphisms into the affine line is associative. -/
theorem homMul_assoc {X : AlgebraicSpace S} (f g h : X ⟶ affineLine S) :
    f * g * h = f * (g * h) := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  change (homMul (homMul f g) h).app T x = (homMul f (homMul g h)).app T x
  simp only [homMul_app, coordHom_homOfCoord, mul_assoc]

/-- Multiplication of morphisms into the affine line is commutative. -/
theorem homMul_comm {X : AlgebraicSpace S} (f g : X ⟶ affineLine S) :
    f * g = g * f := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  change (homMul f g).app T x = (homMul g f).app T x
  simp only [homMul_app, mul_comm]

/-- The unit morphism is a left identity for multiplication into the affine line. -/
theorem homOne_mul {X : AlgebraicSpace S} (f : X ⟶ affineLine S) :
    1 * f = f := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  change (homMul (homOne X) f).app T x = f.app T x
  simp only [homMul_app, homOne_app, coordHom_homOfCoord, one_mul,
    homOfCoord_coordHom]

/-- Multiplication of morphisms into the affine line distributes over addition. -/
theorem homMul_add {X : AlgebraicSpace S} (f g h : X ⟶ affineLine S) :
    f * (g + h) = f * g + f * h := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  change (homMul f (homAdd g h)).app T x = (homAdd (homMul f g) (homMul f h)).app T x
  simp only [homMul_app, homAdd_app, coordHom_homOfCoord, mul_add]

/-- Morphisms from an algebraic space to the affine line form a commutative ring, with operations
induced by the ring-object structure of `𝔸¹_S`. -/
instance instCommRingHomAffineLine {X : AlgebraicSpace S} : CommRing (X ⟶ affineLine S) :=
  CommRing.ofMinimalAxioms homAdd_assoc homZero_add homNeg_add_cancel homMul_assoc
    homMul_comm homOne_mul homMul_add

/-- Addition on the rational-function quotient. -/
instance instAddRationalFunction {X : AlgebraicSpace S} : Add (RationalFunction X) where
  add := RationalFunction.add

/-- Multiplication on the rational-function quotient. -/
instance instMulRationalFunction {X : AlgebraicSpace S} : Mul (RationalFunction X) where
  mul := RationalFunction.mul

/-- Negation on the rational-function quotient. -/
instance instNegRationalFunction {X : AlgebraicSpace S} : Neg (RationalFunction X) where
  neg := RationalFunction.neg

/-- The zero element of the rational-function quotient. -/
instance instZeroRationalFunction {X : AlgebraicSpace S} : Zero (RationalFunction X) where
  zero := RationalFunction.zero

/-- The unit element of the rational-function quotient. -/
instance instOneRationalFunction {X : AlgebraicSpace S} : One (RationalFunction X) where
  one := RationalFunction.one

private theorem rationalFunction_domainInfSite_exists_lift {X : AlgebraicSpace S}
    {W U V : smallZariskiSite X} (a : W ⟶ U) (b : W ⟶ V) :
    ∃ k : W ⟶ domainInfSite U V,
      k.left ≫ domainInfFst U.hom V.hom = a.left ∧
        k.left ≫ domainInfSnd U.hom V.hom = b.left := by
  let w : a.left ≫ U.hom = b.left ≫ V.hom :=
    (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm
  let k := AlgebraicGeometry.AlgebraicSpace.pullbackLift U.hom V.hom a.left b.left w
  have hk₁ : k ≫ domainInfFst U.hom V.hom = a.left :=
    AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst _ _ _ _ _
  have hk₂ : k ≫ domainInfSnd U.hom V.hom = b.left :=
    AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd _ _ _ _ _
  refine ⟨MorphismProperty.Over.homMk k ?_, hk₁, hk₂⟩
  change k ≫ (domainInfFst U.hom V.hom ≫ U.hom) = W.hom
  rw [← Category.assoc, hk₁]
  exact MorphismProperty.Over.w a

-- On a fixed dense open, the quotient operations are the operations on morphisms.
private theorem rationalFunction_add_on_domain {X : AlgebraicSpace S}
    (W : smallZariskiSite X) (hW : IsDense W.hom) (a b : W.left ⟶ affineLine S) :
    (PartialMap.mk W hW a).toRationalMap + (PartialMap.mk W hW b).toRationalMap =
      (PartialMap.mk W hW (a + b)).toRationalMap := by
  apply Quotient.sound
  obtain ⟨k, hk₁, hk₂⟩ := rationalFunction_domainInfSite_exists_lift (𝟙 W) (𝟙 W)
  change k.left ≫ domainInfFst W.hom W.hom = 𝟙 W.left at hk₁
  change k.left ≫ domainInfSnd W.hom W.hom = 𝟙 W.left at hk₂
  refine ⟨W, hW, k, 𝟙 W, ?_⟩
  change k.left ≫ homAdd (domainInfFst W.hom W.hom ≫ a)
    (domainInfSnd W.hom W.hom ≫ b) = 𝟙 W.left ≫ homAdd a b
  simp only [comp_homAdd, ← Category.assoc, hk₁, hk₂, Category.id_comp] <;> rfl

private theorem rationalFunction_mul_on_domain {X : AlgebraicSpace S}
    (W : smallZariskiSite X) (hW : IsDense W.hom) (a b : W.left ⟶ affineLine S) :
    (PartialMap.mk W hW a).toRationalMap * (PartialMap.mk W hW b).toRationalMap =
      (PartialMap.mk W hW (a * b)).toRationalMap := by
  apply Quotient.sound
  obtain ⟨k, hk₁, hk₂⟩ := rationalFunction_domainInfSite_exists_lift (𝟙 W) (𝟙 W)
  change k.left ≫ domainInfFst W.hom W.hom = 𝟙 W.left at hk₁
  change k.left ≫ domainInfSnd W.hom W.hom = 𝟙 W.left at hk₂
  refine ⟨W, hW, k, 𝟙 W, ?_⟩
  change k.left ≫ homMul (domainInfFst W.hom W.hom ≫ a)
    (domainInfSnd W.hom W.hom ≫ b) = 𝟙 W.left ≫ homMul a b
  simp only [comp_homMul, ← Category.assoc, hk₁, hk₂, Category.id_comp] <;> rfl

private theorem rationalFunction_neg_on_domain {X : AlgebraicSpace S}
    (W : smallZariskiSite X) (hW : IsDense W.hom) (a : W.left ⟶ affineLine S) :
    -(PartialMap.mk W hW a).toRationalMap = (PartialMap.mk W hW (-a)).toRationalMap :=
  rfl

private theorem rationalFunction_zero_on_domain {X : AlgebraicSpace S}
    (W : smallZariskiSite X) (hW : IsDense W.hom) :
    (PartialMap.mk W hW (0 : W.left ⟶ affineLine S)).toRationalMap =
      (0 : RationalFunction X) := by
  apply Quotient.sound
  refine ⟨W, hW, 𝟙 W, MorphismProperty.Over.homMk W.hom ?_, ?_⟩
  · change W.hom ≫ 𝟙 X = W.hom
    exact Category.comp_id _
  · rfl

private theorem rationalFunction_one_on_domain {X : AlgebraicSpace S}
    (W : smallZariskiSite X) (hW : IsDense W.hom) :
    (PartialMap.mk W hW (1 : W.left ⟶ affineLine S)).toRationalMap =
      (1 : RationalFunction X) := by
  apply Quotient.sound
  refine ⟨W, hW, 𝟙 W, MorphismProperty.Over.homMk W.hom ?_, ?_⟩
  · change W.hom ≫ 𝟙 X = W.hom
    exact Category.comp_id _
  · rfl

-- Three representatives can be restricted to the intersection of their dense open domains.
private theorem rationalFunction_exists_common_domain {X : AlgebraicSpace S}
    (f g h : RationalFunction X) :
    ∃ (W : smallZariskiSite X) (hW : IsDense W.hom) (a b c : W.left ⟶ affineLine S),
      f = (PartialMap.mk W hW a).toRationalMap ∧
        g = (PartialMap.mk W hW b).toRationalMap ∧
          h = (PartialMap.mk W hW c).toRationalMap := by
  obtain ⟨f, rfl⟩ := RationalMap.exists_rep f
  obtain ⟨g, rfl⟩ := RationalMap.exists_rep g
  obtain ⟨h, rfl⟩ := RationalMap.exists_rep h
  let U := domainInfSite f.domain g.domain
  have hU : IsDense U.hom := (f.add g).dense_domain
  let W := domainInfSite U h.domain
  have hW : IsDense W.hom :=
    @isDense_domainInfHom S U.left h.domain.left X U.hom h.domain.hom
      U.prop h.domain.prop hU h.dense_domain
  let p : W ⟶ U := MorphismProperty.Over.homMk (domainInfFst U.hom h.domain.hom) rfl
  let q : W ⟶ h.domain := MorphismProperty.Over.homMk (domainInfSnd U.hom h.domain.hom)
    (domainInf_condition U.hom h.domain.hom).symm
  let a : U ⟶ f.domain :=
    MorphismProperty.Over.homMk (domainInfFst f.domain.hom g.domain.hom) rfl
  let b : U ⟶ g.domain :=
    MorphismProperty.Over.homMk (domainInfSnd f.domain.hom g.domain.hom)
      (domainInf_condition f.domain.hom g.domain.hom).symm
  exact ⟨W, hW, (p ≫ a).left ≫ f.hom, (p ≫ b).left ≫ g.hom, q.left ≫ h.hom,
    (f.restrict_toRationalMap (p ≫ a) hW).symm,
    (g.restrict_toRationalMap (p ≫ b) hW).symm,
    (h.restrict_toRationalMap q hW).symm⟩

/-- Addition of rational functions is associative. -/
theorem RationalFunction.add_assoc {X : AlgebraicSpace S} (f g h : RationalFunction X) :
    f + g + h = f + (g + h) := by
  obtain ⟨W, hW, a, b, c, rfl, rfl, rfl⟩ := rationalFunction_exists_common_domain f g h
  simp only [rationalFunction_add_on_domain, homAdd_assoc]

/-- The zero rational function is a left identity for addition. -/
theorem RationalFunction.zero_add {X : AlgebraicSpace S} (f : RationalFunction X) :
    0 + f = f := by
  obtain ⟨⟨W, hW, a⟩, rfl⟩ := RationalMap.exists_rep f
  rw [← rationalFunction_zero_on_domain W hW, rationalFunction_add_on_domain, homZero_add]

/-- A rational function added to its negative is zero. -/
theorem RationalFunction.neg_add_cancel {X : AlgebraicSpace S} (f : RationalFunction X) :
    -f + f = 0 := by
  obtain ⟨⟨W, hW, a⟩, rfl⟩ := RationalMap.exists_rep f
  rw [rationalFunction_neg_on_domain, rationalFunction_add_on_domain, homNeg_add_cancel,
    rationalFunction_zero_on_domain]

/-- Multiplication of rational functions is associative. -/
theorem RationalFunction.mul_assoc {X : AlgebraicSpace S} (f g h : RationalFunction X) :
    f * g * h = f * (g * h) := by
  obtain ⟨W, hW, a, b, c, rfl, rfl, rfl⟩ := rationalFunction_exists_common_domain f g h
  simp only [rationalFunction_mul_on_domain, homMul_assoc]

/-- Multiplication of rational functions is commutative. -/
theorem RationalFunction.mul_comm {X : AlgebraicSpace S} (f g : RationalFunction X) :
    f * g = g * f := by
  obtain ⟨W, hW, a, b, c, rfl, rfl, _⟩ := rationalFunction_exists_common_domain f g g
  simp only [rationalFunction_mul_on_domain, homMul_comm]

/-- The unit rational function is a left identity for multiplication. -/
theorem RationalFunction.one_mul {X : AlgebraicSpace S} (f : RationalFunction X) :
    1 * f = f := by
  obtain ⟨⟨W, hW, a⟩, rfl⟩ := RationalMap.exists_rep f
  rw [← rationalFunction_one_on_domain W hW, rationalFunction_mul_on_domain, homOne_mul]

/-- Multiplication of rational functions distributes over addition. -/
theorem RationalFunction.left_distrib {X : AlgebraicSpace S} (f g h : RationalFunction X) :
    f * (g + h) = f * g + f * h := by
  obtain ⟨W, hW, a, b, c, rfl, rfl, rfl⟩ := rationalFunction_exists_common_domain f g h
  simp only [rationalFunction_add_on_domain, rationalFunction_mul_on_domain, homMul_add]

/-- Rational functions on an algebraic space form a commutative ring, with addition and
multiplication induced by the ring-object structure of `𝔸¹_S`. -/
instance instCommRingRationalFunction {X : AlgebraicSpace S} : CommRing (RationalFunction X) :=
  CommRing.ofMinimalAxioms RationalFunction.add_assoc RationalFunction.zero_add
    RationalFunction.neg_add_cancel RationalFunction.mul_assoc RationalFunction.mul_comm
    RationalFunction.one_mul RationalFunction.left_distrib

/-- The ring of rational functions on an algebraic space `X`. -/
abbrev rationalFunctionRing (X : AlgebraicSpace S) : CommRingCat.{u + 1} :=
  CommRingCat.of (RationalFunction X)

/-- The ring of rational functions is the commutative ring of rational maps to the affine line. -/
theorem rationalFunctionRing_def (X : AlgebraicSpace S) :
    rationalFunctionRing X = CommRingCat.of (RationalFunction X) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
