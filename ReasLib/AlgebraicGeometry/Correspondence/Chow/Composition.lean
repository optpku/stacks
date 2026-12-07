module

public import ReasLib.AlgebraicGeometry.Correspondence.Chow.PointComparison
public import ReasLib.AlgebraicGeometry.Correspondence.Graph
public import ReasLib.AlgebraicGeometry.BivariantClass.ComponentRestriction
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.RelativeDimensionLocus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Composition
import all ReasLib.AlgebraicGeometry.Correspondence.Chow.PointComparison

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

/-- Historical binary-product certificate for the integral carrier. -/
theorem Integral._proof_1 (X Y : SchemeOverField k) : HasLimit (pair X Y) :=
  hasLimitOfHasLimitsOfShape (pair X Y)

/-- Historical product finite-type certificate for the integral carrier. -/
theorem Integral._proof_2 (X Y : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] : LocallyOfFiniteType (X ⨯ Y).hom :=
  locallyOfFiniteType_overProd X Y

/-- Integral Chow correspondences of degree `r` from `X` to `Y`, represented as
bivariant Chow classes of the second projection `X ⨯ Y ⟶ Y`. -/
abbrev Integral (X Y : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] (r : ℤ) : Type (u + 1) :=
  BivariantClass (fun _ ↦ 0) (Limits.prod.snd : X ⨯ Y ⟶ Y) r

/-- Rational Chow correspondences are obtained from integral correspondences by
extension of scalars from `ℤ` to `ℚ`. -/
abbrev Rational (X Y : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] (r : ℤ) : Type (u + 1) :=
  BivariantClass.RationalBivariantClass (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ Y ⟶ Y) r

/-- Rational Chow homology in degree `n`. -/
abbrev RationalChowHomology (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (n : ℤ) : Type u :=
  ℚ ⊗[ℤ] RelativeChow (fun _ ↦ 0) X n

/-- Rational operational Chow cohomology in degree `r`. -/
abbrev RationalChowCohomology (X : SchemeOverField k) [LocallyOfFiniteType X.hom]
    (r : ℤ) : Type (u + 1) :=
  BivariantClass.RationalBivariantClass (fun _ ↦ 0) (𝟙 X) r

/-- The cartesian space on which two composable correspondences are intersected. -/
abbrev CompositionSpace (X Y Z : SchemeOverField k) : SchemeOverField k :=
  pullback (Limits.prod.snd : X ⨯ Y ⟶ Y) (Limits.prod.fst : Y ⨯ Z ⟶ Y)

/-- The correspondence-composition space is locally of finite type over the field. -/
instance compositionSpace_locallyOfFiniteType
    (X Y Z : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom] :
    LocallyOfFiniteType (CompositionSpace X Y Z).hom := by
  haveI : LocallyOfFiniteType (Limits.prod.snd : X ⨯ Y ⟶ Y).left :=
    MorphismProperty.of_isPullback
      (Over.isPullback_of_binaryFan_isLimit
        (BinaryFan.mk (Limits.prod.fst : X ⨯ Y ⟶ X) Limits.prod.snd)
        (prodIsProd X Y)) ‹LocallyOfFiniteType X.hom›
  haveI : LocallyOfFiniteType
      (pullback.snd (Limits.prod.snd : X ⨯ Y ⟶ Y)
        (Limits.prod.fst : Y ⨯ Z ⟶ Y)).left :=
    MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback (Limits.prod.snd : X ⨯ Y ⟶ Y)
        (Limits.prod.fst : Y ⨯ Z ⟶ Y)).map (Over.forget _))
      ‹LocallyOfFiniteType (Limits.prod.snd : X ⨯ Y ⟶ Y).left›
  rw [← (pullback.snd (Limits.prod.snd : X ⨯ Y ⟶ Y)
    (Limits.prod.fst : Y ⨯ Z ⟶ Y)).w]
  infer_instance

/-- The underlying square defining the correspondence-composition space is cartesian. -/
theorem composition_isPullback (X Y Z : SchemeOverField k) :
    IsPullback
      (pullback.fst (Limits.prod.snd : X ⨯ Y ⟶ Y)
        (Limits.prod.fst : Y ⨯ Z ⟶ Y)).left
      (pullback.snd (Limits.prod.snd : X ⨯ Y ⟶ Y)
        (Limits.prod.fst : Y ⨯ Z ⟶ Y)).left
      (Limits.prod.snd : X ⨯ Y ⟶ Y).left
      (Limits.prod.fst : Y ⨯ Z ⟶ Y).left := by
  exact (IsPullback.of_hasPullback (Limits.prod.snd : X ⨯ Y ⟶ Y)
    (Limits.prod.fst : Y ⨯ Z ⟶ Y)).map (Over.forget _)

/-- The first projection from a product is locally of finite type when its
second factor is locally of finite type over the field. -/
instance productFst_locallyOfFiniteType (Y Z : SchemeOverField k)
    [LocallyOfFiniteType Z.hom] :
    LocallyOfFiniteType (Limits.prod.fst : Y ⨯ Z ⟶ Y).left := by
  exact MorphismProperty.of_isPullback
    (Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (Limits.prod.fst : Y ⨯ Z ⟶ Y) Limits.prod.snd)
      (prodIsProd Y Z)).flip ‹LocallyOfFiniteType Z.hom›

/-- Projection from the correspondence-composition space to `X ⨯ Z`. -/
def compositionProjection (X Y Z : SchemeOverField k) :
    CompositionSpace X Y Z ⟶ X ⨯ Z :=
  Limits.prod.lift
    (pullback.fst (Limits.prod.snd : X ⨯ Y ⟶ Y) (Limits.prod.fst : Y ⨯ Z ⟶ Y) ≫
      (Limits.prod.fst : X ⨯ Y ⟶ X))
    (pullback.snd (Limits.prod.snd : X ⨯ Y ⟶ Y) (Limits.prod.fst : Y ⨯ Z ⟶ Y) ≫
      (Limits.prod.snd : Y ⨯ Z ⟶ Z))

/-- The projection used in correspondence composition is proper when the middle
scheme is projective over the field. -/
instance compositionProjection_isProper (X Y Z : SchemeOverField k)
    [AlgebraicGeometry.Projective Y.hom] :
    IsProper (compositionProjection X Y Z).left := by
  let middle : CompositionSpace X Y Z ⟶ Y :=
    pullback.fst (Limits.prod.snd : X ⨯ Y ⟶ Y)
      (Limits.prod.fst : Y ⨯ Z ⟶ Y) ≫ Limits.prod.snd
  have hlimit : IsLimit (BinaryFan.mk (compositionProjection X Y Z) middle) := by
    refine BinaryFan.isLimitMk
      (fun t ↦ pullback.lift
        (Limits.prod.lift (t.fst ≫ Limits.prod.fst) t.snd)
        (Limits.prod.lift t.snd (t.fst ≫ Limits.prod.snd)) (by
          rw [Limits.prod.lift_snd, Limits.prod.lift_fst])) ?_ ?_ ?_
    · intro t
      apply Limits.prod.hom_ext <;>
        simp only [compositionProjection, Limits.prod.lift_fst, Limits.prod.lift_snd,
          Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc] <;> rfl
    · intro t
      simp only [middle, pullback.lift_fst_assoc, Limits.prod.lift_snd]
    · intro t m hm₁ hm₂
      apply pullback.hom_ext
      · apply Limits.prod.hom_ext
        · simpa only [compositionProjection, Category.assoc, Limits.prod.lift_fst,
            Limits.prod.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using!
            congrArg (fun f ↦ f ≫ Limits.prod.fst) hm₁
        · simpa only [middle, Category.assoc, Limits.prod.lift_snd,
            pullback.lift_fst_assoc] using! hm₂
      · apply Limits.prod.hom_ext
        · simpa only [middle, Category.assoc, Limits.prod.lift_fst,
            pullback.lift_snd_assoc, pullback.lift_fst_assoc, Limits.prod.lift_snd,
            ← pullback.condition] using! hm₂
        · simpa only [compositionProjection, Category.assoc, Limits.prod.lift_fst,
            Limits.prod.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using!
            congrArg (fun f ↦ f ≫ Limits.prod.snd) hm₁
  exact MorphismProperty.of_isPullback
    (Over.isPullback_of_binaryFan_isLimit _ hlimit).flip
    (inferInstance : IsProper Y.hom)

/-- The projection to `Z` through `X ⨯ Z` agrees with the projection through
`Y ⨯ Z`. -/
theorem compositionProjection_snd (X Y Z : SchemeOverField k) :
    compositionProjection X Y Z ≫ (Limits.prod.snd : X ⨯ Z ⟶ Z) =
      pullback.snd (Limits.prod.snd : X ⨯ Y ⟶ Y)
        (Limits.prod.fst : Y ⨯ Z ⟶ Y) ≫ (Limits.prod.snd : Y ⨯ Z ⟶ Z) := by
  exact Limits.prod.lift_snd _ _

/-- The integral pull–intersect–push formula for composing correspondences. -/
def integralCompositionValue
    (X Y Z : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    [AlgebraicGeometry.Projective Y.hom]
    {r s : ℤ} (c : Integral X Y r) (d : Integral Y Z s) : Integral X Z (r + s) :=
  BivariantClass.properPushforward (fun _ ↦ 0) (compositionProjection X Y Z)
    (Limits.prod.snd : X ⨯ Z ⟶ Z) (r + s)
    ((compositionProjection_snd X Y Z).symm ▸
      BivariantClass.comp (fun _ ↦ 0)
        (pullback.snd (Limits.prod.snd : X ⨯ Y ⟶ Y)
          (Limits.prod.fst : Y ⨯ Z ⟶ Y))
        (Limits.prod.snd : Y ⨯ Z ⟶ Z)
        (BivariantClass.restrict (fun _ ↦ 0)
          (pullback.fst (Limits.prod.snd : X ⨯ Y ⟶ Y)
            (Limits.prod.fst : Y ⨯ Z ⟶ Y))
          (pullback.snd (Limits.prod.snd : X ⨯ Y ⟶ Y)
            (Limits.prod.fst : Y ⨯ Z ⟶ Y))
          (Limits.prod.fst : Y ⨯ Z ⟶ Y)
          (composition_isPullback X Y Z) r c)
        d)

/-- Integral correspondence composition is additive in its second variable. -/
theorem integralCompositionValue_add_right
    (X Y Z : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    [AlgebraicGeometry.Projective Y.hom]
    {r s : ℤ} (c : Integral X Y r) (d₁ d₂ : Integral Y Z s) :
    integralCompositionValue X Y Z c
        (BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd s d₁ d₂) =
      BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd (r + s)
        (integralCompositionValue X Y Z c d₁)
        (integralCompositionValue X Y Z c d₂) := by
  simp only [integralCompositionValue, comp_pointwiseAdd_right, ← castHom_apply,
    castHom_pointwiseAdd, properPushforward_pointwiseAdd]

/-- Integral correspondence composition respects integer scaling in its second variable. -/
theorem integralCompositionValue_zsmul_right
    (X Y Z : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    [AlgebraicGeometry.Projective Y.hom]
    {r s : ℤ} (c : Integral X Y r) (n : ℤ) (d : Integral Y Z s) :
    integralCompositionValue X Y Z c
        (BivariantClass.pointwiseZsmul (fun _ ↦ 0) Limits.prod.snd s d n) =
      BivariantClass.pointwiseZsmul (fun _ ↦ 0) Limits.prod.snd (r + s)
        (integralCompositionValue X Y Z c d) n := by
  letI := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : Y ⨯ Z ⟶ Z) s
  letI := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ Z ⟶ Z) (r + s)
  let f : Integral Y Z s →+ Integral X Z (r + s) :=
    AddMonoidHom.mk' (integralCompositionValue X Y Z c)
      (integralCompositionValue_add_right X Y Z c)
  exact map_zsmul f n d

section IntegralComposition

/-- Composition by a fixed integral correspondence as an integer-linear map. -/
def integralCompositionRight
    (X Y Z : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    [AlgebraicGeometry.Projective Y.hom]
    {r s : ℤ} (c : Integral X Y r) :=
  let sourceGroup :=
    BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
      (Limits.prod.snd : Y ⨯ Z ⟶ Z) s
  let targetGroup :=
    BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
      (Limits.prod.snd : X ⨯ Z ⟶ Z) (r + s)
  ({ toFun := integralCompositionValue X Y Z c
     map_add' := integralCompositionValue_add_right X Y Z c
     map_smul' := integralCompositionValue_zsmul_right X Y Z c } :
    @LinearMap ℤ ℤ inferInstance inferInstance (RingHom.id ℤ)
      (Integral Y Z s) (Integral X Z (r + s))
      sourceGroup.toAddCommMonoid targetGroup.toAddCommMonoid
      (@AddCommGroup.toIntModule (Integral Y Z s) sourceGroup)
      (@AddCommGroup.toIntModule (Integral X Z (r + s)) targetGroup))

/-- Integral correspondence composition is additive in its first variable. -/
theorem integralCompositionRight_add
    (X Y Z : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    [AlgebraicGeometry.Projective Y.hom]
    {r s : ℤ} (c₁ c₂ : Integral X Y r) (d : Integral Y Z s) :
    integralCompositionRight X Y Z
        (BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd r c₁ c₂) d =
      BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd (r + s)
        (integralCompositionRight X Y Z c₁ d)
        (integralCompositionRight X Y Z c₂ d) := by
  change integralCompositionValue X Y Z
    (BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd r c₁ c₂) d =
      BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd (r + s)
        (integralCompositionValue X Y Z c₁ d) (integralCompositionValue X Y Z c₂ d)
  simp only [integralCompositionValue, restrict_pointwiseAdd, comp_pointwiseAdd_left,
    ← castHom_apply, castHom_pointwiseAdd, properPushforward_pointwiseAdd]

/-- Integral correspondence composition respects integer scaling in its first variable. -/
theorem integralCompositionRight_zsmul
    (X Y Z : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    [AlgebraicGeometry.Projective Y.hom]
    {r s : ℤ} (n : ℤ) (c : Integral X Y r) (d : Integral Y Z s) :
    integralCompositionRight X Y Z
        (BivariantClass.pointwiseZsmul (fun _ ↦ 0) Limits.prod.snd r c n) d =
      BivariantClass.pointwiseZsmul (fun _ ↦ 0) Limits.prod.snd (r + s)
        (integralCompositionRight X Y Z c d) n := by
  letI := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ Y ⟶ Y) r
  letI := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ Z ⟶ Z) (r + s)
  let f : Integral X Y r →+ Integral X Z (r + s) :=
    AddMonoidHom.mk' (fun c ↦ integralCompositionRight X Y Z c d)
      (fun c₁ c₂ ↦ integralCompositionRight_add X Y Z c₁ c₂ d)
  exact map_zsmul f n c

/-- Integral pull–intersect–push composition as a bilinear map. -/
def integralComposition
    (X Y Z : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    [AlgebraicGeometry.Projective Y.hom]
    (r s : ℤ) :=
  let sourceGroup :=
    BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
      (Limits.prod.snd : X ⨯ Y ⟶ Y) r
  let middleGroup :=
    BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
      (Limits.prod.snd : Y ⨯ Z ⟶ Z) s
  let targetGroup :=
    BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
      (Limits.prod.snd : X ⨯ Z ⟶ Z) (r + s)
  @LinearMap.mk₂ ℤ inferInstance (Integral X Y r) (Integral Y Z s)
    (Integral X Z (r + s)) sourceGroup.toAddCommMonoid middleGroup.toAddCommMonoid
    targetGroup.toAddCommMonoid (@AddCommGroup.toIntModule _ sourceGroup)
    (@AddCommGroup.toIntModule _ middleGroup) (@AddCommGroup.toIntModule _ targetGroup)
    (integralCompositionValue X Y Z)
    (fun c₁ c₂ d ↦ integralCompositionRight_add X Y Z c₁ c₂ d)
    (fun n c d ↦ integralCompositionRight_zsmul X Y Z n c d)
    (integralCompositionValue_add_right X Y Z)
    (fun n c d ↦ integralCompositionValue_zsmul_right X Y Z c n d)

/-- Composition of rational Chow correspondences, obtained by extending the integral
pull–intersect–push pairing from `ℤ` to `ℚ`. -/
def composition
    (X Y Z : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    [AlgebraicGeometry.Projective Y.hom]
    (r s : ℤ) : Rational X Y r →ₗ[ℚ] Rational Y Z s →ₗ[ℚ] Rational X Z (r + s) :=
  let sourceGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ Y ⟶ Y) r
  let middleGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : Y ⨯ Z ⟶ Z) s
  let targetGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ Z ⟶ Z) (r + s)
  @LinearMap.baseChange₂ ℤ ℚ (Integral X Y r) (Integral Y Z s)
    (Integral X Z (r + s)) inferInstance inferInstance inferInstance
    sourceGroup.toAddCommMonoid (@AddCommGroup.toIntModule _ sourceGroup)
    middleGroup.toAddCommMonoid (@AddCommGroup.toIntModule _ middleGroup)
    targetGroup.toAddCommMonoid (@AddCommGroup.toIntModule _ targetGroup)
    (integralComposition X Y Z r s)

/-- On pure rational tensors, correspondence composition is the integral
pull–intersect–push composition with multiplied coefficients. -/
theorem composition_tmul
    (X Y Z : SchemeOverField k) [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] [LocallyOfFiniteType Z.hom]
    [AlgebraicGeometry.Projective Y.hom]
    {r s : ℤ} (a b : ℚ) (c : Integral X Y r) (d : Integral Y Z s) :
    composition X Y Z r s
        (@TensorProduct.tmul ℤ inferInstance ℚ (Integral X Y r) inferInstance
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
            (Limits.prod.snd : X ⨯ Y ⟶ Y) r).toAddCommMonoid inferInstance
          (@AddCommGroup.toIntModule _ (BivariantClass.pointwiseAddCommGroup
            (fun _ ↦ 0) (Limits.prod.snd : X ⨯ Y ⟶ Y) r)) a c)
        (@TensorProduct.tmul ℤ inferInstance ℚ (Integral Y Z s) inferInstance
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
            (Limits.prod.snd : Y ⨯ Z ⟶ Z) s).toAddCommMonoid inferInstance
          (@AddCommGroup.toIntModule _ (BivariantClass.pointwiseAddCommGroup
            (fun _ ↦ 0) (Limits.prod.snd : Y ⨯ Z ⟶ Z) s)) b d) =
      @TensorProduct.tmul ℤ inferInstance ℚ (Integral X Z (r + s)) inferInstance
        (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
          (Limits.prod.snd : X ⨯ Z ⟶ Z) (r + s)).toAddCommMonoid inferInstance
        (@AddCommGroup.toIntModule _ (BivariantClass.pointwiseAddCommGroup
          (fun _ ↦ 0) (Limits.prod.snd : X ⨯ Z ⟶ Z) (r + s)))
        (a * b) (integralCompositionValue X Y Z c d) := by
  simp [composition, integralComposition, LinearMap.baseChange₂, TensorProduct.smul_tmul', smul_eq_mul]

end IntegralComposition

/-! The dimension blocks use the actual clopen subschemes, rather than a chosen
decomposition isomorphism.  The bivariant degree stays `r`: on a source stratum
of dimension `d` it corresponds to cycle codimension `d + r`. -/

namespace Strata

open Scheme.Hom

/-- The occurring dimensions of a smooth scheme over the field. -/
abbrev Index (X : SchemeOverField k) [Smooth X.hom] :=
  {d : ℕ // (smoothRelativeDimensionLocus X.hom d : Set X.left).Nonempty}

instance finiteIndex (X : SchemeOverField k) [Smooth X.hom] [CompactSpace X.left] :
    Finite (Index X) := by
  classical
  have hcov : (Set.univ : Set X.left) ⊆
      ⋃ d, (smoothRelativeDimensionLocus X.hom d : Set X.left) := by
    intro x _
    have hx : x ∈ iSup (smoothRelativeDimensionLocus X.hom) := by
      rw [smoothRelativeDimensionLocus_iSup]
      trivial
    simpa using hx
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun d ↦ (smoothRelativeDimensionLocus X.hom d : Set X.left))
    (fun d ↦ (smoothRelativeDimensionLocus X.hom d).isOpen) hcov
  have hfinite : {d : ℕ |
      (smoothRelativeDimensionLocus X.hom d : Set X.left).Nonempty}.Finite := by
    apply s.finite_toSet.subset
    intro d hd
    obtain ⟨x, hx⟩ := hd
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    have hde : d = e := by
      by_contra h
      exact Set.disjoint_left.mp
        (smoothRelativeDimensionLocus_pairwiseDisjoint X.hom h) hx hxe
    simpa [hde] using he
  exact hfinite.to_subtype

instance isEmptyIndex (X : SchemeOverField k) [Smooth X.hom] [IsEmpty X.left] :
    IsEmpty (Index X) :=
  ⟨fun d ↦ by obtain ⟨x, _⟩ := d.property; exact isEmptyElim x⟩

instance finiteIndexOfProjective (X : SchemeOverField k) [Smooth X.hom]
    [Projective X.hom] : Finite (Index X) := by
  letI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  exact finiteIndex X

/-- The actual dimension stratum as a scheme over the same field. -/
def object (X : SchemeOverField k) [Smooth X.hom] (d : Index X) : SchemeOverField k :=
  Over.mk ((smoothRelativeDimensionLocus X.hom d.val).ι ≫ X.hom)

/-- The specified open and closed inclusion of a dimension stratum. -/
def inclusion (X : SchemeOverField k) [Smooth X.hom] (d : Index X) : object X d ⟶ X :=
  Over.homMk (smoothRelativeDimensionLocus X.hom d.val).ι

instance inclusion_isOpenImmersion (X : SchemeOverField k) [Smooth X.hom]
    (d : Index X) : IsOpenImmersion (inclusion X d).left :=
  inferInstanceAs (IsOpenImmersion (smoothRelativeDimensionLocus X.hom d.val).ι)

instance inclusion_isClosedImmersion (X : SchemeOverField k) [Smooth X.hom]
    (d : Index X) : IsClosedImmersion (inclusion X d).left := by
  apply IsClosedImmersion.of_isPreimmersion
  change IsClosed (Set.range (smoothRelativeDimensionLocus X.hom d.val).ι)
  rw [Scheme.Opens.range_ι]
  exact (smoothRelativeDimensionLocus_isClopen X.hom d.val).isClosed

instance object_smooth (X : SchemeOverField k) [Smooth X.hom] (d : Index X) :
    Smooth (object X d).hom := by
  change Smooth ((inclusion X d).left ≫ X.hom)
  letI : Smooth (inclusion X d).left := inferInstance
  exact smooth_comp (inclusion X d).left X.hom

instance object_projective (X : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    (d : Index X) : Projective (object X d).hom :=
  Projective.comp_of_isClosedImmersion
    (inclusion_isClosedImmersion X d)

/-- The index records the ambient relative dimension at every stratum point. -/
theorem dimension (X : SchemeOverField k) [Smooth X.hom] (d : Index X)
    (x : (object X d).left) :
    X.hom.fiberDimensionAt ((inclusion X d).left x) = (d.val : WithBot ℕ∞) :=
  x.property

/-- Degree transport, defined directly by equality elimination. -/
def degreeCast {X Y : SchemeOverField k} [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] {r s : ℤ} (h : r = s) :
    Rational X Y r →ₗ[ℚ] Rational X Y s :=
  h ▸ LinearMap.id

@[simp] theorem degreeCast_apply {X Y : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {r s : ℤ} (h : r = s) (c : Rational X Y r) : degreeCast h c = h ▸ c := by
  cases h
  rfl

/-- The graph used to extend a stratum class is proper. -/
theorem inclusionGraph_isProper (X : SchemeOverField k) [Smooth X.hom]
    [Projective X.hom] (d : Index X) :
    IsProper (Limits.prod.lift (𝟙 (object X d)) (inclusion X d)).left := by
  have h : Limits.prod.lift (𝟙 (object X d)) (inclusion X d) =
      Limits.prod.lift (inclusion X d) (𝟙 (object X d)) ≫
        (Limits.prod.braiding X (object X d)).hom := by
    apply Limits.prod.hom_ext <;>
      simp only [Limits.prod.braiding, Category.assoc, Limits.prod.lift_fst,
        Limits.prod.lift_snd]
  rw [h]
  change IsProper ((Limits.prod.lift (inclusion X d) (𝟙 (object X d))).left ≫
    (Limits.prod.braiding X (object X d)).hom.left)
  infer_instance

/-- Extension from a stratum: the covariant graph of its clopen inclusion.
Its cap map is flat pullback in relative dimension zero, pushed along the graph. -/
def embed (X : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    (d : Index X) : Rational (object X d) X 0 :=
  letI := inclusionGraph_isProper X d
  BivariantClass.rationalize (fun _ ↦ 0) Limits.prod.snd 0
    (BivariantClass.properPushforward (fun _ ↦ 0)
      (Limits.prod.lift (𝟙 (object X d)) (inclusion X d)) Limits.prod.snd 0
      (castHom (Limits.prod.lift_snd (𝟙 (object X d)) (inclusion X d)).symm 0
        (BivariantClass.flatPullback (fun _ ↦ 0) (inclusion X d) 0)))

/-- Restriction to a stratum: the contravariant graph of its inclusion. -/
def project (X : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    (d : Index X) : Rational X (object X d) 0 :=
  rationalGraph (inclusion X d)

variable (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom]

/-- Restrict both endpoints using their canonical clopen inclusions. -/
def block (r : ℤ) (a : Index X) (b : Index Y) :
    Rational X Y r →ₗ[ℚ] Rational (object X a) (object Y b) r :=
  (degreeCast (add_zero r)).comp
    (((composition (object X a) Y (object Y b) r 0).flip (project Y b)).comp
      ((degreeCast (zero_add r)).comp
        (composition (object X a) X Y 0 r (embed X a))))

/-- The matrix of dimension blocks. No decomposition is supplied by the caller. -/
def matrix (r : ℤ) (c : Rational X Y r) :
    ∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r :=
  fun a b ↦ block X Y r a b c

/-- Extend one block by zero at both endpoints. -/
def extend (r : ℤ) (a : Index X) (b : Index Y) :
    Rational (object X a) (object Y b) r →ₗ[ℚ] Rational X Y r :=
  (degreeCast (add_zero r)).comp
    (((composition X (object Y b) Y r 0).flip (embed Y b)).comp
      ((degreeCast (zero_add r)).comp
        (composition X (object X a) (object Y b) 0 r (project X a))))

/-! Class-level descent for the actual product strata.  The comparison goes
from the restricted product to the product of the two open subschemes; its
square over the identity is cartesian, rather than the false two-endpoint
restriction square over the ambient product. -/

open BivariantClass.ComponentRestriction

attribute [local instance] locallyOfFiniteTypeOver

/-- The source pieces for descent of the second projection. -/
def rectangle (q : Index X × Index Y) : (X ⨯ Y).left.Opens :=
  (Limits.prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ
      smoothRelativeDimensionLocus X.hom q.1.val ⊓
    (Limits.prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ
      smoothRelativeDimensionLocus Y.hom q.2.val

/-- A rectangle maps into its specified target stratum. -/
theorem rectangle_le (q : Index X × Index Y) :
    rectangle X Y q ≤ (Limits.prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ
      smoothRelativeDimensionLocus Y.hom q.2.val := inf_le_right

/-- The rectangles cover the actual product. -/
theorem rectangle_cover : iSup (rectangle X Y) = ⊤ := by
  apply le_antisymm le_top
  intro z _
  have hx : (Limits.prod.fst : X ⨯ Y ⟶ X).left z ∈
      iSup (smoothRelativeDimensionLocus X.hom) := by
    rw [smoothRelativeDimensionLocus_iSup]
    trivial
  have hy : (Limits.prod.snd : X ⨯ Y ⟶ Y).left z ∈
      iSup (smoothRelativeDimensionLocus Y.hom) := by
    rw [smoothRelativeDimensionLocus_iSup]
    trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨(⟨a, ⟨_, ha⟩⟩, ⟨b, ⟨_, hb⟩⟩), ha, hb⟩

/-- Distinct product strata are disjoint. -/
theorem rectangle_disjoint : Pairwise fun q t ↦
    Disjoint (rectangle X Y q : Set (X ⨯ Y).left)
      (rectangle X Y t : Set (X ⨯ Y).left) := by
  intro q t hqt
  apply Set.disjoint_left.mpr
  intro z hzq hzt
  have ha : q.1 = t.1 := by
    apply Subtype.ext
    by_contra h
    exact Set.disjoint_left.mp
      (smoothRelativeDimensionLocus_pairwiseDisjoint X.hom h) hzq.1 hzt.1
  have hb : q.2 = t.2 := by
    apply Subtype.ext
    by_contra h
    exact Set.disjoint_left.mp
      (smoothRelativeDimensionLocus_pairwiseDisjoint Y.hom h) hzq.2 hzt.2
  exact hqt (Prod.ext ha hb)

/-- Every product stratum is closed as well as open. -/
theorem rectangle_clopen (q : Index X × Index Y) :
    IsClopen (rectangle X Y q : Set (X ⨯ Y).left) :=
  ((smoothRelativeDimensionLocus_isClopen X.hom q.1.val).preimage
    (Limits.prod.fst : X ⨯ Y ⟶ X).left.continuous).inter
  ((smoothRelativeDimensionLocus_isClopen Y.hom q.2.val).preimage
    (Limits.prod.snd : X ⨯ Y ⟶ Y).left.continuous)

/-- The occurring target strata cover the target. -/
theorem targetStrata_cover :
    (⨆ b : Index Y, smoothRelativeDimensionLocus Y.hom b.val) = ⊤ := by
  apply le_antisymm le_top
  intro y _
  have hy : y ∈ iSup (smoothRelativeDimensionLocus Y.hom) := by
    rw [smoothRelativeDimensionLocus_iSup]
    trivial
  obtain ⟨d, hd⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨d, ⟨y, hd⟩⟩, hd⟩

/-- The second projection on a rectangle. -/
def rectangleProjection (q : Index X × Index Y) :=
  hom (Limits.prod.snd : X ⨯ Y ⟶ Y) (rectangle X Y q)
    (smoothRelativeDimensionLocus Y.hom q.2.val) (rectangle_le X Y q)

/-- The canonical comparison from a rectangle to the product of its strata. -/
def rectangleComparison (q : Index X × Index Y) :
    over (X ⨯ Y) (rectangle X Y q) ⟶ object X q.1 ⨯ object Y q.2 :=
  Limits.prod.lift
    (hom (Limits.prod.fst : X ⨯ Y ⟶ X) (rectangle X Y q)
      (smoothRelativeDimensionLocus X.hom q.1.val) inf_le_left)
    (rectangleProjection X Y q)

/-- The comparison is cartesian over the identity of the target stratum. -/
theorem rectangleComparison_isPullback (q : Index X × Index Y) :
    IsPullback (rectangleComparison X Y q).left
      (rectangleProjection X Y q).left
      (Limits.prod.snd : object X q.1 ⨯ object Y q.2 ⟶ object Y q.2).left
      (𝟙 (object Y q.2) : object Y q.2 ⟶ object Y q.2).left := by
  let W := rectangle X Y q
  have hW : IsOpenImmersion W.ι := by
    change IsOpenImmersion (rectangle X Y q).ι
    infer_instance
  letI : Mono (ι (X ⨯ Y) W).left := by
    change Mono W.ι
    exact IsOpenImmersion.mono W.ι (H := hW)
  letI : Mono (ι (X ⨯ Y) W) := Over.mono_of_mono_left _
  letI : Mono (inclusion X q.1) := Over.mono_of_mono_left _
  letI : Mono (inclusion Y q.2) := Over.mono_of_mono_left _
  let j : object X q.1 ⨯ object Y q.2 ⟶ X ⨯ Y :=
    Limits.prod.map (inclusion X q.1) (inclusion Y q.2)
  have hfst : j ≫ Limits.prod.fst =
      Limits.prod.fst ≫ inclusion X q.1 := by simp [j]
  have hsnd : j ≫ Limits.prod.snd =
      Limits.prod.snd ≫ inclusion Y q.2 := by simp [j]
  have hrange : Set.range j.left ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    constructor
    · change (Limits.prod.fst : X ⨯ Y ⟶ X).left (j.left z) ∈
        smoothRelativeDimensionLocus X.hom q.1.val
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hfst]
      exact ((Limits.prod.fst : object X q.1 ⨯ object Y q.2 ⟶ object X q.1).left z).property
    · change (Limits.prod.snd : X ⨯ Y ⟶ Y).left (j.left z) ∈
        smoothRelativeDimensionLocus Y.hom q.2.val
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hsnd]
      exact ((Limits.prod.snd : object X q.1 ⨯ object Y q.2 ⟶ object Y q.2).left z).property
  let l : object X q.1 ⨯ object Y q.2 ⟶ over (X ⨯ Y) W :=
    Over.homMk (IsOpenImmersion.lift W.ι j.left (H := hW) hrange) (by
      change IsOpenImmersion.lift W.ι j.left (H := hW) hrange ≫ (W.ι ≫ (X ⨯ Y).hom) = _
      rw [← Category.assoc, IsOpenImmersion.lift_fac W.ι j.left (H := hW) hrange]
      exact j.w)
  have hl : l ≫ ι (X ⨯ Y) W = j := by
    apply Over.OverMorphism.ext
    exact IsOpenImmersion.lift_fac W.ι j.left (H := hW) hrange
  have hcomp : rectangleComparison X Y q ≫ j = ι (X ⨯ Y) W := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, hfst, ← Category.assoc]
      simp only [rectangleComparison, Limits.prod.lift_fst]
      apply Over.OverMorphism.ext
      exact Scheme.Hom.resLE_comp_ι _ _
    · rw [Category.assoc, hsnd, ← Category.assoc]
      simp only [rectangleComparison, Limits.prod.lift_snd]
      apply Over.OverMorphism.ext
      exact Scheme.Hom.resLE_comp_ι _ _
  letI : Mono j := Limits.prod.map_mono (inclusion X q.1) (inclusion Y q.2)
  have hlj : l ≫ rectangleComparison X Y q = 𝟙 _ := by
    apply (cancel_mono j).mp
    simp only [Category.assoc, hcomp, hl, Category.id_comp]
  have hcl : rectangleComparison X Y q ≫ l = 𝟙 _ := by
    apply (cancel_mono (ι (X ⨯ Y) W)).mp
    simp only [Category.assoc, hl, hcomp, Category.id_comp]
  let e : over (X ⨯ Y) W ≅ object X q.1 ⨯ object Y q.2 :=
    ⟨rectangleComparison X Y q, l, hcl, hlj⟩
  rw [Over.id_left]
  refine @IsPullback.of_horiz_isIso Scheme _ _ _ _ _
    (rectangleComparison X Y q).left (rectangleProjection X Y q).left
    (Limits.prod.snd : object X q.1 ⨯ object Y q.2 ⟶ object Y q.2).left
    (𝟙 (object Y q.2).left)
    (((Over.forget _).mapIso e).isIso_hom) ((Iso.refl _).isIso_hom) ?_
  constructor
  change (rectangleComparison X Y q ≫ Limits.prod.snd).left = _
  simp only [rectangleComparison, Limits.prod.lift_snd]
  exact (Category.comp_id (rectangleProjection X Y q).left).symm

/-- Transport an integral stratum class to the actual open rectangle. -/
def rectangleClass (r : ℤ) (q : Index X × Index Y)
    (c : Integral (object X q.1) (object Y q.2) r) :=
  letI := locallyOfFiniteTypeOver (X ⨯ Y) (rectangle X Y q)
  letI := locallyOfFiniteTypeOver Y (smoothRelativeDimensionLocus Y.hom q.2.val)
  BivariantClass.restrict (fun _ ↦ 0) (rectangleComparison X Y q)
    (rectangleProjection X Y q) (𝟙 (object Y q.2))
    (rectangleComparison_isPullback X Y q) r c

/-- Transport to the actual rectangle is additive. -/
theorem rectangleClass_add (r : ℤ) (q : Index X × Index Y)
    (c d : Integral (object X q.1) (object Y q.2) r) :
    rectangleClass X Y r q (c + d) =
      rectangleClass X Y r q c + rectangleClass X Y r q d := by
  apply BivariantClass.ext (fun _ ↦ 0)
  rfl

/-- Integral class descent, using the Chow-class assembler on every test square. -/
def integralComponentAssembly (r : ℤ) :=
  BivariantClass.ComponentRestriction.assemble (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ Y ⟶ Y) r (rectangle X Y)
    (fun b : Index Y ↦ smoothRelativeDimensionLocus Y.hom b.val) Prod.snd
    (rectangle_cover X Y) (targetStrata_cover Y)
    (rectangle_disjoint X Y)
    (fun b d h ↦ smoothRelativeDimensionLocus_pairwiseDisjoint Y.hom
      (fun e ↦ h (Subtype.ext e)))
    (rectangle_clopen X Y)
    (fun b ↦ smoothRelativeDimensionLocus_isClopen Y.hom b.val)
    (rectangle_le X Y)

/-- Extend a single integral block by zero through component descent. -/
def integralExtendByComponents (r : ℤ) (a : Index X) (b : Index Y) :
    Integral (object X a) (object Y b) r →ₗ[ℤ] Integral X Y r := by
  classical
  letI := locallyOfFiniteTypeOver (X ⨯ Y) (rectangle X Y (a, b))
  letI := locallyOfFiniteTypeOver Y (smoothRelativeDimensionLocus Y.hom b.val)
  let transport : Integral (object X a) (object Y b) r →+
      BivariantClass (fun _ ↦ 0) (rectangleProjection X Y (a, b)) r :=
    AddMonoidHom.mk' (rectangleClass X Y r (a, b))
      (rectangleClass_add X Y r (a, b))
  exact (integralComponentAssembly X Y r).toIntLinearMap.comp
    ((LinearMap.single ℤ (fun q : Index X × Index Y ↦
      BivariantClass (fun _ ↦ 0) (rectangleProjection X Y q) r) (a, b)).comp
      transport.toIntLinearMap)

/-- Rational extension is scalar extension of integral component descent. -/
def extendByComponents (r : ℤ) (a : Index X) (b : Index Y) :
    Rational (object X a) (object Y b) r →ₗ[ℚ] Rational X Y r :=
  (integralExtendByComponents X Y r a b).baseChange ℚ

/-- On pure tensors the new extension computes the integral component assembler. -/
theorem extendByComponents_tmul (r : ℤ) (a : Index X) (b : Index Y)
    (t : ℚ) (c : Integral (object X a) (object Y b) r) :
    extendByComponents X Y r a b (t ⊗ₜ[ℤ] c) =
      t ⊗ₜ[ℤ] integralExtendByComponents X Y r a b c :=
  LinearMap.baseChange_tmul _ _ _

/-- The graph formula agrees with class-level integral descent after scalar extension. -/
theorem extend_eq_extendByComponents (r : ℤ) (a : Index X) (b : Index Y) :
    extend X Y r a b = extendByComponents X Y r a b := by sorry

/-- Reassemble rational blocks through integral class descent and scalar extension. -/
def assembleByComponents (r : ℤ)
    (c : ∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r) :
    Rational X Y r :=
  ∑ᶠ a : Index X, ∑ᶠ b : Index Y, extendByComponents X Y r a b (c a b)

/-- Finite reassembly of a matrix by extension by zero and addition.
The index contains only occurring dimensions, so an empty endpoint gives an empty sum. -/
def assemble (r : ℤ)
    (c : ∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r) :
    Rational X Y r :=
  ∑ᶠ a : Index X, ∑ᶠ b : Index Y, extend X Y r a b (c a b)

/-- The existing finite graph sum computes the class-level descent construction. -/
theorem assemble_eq_assembleByComponents (r : ℤ)
    (c : ∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r) :
    assemble X Y r c = assembleByComponents X Y r c := by
  simp only [assemble, assembleByComponents, extend_eq_extendByComponents]

/-- Reassembly at an empty source is the empty sum. -/
theorem assemble_empty_source [IsEmpty X.left] (r : ℤ)
    (c : ∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r) :
    assemble X Y r c = 0 :=
  finsum_of_isEmpty _

/-- Reassembly at an empty target is the empty sum. -/
theorem assemble_empty_target [IsEmpty Y.left] (r : ℤ)
    (c : ∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r) :
    assemble X Y r c = 0 := by
  simp only [assemble, finsum_of_isEmpty, finsum_zero]

/-- Restriction commutes with degree transport. -/
theorem block_degreeCast {r s : ℤ} (h : r = s)
    (a : Index X) (b : Index Y) (c : Rational X Y r) :
    block X Y s a b (degreeCast h c) = degreeCast h (block X Y r a b c) := by
  cases h
  rfl

/-- Reassembly commutes with degree transport. -/
theorem assemble_degreeCast {r s : ℤ} (h : r = s)
    (c : ∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r) :
    assemble X Y s (fun a b ↦ degreeCast h (c a b)) =
      degreeCast h (assemble X Y r c) := by
  cases h
  rfl

/-- Every correspondence is the finite sum of its extended dimension blocks. -/
theorem assemble_matrix (r : ℤ) (c : Rational X Y r) :
    assemble X Y r (matrix X Y r c) = c := sorry

/-- Correspondences with an empty source vanish. -/
theorem eq_zero_empty_source [IsEmpty X.left] (r : ℤ) (c : Rational X Y r) : c = 0 :=
  (assemble_matrix X Y r c).symm.trans (assemble_empty_source X Y r _)

/-- Correspondences with an empty target vanish. -/
theorem eq_zero_empty_target [IsEmpty Y.left] (r : ℤ) (c : Rational X Y r) : c = 0 :=
  (assemble_matrix X Y r c).symm.trans (assemble_empty_target X Y r _)

/-- Restriction of the finite reassembly recovers every prescribed block. -/
theorem matrix_assemble (r : ℤ)
    (c : ∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r) :
    matrix X Y r (assemble X Y r c) = c := sorry

/-- Class-level descent followed by restriction recovers the prescribed blocks. -/
theorem matrix_assembleByComponents (r : ℤ)
    (c : ∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r) :
    matrix X Y r (assembleByComponents X Y r c) = c := by
  rw [← assemble_eq_assembleByComponents]
  exact matrix_assemble X Y r c

/-- Restriction followed by class-level descent recovers the original class. -/
theorem assembleByComponents_matrix (r : ℤ) (c : Rational X Y r) :
    assembleByComponents X Y r (matrix X Y r c) = c := by
  rw [← assemble_eq_assembleByComponents]
  exact assemble_matrix X Y r c

/-- Class-level descent of blocks with empty source is zero. -/
theorem assembleByComponents_empty_source [IsEmpty X.left] (r : ℤ)
    (c : ∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r) :
    assembleByComponents X Y r c = 0 := by
  rw [← assemble_eq_assembleByComponents]
  exact assemble_empty_source X Y r c

/-- Class-level descent of blocks with empty target is zero. -/
theorem assembleByComponents_empty_target [IsEmpty Y.left] (r : ℤ)
    (c : ∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r) :
    assembleByComponents X Y r c = 0 := by
  rw [← assemble_eq_assembleByComponents]
  exact assemble_empty_target X Y r c

/-- The dimension matrix equivalence has explicit restriction and finite-sum inverse maps. -/
def equiv (r : ℤ) :
    Rational X Y r ≃ₗ[ℚ]
      (∀ a : Index X, ∀ b : Index Y, Rational (object X a) (object Y b) r) where
  toFun := matrix X Y r
  invFun := assemble X Y r
  left_inv := assemble_matrix X Y r
  right_inv := matrix_assemble X Y r
  map_add' c d := funext fun a ↦ funext fun b ↦ (block X Y r a b).map_add c d
  map_smul' t c := funext fun a ↦ funext fun b ↦ (block X Y r a b).map_smul t c

/-- The diagonal block of the identity is the stratum identity. -/
theorem block_identity_diag (a : Index X) :
    block X X 0 a a (rationalGraph (𝟙 X)) = rationalGraph (𝟙 (object X a)) := sorry

/-- The off-diagonal blocks of the identity vanish. -/
theorem block_identity_offDiag (a b : Index X) (h : a ≠ b) :
    block X X 0 a b (rationalGraph (𝟙 X)) = 0 := sorry

/-- Composition is matrix multiplication, summed over the occurring middle dimensions. -/
theorem block_composition (Z : SchemeOverField k) [Smooth Z.hom] [Projective Z.hom]
    (r s : ℤ) (c : Rational X Y r) (d : Rational Y Z s)
    (a : Index X) (e : Index Z) :
    block X Z (r + s) a e (composition X Y Z r s c d) =
      ∑ᶠ b : Index Y, composition (object X a) (object Y b) (object Z e) r s
        (block X Y r a b c) (block Y Z s b e d) := sorry

end Strata

end AlgebraicGeometry.Correspondence
