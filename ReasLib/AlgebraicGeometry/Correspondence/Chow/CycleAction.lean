module

public import ReasLib.AlgebraicGeometry.Correspondence.Chow.Composition
import all ReasLib.AlgebraicGeometry.Correspondence.Chow.PointComparison

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

section RationalConstructions

/-- Transport a rational correspondence along an equality of grading indices. -/
def castDegree {X Y : SchemeOverField k} [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] {r s : ℤ} (h : r = s) :
    Rational X Y r →ₗ[ℚ] Rational X Y s :=
  let sourceGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ Y ⟶ Y) r
  let targetGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ Y ⟶ Y) s
  @LinearMap.baseChange ℤ ℚ (Integral X Y r) (Integral X Y s) inferInstance
    inferInstance inferInstance sourceGroup.toAddCommMonoid targetGroup.toAddCommMonoid
    (@AddCommGroup.toIntModule _ sourceGroup) (@AddCommGroup.toIntModule _ targetGroup)
    (@AddMonoidHom.toIntLinearMap _ _ sourceGroup targetGroup
      (BivariantClass.Nonnegative.castGrading (fun _ ↦ 0) h))

/-- The rational grading transport acts by scalar extension of the integral transport. -/
theorem castDegree_apply {X Y : SchemeOverField k} [LocallyOfFiniteType X.hom]
    [LocallyOfFiniteType Y.hom] {r s : ℤ} (h : r = s) (c : Rational X Y r) :
    castDegree h c =
      @LinearMap.baseChange ℤ ℚ (Integral X Y r) (Integral X Y s) inferInstance
        inferInstance inferInstance
        (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
          (Limits.prod.snd : X ⨯ Y ⟶ Y) r).toAddCommMonoid
        (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
          (Limits.prod.snd : X ⨯ Y ⟶ Y) s).toAddCommMonoid
        (@AddCommGroup.toIntModule _ (BivariantClass.pointwiseAddCommGroup
          (fun _ ↦ 0) (Limits.prod.snd : X ⨯ Y ⟶ Y) r))
        (@AddCommGroup.toIntModule _ (BivariantClass.pointwiseAddCommGroup
          (fun _ ↦ 0) (Limits.prod.snd : X ⨯ Y ⟶ Y) s))
        (@AddMonoidHom.toIntLinearMap _ _
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
            (Limits.prod.snd : X ⨯ Y ⟶ Y) r)
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
            (Limits.prod.snd : X ⨯ Y ⟶ Y) s)
          (BivariantClass.Nonnegative.castGrading (fun _ ↦ 0) h)) c := rfl

/-- Transport rational Chow homology along an equality of homological degrees. -/
def castHomologyDegree {X : SchemeOverField k} [LocallyOfFiniteType X.hom]
    {m n : ℤ} (h : m = n) :
    RationalChowHomology X m →ₗ[ℚ] RationalChowHomology X n :=
  (RelativeChow.castDegree (fun _ ↦ 0) h).toIntLinearMap.baseChange ℚ

/-- Homological grading transport is scalar extension of integral grading transport. -/
theorem castHomologyDegree_apply {X : SchemeOverField k} [LocallyOfFiniteType X.hom]
    {m n : ℤ} (h : m = n) (alpha : RationalChowHomology X m) :
    castHomologyDegree h alpha =
      (RelativeChow.castDegree (fun _ ↦ 0) h).toIntLinearMap.baseChange ℚ alpha := rfl

/-- Transport rational operational Chow cohomology along an equality of degrees. -/
def castCohomologyDegree {X : SchemeOverField k} [LocallyOfFiniteType X.hom]
    {r s : ℤ} (h : r = s) :
    RationalChowCohomology X r →ₗ[ℚ] RationalChowCohomology X s :=
  let sourceGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) r
  let targetGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) s
  @LinearMap.baseChange ℤ ℚ (BivariantClass (fun _ ↦ 0) (𝟙 X) r)
    (BivariantClass (fun _ ↦ 0) (𝟙 X) s) inferInstance inferInstance inferInstance
    sourceGroup.toAddCommMonoid targetGroup.toAddCommMonoid
    (@AddCommGroup.toIntModule _ sourceGroup) (@AddCommGroup.toIntModule _ targetGroup)
    (@AddMonoidHom.toIntLinearMap _ _ sourceGroup targetGroup
      (BivariantClass.Nonnegative.castGrading (fun _ ↦ 0) h))

/-- Cohomological grading transport is scalar extension of integral grading transport. -/
theorem castCohomologyDegree_apply {X : SchemeOverField k} [LocallyOfFiniteType X.hom]
    {r s : ℤ} (h : r = s) (alpha : RationalChowCohomology X r) :
    castCohomologyDegree h alpha =
      @LinearMap.baseChange ℤ ℚ (BivariantClass (fun _ ↦ 0) (𝟙 X) r)
        (BivariantClass (fun _ ↦ 0) (𝟙 X) s) inferInstance inferInstance inferInstance
        (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) r).toAddCommMonoid
        (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) s).toAddCommMonoid
        (@AddCommGroup.toIntModule _
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) r))
        (@AddCommGroup.toIntModule _
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) s))
        (@AddMonoidHom.toIntLinearMap _ _
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) r)
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) s)
          (BivariantClass.Nonnegative.castGrading (fun _ ↦ 0) h)) alpha := rfl

/-- Rational grading transport is transport along equality of degrees. -/
theorem castDegree_eq_transport {X Y : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {r s : ℤ} (h : r = s) (c : Rational X Y r) : castDegree h c = h ▸ c := by
  cases h
  letI := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (Limits.prod.snd : X ⨯ Y ⟶ Y) r
  change castDegree (rfl : r = r) c = c
  induction c using TensorProduct.induction_on with
  | zero => exact (castDegree rfl).map_zero
  | tmul a c => simp [castDegree, BivariantClass.Nonnegative.castGrading]
  | add c d hc hd => simp only [map_add, hc, hd]

/-- Transport followed by its inverse cancels. -/
theorem castDegree_symm_apply_apply {X Y : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {r s : ℤ} (h : r = s) (c : Rational X Y r) :
    castDegree h.symm (castDegree h c) = c := by
  cases h
  simp only [castDegree_eq_transport]

/-- Grading transport along reflexivity fixes every rational correspondence. -/
theorem castDegree_rfl {X Y : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {r : ℤ} (c : Rational X Y r) : castDegree rfl c = c :=
  castDegree_eq_transport rfl c

/-- Successive grading transports compose. -/
theorem castDegree_trans {X Y : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    {r s t : ℤ} (h : r = s) (h' : s = t) (c : Rational X Y r) :
    castDegree h' (castDegree h c) = castDegree (h.trans h') c := by
  cases h
  cases h'
  simp only [castDegree_eq_transport]

/-- Composition commutes with transport of the two grading indices. -/
theorem composition_castDegree {X Y Z : SchemeOverField k}
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    [LocallyOfFiniteType Z.hom] [Projective Y.hom]
    {r r' s s' : ℤ} (hr : r = r') (hs : s = s')
    (f : Rational X Y r) (g : Rational Y Z s) :
    composition X Y Z r' s' (castDegree hr f) (castDegree hs g) =
      castDegree (congrArg₂ (· + ·) hr hs) (composition X Y Z r s f g) := by
  cases hr
  cases hs
  simp only [castDegree_eq_transport]

private theorem castHomologyDegree_eq_transport {X : SchemeOverField k}
    [LocallyOfFiniteType X.hom] {m n : ℤ} (h : m = n) (alpha : RationalChowHomology X m) :
    castHomologyDegree h alpha = h ▸ alpha := by
  cases h
  change castHomologyDegree (rfl : m = m) alpha = alpha
  induction alpha using TensorProduct.induction_on with
  | zero => exact (castHomologyDegree rfl).map_zero
  | tmul a alpha =>
      simp [castHomologyDegree, RelativeChow.castDegree, ChowGroup.reindex, AddEquiv.cast]
  | add alpha beta hα hβ => simp only [map_add, hα, hβ]

private theorem castCohomologyDegree_eq_transport {X : SchemeOverField k}
    [LocallyOfFiniteType X.hom] {r s : ℤ} (h : r = s) (alpha : RationalChowCohomology X r) :
    castCohomologyDegree h alpha = h ▸ alpha := by
  cases h
  letI := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) r
  change castCohomologyDegree (rfl : r = r) alpha = alpha
  induction alpha using TensorProduct.induction_on with
  | zero => exact (castCohomologyDegree rfl).map_zero
  | tmul a alpha => simp [castCohomologyDegree, BivariantClass.Nonnegative.castGrading]
  | add alpha beta hα hβ => simp only [map_add, hα, hβ]

/-- The product projection followed by the structure map is the projection to the point. -/
theorem productFst_comp_toPoint (X : SchemeOverField k) :
    (Limits.prod.fst : X ⨯ SchemeOverField.point k ⟶ X) ≫ terminal.from X =
      (Limits.prod.snd : X ⨯ SchemeOverField.point k ⟶ SchemeOverField.point k) := by
  exact terminal.hom_ext _ _

/-- Pulling the identity of `X` back along the second projection from
`Spec k × X` gives the cartesian square presenting that projection. -/
theorem pointProductSndIsPullback (X : SchemeOverField k) :
    IsPullback
      (Limits.prod.snd : SchemeOverField.point k ⨯ X ⟶ X).left
      (Limits.prod.snd : SchemeOverField.point k ⨯ X ⟶ X).left
      (𝟙 X : X ⟶ X).left
      (𝟙 X : X ⟶ X).left := by
  haveI : IsIso (Limits.prod.snd : SchemeOverField.point k ⨯ X ⟶ X).left := by
    change IsIso ((Over.forget _).map (Limits.prod.leftUnitor X).hom)
    infer_instance
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- Pulling the identity of `X` back along the first projection from `X × Y`
gives the cartesian square presenting that projection. -/
theorem productFstIdentityIsPullback (X Y : SchemeOverField k) :
    IsPullback
      (Limits.prod.fst : X ⨯ Y ⟶ X).left
      (𝟙 (X ⨯ Y) : X ⨯ Y ⟶ X ⨯ Y).left
      (𝟙 X : X ⟶ X).left
      (Limits.prod.fst : X ⨯ Y ⟶ X).left := by
  exact IsPullback.of_id_snd

/-- The grading identity for the action of a degree-`r` correspondence on
homological degree `-s`. -/
theorem pullbackDegree (r s : ℤ) : -s - r = -(r + s) := by
  simp [sub_eq_add_neg, add_comm]

/-- Pullback of rational Chow homology by a rational correspondence, defined by
capping on `X × Y` and proper pushforward along the first projection. -/
def pullback (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (r s : ℤ) :
    Rational X Y r →ₗ[ℚ]
      RationalChowHomology Y (-s) →ₗ[ℚ] RationalChowHomology X (-(r + s)) :=
  let sourceGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ Y ⟶ Y) r
  let integralValue := fun (c : Integral X Y r)
      (alpha : RelativeChow (fun _ ↦ 0) Y (-s)) ↦
    ChowGroup.map (fun _ ↦ 0) (X ⨯ Y) X Limits.prod.fst (-(r + s))
      (RelativeChow.castDegree (fun _ ↦ 0) (pullbackDegree r s)
        (c.cap (𝟙 (X ⨯ Y)) Limits.prod.snd (𝟙 Y) IsPullback.of_id_fst (-s) alpha))
  let integralPullback := @LinearMap.mk₂ ℤ inferInstance (Integral X Y r)
    (RelativeChow (fun _ ↦ 0) Y (-s)) (RelativeChow (fun _ ↦ 0) X (-(r + s)))
    sourceGroup.toAddCommMonoid inferInstance inferInstance
    (@AddCommGroup.toIntModule _ sourceGroup) inferInstance inferInstance integralValue
    (by
      intro c d alpha
      change integralValue (BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd r c d)
        alpha = integralValue c alpha + integralValue d alpha
      simp [integralValue, BivariantClass.pointwiseAdd])
    (by
      intro n c alpha
      letI := sourceGroup
      let f : Integral X Y r →+ RelativeChow (fun _ ↦ 0) X (-(r + s)) :=
        AddMonoidHom.mk' (fun d ↦ integralValue d alpha) (by
          intro d e
          change integralValue
            (BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd r d e) alpha = _
          simp [integralValue, BivariantClass.pointwiseAdd])
      exact map_zsmul f n c)
    (by
      intro c alpha beta
      simp [integralValue])
    (by
      intro n c alpha
      simpa [integralValue] using
        map_zsmul
          ((ChowGroup.map (fun _ ↦ 0) (X ⨯ Y) X Limits.prod.fst (-(r + s))).comp
            ((RelativeChow.castDegree (fun _ ↦ 0) (pullbackDegree r s)).comp
              (c.cap (𝟙 (X ⨯ Y)) Limits.prod.snd (𝟙 Y)
                IsPullback.of_id_fst (-s)))) n alpha)
  @LinearMap.baseChange₂ ℤ ℚ _ _ _ inferInstance inferInstance inferInstance
    sourceGroup.toAddCommMonoid (@AddCommGroup.toIntModule _ sourceGroup)
    inferInstance inferInstance inferInstance inferInstance integralPullback

/-- On pure tensors, correspondence pullback is the rationalization of cap followed
by pushforward along the first projection. -/
theorem pullback_tmul (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (r s : ℤ) (a b : ℚ)
    (c : Integral X Y r) (alpha : RelativeChow (fun _ ↦ 0) Y (-s)) :
    pullback X Y r s
        (@TensorProduct.tmul ℤ inferInstance ℚ (Integral X Y r) inferInstance
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
            (Limits.prod.snd : X ⨯ Y ⟶ Y) r).toAddCommMonoid inferInstance
          (@AddCommGroup.toIntModule _ (BivariantClass.pointwiseAddCommGroup
            (fun _ ↦ 0) (Limits.prod.snd : X ⨯ Y ⟶ Y) r)) a c)
        (b ⊗ₜ[ℤ] alpha) =
      (a * b) ⊗ₜ[ℤ]
        ChowGroup.map (fun _ ↦ 0) (X ⨯ Y) X Limits.prod.fst (-(r + s))
          (RelativeChow.castDegree (fun _ ↦ 0) (pullbackDegree r s)
            (c.cap (𝟙 (X ⨯ Y)) Limits.prod.snd (𝟙 Y)
              IsPullback.of_id_fst (-s) alpha)) := by
  simp [pullback, LinearMap.baseChange₂, TensorProduct.smul_tmul', smul_eq_mul]

/-- Pushforward of rational operational Chow cohomology by a rational correspondence,
defined by pullback to `X × Y`, bivariant composition, and proper pushforward. -/
def pushforward (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (r s : ℤ) :
    Rational X Y r →ₗ[ℚ]
      RationalChowCohomology X s →ₗ[ℚ] RationalChowCohomology Y (s + r) :=
  let sourceGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ Y ⟶ Y) r
  let middleGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) s
  let targetGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 Y) (s + r)
  let integralValue := fun (c : Integral X Y r)
      (alpha : BivariantClass (fun _ ↦ 0) (𝟙 X) s) ↦
    let pulled := BivariantClass.restrict (fun _ ↦ 0)
      (Limits.prod.fst : X ⨯ Y ⟶ X) (𝟙 (X ⨯ Y))
      (Limits.prod.fst : X ⨯ Y ⟶ X) (productFstIdentityIsPullback X Y) s alpha
    let productClass := (Category.id_comp (Limits.prod.snd : X ⨯ Y ⟶ Y)) ▸
      BivariantClass.comp (fun _ ↦ 0) (𝟙 (X ⨯ Y))
        (Limits.prod.snd : X ⨯ Y ⟶ Y) pulled c
    BivariantClass.properPushforwardToTarget (fun _ ↦ 0)
      (Limits.prod.snd : X ⨯ Y ⟶ Y) (s + r) productClass
  let integralPushforward := @LinearMap.mk₂ ℤ inferInstance (Integral X Y r)
    (BivariantClass (fun _ ↦ 0) (𝟙 X) s)
    (BivariantClass (fun _ ↦ 0) (𝟙 Y) (s + r)) sourceGroup.toAddCommMonoid
    middleGroup.toAddCommMonoid targetGroup.toAddCommMonoid
    (@AddCommGroup.toIntModule _ sourceGroup) (@AddCommGroup.toIntModule _ middleGroup)
    (@AddCommGroup.toIntModule _ targetGroup) integralValue
    (by
      intro c d alpha
      change integralValue (BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd r c d)
        alpha = BivariantClass.pointwiseAdd (fun _ ↦ 0) (𝟙 Y) (s + r)
          (integralValue c alpha) (integralValue d alpha)
      simp only [integralValue, comp_pointwiseAdd_right]
      exact properPushforwardToTarget_pointwiseAdd _ _ _ _)
    (by
      intro n c alpha
      letI := sourceGroup
      letI := targetGroup
      let f : Integral X Y r →+ BivariantClass (fun _ ↦ 0) (𝟙 Y) (s + r) :=
        AddMonoidHom.mk' (fun d ↦ integralValue d alpha) (by
          intro d e
          change integralValue
            (BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd r d e) alpha =
              BivariantClass.pointwiseAdd (fun _ ↦ 0) (𝟙 Y) (s + r)
                (integralValue d alpha) (integralValue e alpha)
          simp only [integralValue, comp_pointwiseAdd_right]
          exact properPushforwardToTarget_pointwiseAdd _ _ _ _)
      exact map_zsmul f n c)
    (by
      intro c alpha beta
      change integralValue c (BivariantClass.pointwiseAdd (fun _ ↦ 0) (𝟙 X) s alpha beta) =
        BivariantClass.pointwiseAdd (fun _ ↦ 0) (𝟙 Y) (s + r)
          (integralValue c alpha) (integralValue c beta)
      simp only [integralValue, restrict_pointwiseAdd, comp_pointwiseAdd_left]
      exact properPushforwardToTarget_pointwiseAdd _ _ _ _)
    (by
      intro n c alpha
      letI := middleGroup
      letI := targetGroup
      let f : BivariantClass (fun _ ↦ 0) (𝟙 X) s →+
          BivariantClass (fun _ ↦ 0) (𝟙 Y) (s + r) :=
        AddMonoidHom.mk' (integralValue c) (by
          intro beta gamma
          change integralValue c
            (BivariantClass.pointwiseAdd (fun _ ↦ 0) (𝟙 X) s beta gamma) =
              BivariantClass.pointwiseAdd (fun _ ↦ 0) (𝟙 Y) (s + r)
                (integralValue c beta) (integralValue c gamma)
          simp only [integralValue, restrict_pointwiseAdd, comp_pointwiseAdd_left]
          exact properPushforwardToTarget_pointwiseAdd _ _ _ _)
      exact map_zsmul f n alpha)
  @LinearMap.baseChange₂ ℤ ℚ _ _ _ inferInstance inferInstance inferInstance
    sourceGroup.toAddCommMonoid (@AddCommGroup.toIntModule _ sourceGroup)
    middleGroup.toAddCommMonoid (@AddCommGroup.toIntModule _ middleGroup)
    targetGroup.toAddCommMonoid (@AddCommGroup.toIntModule _ targetGroup) integralPushforward

/-- On pure tensors, correspondence pushforward is the rationalization of pullback
to the product, bivariant composition, and proper pushforward. -/
theorem pushforward_tmul (X Y : SchemeOverField k) [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] (r s : ℤ) (a b : ℚ)
    (c : Integral X Y r) (alpha : BivariantClass (fun _ ↦ 0) (𝟙 X) s) :
    pushforward X Y r s
        (@TensorProduct.tmul ℤ inferInstance ℚ (Integral X Y r) inferInstance
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
            (Limits.prod.snd : X ⨯ Y ⟶ Y) r).toAddCommMonoid inferInstance
          (@AddCommGroup.toIntModule _ (BivariantClass.pointwiseAddCommGroup
            (fun _ ↦ 0) (Limits.prod.snd : X ⨯ Y ⟶ Y) r)) a c)
        (@TensorProduct.tmul ℤ inferInstance ℚ
          (BivariantClass (fun _ ↦ 0) (𝟙 X) s) inferInstance
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) s).toAddCommMonoid
          inferInstance (@AddCommGroup.toIntModule _
            (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) s)) b alpha) =
      @TensorProduct.tmul ℤ inferInstance ℚ
        (BivariantClass (fun _ ↦ 0) (𝟙 Y) (s + r)) inferInstance
        (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 Y) (s + r)).toAddCommMonoid
        inferInstance (@AddCommGroup.toIntModule _
          (BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 Y) (s + r))) (a * b)
        (BivariantClass.properPushforwardToTarget (fun _ ↦ 0)
          (Limits.prod.snd : X ⨯ Y ⟶ Y) (s + r)
          ((Category.id_comp (Limits.prod.snd : X ⨯ Y ⟶ Y)) ▸
            BivariantClass.comp (fun _ ↦ 0) (𝟙 (X ⨯ Y))
              (Limits.prod.snd : X ⨯ Y ⟶ Y)
              (BivariantClass.restrict (fun _ ↦ 0)
                (Limits.prod.fst : X ⨯ Y ⟶ X) (𝟙 (X ⨯ Y))
                (Limits.prod.fst : X ⨯ Y ⟶ X)
                (productFstIdentityIsPullback X Y) s alpha) c)) := by
  simp [pushforward, LinearMap.baseChange₂, TensorProduct.smul_tmul', smul_eq_mul]

/-- composition of rational Chow correspondences is
`ℚ`-linear in the first correspondence. -/
theorem composition_linear_left
    {X Y Z : SchemeOverField k} [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] [Smooth Z.hom] [Projective Z.hom]
    {r s : ℤ} (a b : ℚ) (c₁ c₂ : Rational X Y r) (d : Rational Y Z s) :
    composition X Y Z r s (a • c₁ + b • c₂) d =
      a • composition X Y Z r s c₁ d + b • composition X Y Z r s c₂ d := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

/-- composition of rational Chow correspondences is
`ℚ`-linear in the second correspondence. -/
theorem composition_linear_right
    {X Y Z : SchemeOverField k} [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] [Smooth Z.hom] [Projective Z.hom]
    {r s : ℤ} (a b : ℚ) (c : Rational X Y r) (d₁ d₂ : Rational Y Z s) :
    composition X Y Z r s c (a • d₁ + b • d₂) =
      a • composition X Y Z r s c d₁ + b • composition X Y Z r s c d₂ := by
  simp only [map_add, map_smul]

/-- composition of rational Chow correspondences is associative,
after the named canonical transport of its grading. -/
theorem composition_assoc
    {X Y Z W : SchemeOverField k} [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] [Smooth Z.hom] [Projective Z.hom]
    [Smooth W.hom] [Projective W.hom] {r s t : ℤ}
    (c : Rational X Y r) (d : Rational Y Z s) (e : Rational Z W t) :
    castDegree (add_assoc r s t)
        (composition X Z W (r + s) t (composition X Y Z r s c d) e) =
      composition X Y W r (s + t) c (composition Y Z W s t d e) := sorry

end RationalConstructions

end AlgebraicGeometry.Correspondence
