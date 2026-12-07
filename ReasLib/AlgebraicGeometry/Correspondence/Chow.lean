module

public import ReasLib.AlgebraicGeometry.Correspondence.Chow.PointComparison
public import ReasLib.AlgebraicGeometry.Correspondence.Chow.Composition
public import ReasLib.AlgebraicGeometry.Correspondence.Chow.CycleAction
import all ReasLib.AlgebraicGeometry.Correspondence.Chow.PointComparison
import all ReasLib.AlgebraicGeometry.Correspondence.Chow.CycleAction

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

section RationalConstructions

/-- The canonical identification `CH_(-r)(X) ⊗ ℚ ≃ₗ[ℚ] Corr^r(X, Spec k)`,
obtained from the Chow comparison and the cartesian comparison `X × Spec k ≅ X`. -/
noncomputable def homologyEquiv (X : SchemeOverField k) [Smooth X.hom]
    [Projective X.hom] (r : ℤ) :
    RationalChowHomology X (-r) ≃ₗ[ℚ] Rational X (SchemeOverField.point k) r :=
  let targetGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : X ⨯ SchemeOverField.point k ⟶ SchemeOverField.point k) r
  let forward := fun alpha : RelativeChow (fun _ ↦ 0) X (-r) ↦
        BivariantClass.restrict (fun _ ↦ 0) Limits.prod.fst Limits.prod.snd
          (𝟙 (SchemeOverField.point k))
          (pointProductIsPullback X (𝟙 (SchemeOverField.point k))) r
          ((BivariantClass.chowEquiv X r).invFun alpha)
  let inverse := fun c : Integral X (SchemeOverField.point k) r ↦
        BivariantClass.chowEquiv X r
          (BivariantClass.properPushforward (fun _ ↦ 0)
            (Limits.prod.fst : X ⨯ SchemeOverField.point k ⟶ X)
            (terminal.from X) r (castHom (productFst_comp_toPoint X).symm r c))
  let integralEquiv := @AddEquiv.mk (RelativeChow (fun _ ↦ 0) X (-r))
    (Integral X (SchemeOverField.point k) r) inferInstance targetGroup.toAdd
    (@Equiv.mk _ _ forward inverse sorry sorry) (by
      intro alpha beta
      letI := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (terminal.from X) r
      have h : (BivariantClass.chowEquiv X r).invFun (alpha + beta) =
          BivariantClass.pointwiseAdd (fun _ ↦ 0) (terminal.from X) r
            ((BivariantClass.chowEquiv X r).invFun alpha) ((BivariantClass.chowEquiv X r).invFun beta) :=
        (BivariantClass.ofChow X r).map_add alpha beta
      change forward (alpha + beta) =
        BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd r (forward alpha) (forward beta)
      simp only [forward, h]
      exact restrict_pointwiseAdd _ _ _ _ _ _ _)
  let forwardMap := (@AddEquiv.toIntLinearEquiv _ _ inferInstance targetGroup
    inferInstance (@AddCommGroup.toIntModule _ targetGroup) integralEquiv).toLinearMap
  let inverseEquiv := integralEquiv.symm
  let inverseMap := (@AddEquiv.toIntLinearEquiv _ _ targetGroup inferInstance
    (@AddCommGroup.toIntModule _ targetGroup) inferInstance inverseEquiv).toLinearMap
  { forwardMap.baseChange ℚ with
    invFun := inverseMap.baseChange ℚ
    left_inv := by
      letI := targetGroup
      intro alpha
      change inverseMap.baseChange ℚ (forwardMap.baseChange ℚ alpha) = alpha
      induction alpha using TensorProduct.induction_on with
      | zero =>
          exact (congrArg (inverseMap.baseChange ℚ)
            (forwardMap.baseChange ℚ).map_zero).trans (inverseMap.baseChange ℚ).map_zero
      | tmul a alpha =>
          change inverseMap.baseChange ℚ (forwardMap.baseChange ℚ (a ⊗ₜ[ℤ] alpha)) = _
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          exact congrArg (fun beta ↦ a ⊗ₜ[ℤ] beta) (integralEquiv.left_inv alpha)
      | add alpha beta hα hβ => simp only [map_add, hα, hβ]
    right_inv := by
      letI := targetGroup
      intro alpha
      change forwardMap.baseChange ℚ (inverseMap.baseChange ℚ alpha) = alpha
      induction alpha using TensorProduct.induction_on with
      | zero =>
          exact (congrArg (forwardMap.baseChange ℚ)
            (inverseMap.baseChange ℚ).map_zero).trans (forwardMap.baseChange ℚ).map_zero
      | tmul a alpha =>
          change forwardMap.baseChange ℚ (inverseMap.baseChange ℚ (a ⊗ₜ[ℤ] alpha)) = _
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          exact congrArg (fun beta ↦ a ⊗ₜ[ℤ] beta) (integralEquiv.right_inv alpha)
      | add alpha beta hα hβ => simp only [map_add, hα, hβ] }

private theorem homologyEquiv_cast (X : SchemeOverField k)
    [Smooth X.hom] [Projective X.hom] {r s : ℤ} (h : r = s)
    (alpha : RationalChowHomology X (-r)) :
    homologyEquiv X s (castHomologyDegree (congrArg Neg.neg h) alpha) =
      castDegree h (homologyEquiv X r alpha) := by
  cases h
  simp only [castHomologyDegree_eq_transport, castDegree_eq_transport]

/-- under `homologyEquiv`, the geometric pullback action of a
correspondence is composition with that correspondence. -/
theorem homologyEquiv_pullback
    {X Y : SchemeOverField k} [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] {r s : ℤ}
    (c : Rational X Y r) (alpha : RationalChowHomology Y (-s)) :
    homologyEquiv X (r + s) (pullback X Y r s c alpha) =
      composition X Y (SchemeOverField.point k) r s c (homologyEquiv Y s alpha) := sorry

/-- the canonical identification
`CH^r(X) ⊗ ℚ ≃ₗ[ℚ] Corr^r(Spec k, X)`, obtained by pulling operational
classes across the product comparison `Spec k × X ≅ X`. -/
noncomputable def cohomologyEquiv (X : SchemeOverField k) [Smooth X.hom]
    [Projective X.hom] (r : ℤ) :
    RationalChowCohomology X r ≃ₗ[ℚ] Rational (SchemeOverField.point k) X r :=
  let sourceGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) r
  let targetGroup := BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0)
    (Limits.prod.snd : SchemeOverField.point k ⨯ X ⟶ X) r
  let forward := fun c : BivariantClass (fun _ ↦ 0) (𝟙 X) r ↦
        BivariantClass.restrict (fun _ ↦ 0) Limits.prod.snd
          Limits.prod.snd (𝟙 X)
          (pointProductSndIsPullback X) r c
  let inverse := fun c : Integral (SchemeOverField.point k) X r ↦
        BivariantClass.properPushforwardToTarget (fun _ ↦ 0)
          (Limits.prod.snd : SchemeOverField.point k ⨯ X ⟶ X) r c
  let integralEquiv := @AddEquiv.mk (BivariantClass (fun _ ↦ 0) (𝟙 X) r)
    (Integral (SchemeOverField.point k) X r) sourceGroup.toAdd targetGroup.toAdd
    (@Equiv.mk _ _ forward inverse sorry sorry) (by
      intro c d
      change forward (BivariantClass.pointwiseAdd (fun _ ↦ 0) (𝟙 X) r c d) =
        BivariantClass.pointwiseAdd (fun _ ↦ 0) Limits.prod.snd r (forward c) (forward d)
      exact restrict_pointwiseAdd _ _ _ _ _ c d)
  let forwardMap := (@AddEquiv.toIntLinearEquiv _ _ sourceGroup targetGroup
    (@AddCommGroup.toIntModule _ sourceGroup) (@AddCommGroup.toIntModule _ targetGroup)
    integralEquiv).toLinearMap
  let inverseEquiv := integralEquiv.symm
  let inverseMap := (@AddEquiv.toIntLinearEquiv _ _ targetGroup sourceGroup
    (@AddCommGroup.toIntModule _ targetGroup) (@AddCommGroup.toIntModule _ sourceGroup)
    inverseEquiv).toLinearMap
  { forwardMap.baseChange ℚ with
    invFun := inverseMap.baseChange ℚ
    left_inv := by
      letI := sourceGroup
      letI := targetGroup
      intro alpha
      change inverseMap.baseChange ℚ (forwardMap.baseChange ℚ alpha) = alpha
      induction alpha using TensorProduct.induction_on with
      | zero =>
          exact (congrArg (inverseMap.baseChange ℚ)
            (forwardMap.baseChange ℚ).map_zero).trans (inverseMap.baseChange ℚ).map_zero
      | tmul a alpha =>
          change inverseMap.baseChange ℚ (forwardMap.baseChange ℚ (a ⊗ₜ[ℤ] alpha)) = _
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          exact congrArg (fun beta ↦ a ⊗ₜ[ℤ] beta) (integralEquiv.left_inv alpha)
      | add alpha beta hα hβ => simp only [map_add, hα, hβ]
    right_inv := by
      letI := sourceGroup
      letI := targetGroup
      intro alpha
      change forwardMap.baseChange ℚ (inverseMap.baseChange ℚ alpha) = alpha
      induction alpha using TensorProduct.induction_on with
      | zero =>
          exact (congrArg (forwardMap.baseChange ℚ)
            (inverseMap.baseChange ℚ).map_zero).trans (forwardMap.baseChange ℚ).map_zero
      | tmul a alpha =>
          change forwardMap.baseChange ℚ (inverseMap.baseChange ℚ (a ⊗ₜ[ℤ] alpha)) = _
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
          exact congrArg (fun beta ↦ a ⊗ₜ[ℤ] beta) (integralEquiv.right_inv alpha)
      | add alpha beta hα hβ => simp only [map_add, hα, hβ] }

private theorem cohomologyEquiv_cast (X : SchemeOverField k)
    [Smooth X.hom] [Projective X.hom] {r s : ℤ} (h : r = s)
    (alpha : RationalChowCohomology X r) :
    cohomologyEquiv X s (castCohomologyDegree h alpha) =
      castDegree h (cohomologyEquiv X r alpha) := by
  cases h
  simp only [castCohomologyDegree_eq_transport, castDegree_eq_transport]

/-- under `cohomologyEquiv`, the geometric pushforward action of a
correspondence is composition with that correspondence. -/
theorem cohomologyEquiv_pushforward
    {X Y : SchemeOverField k} [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] {r s : ℤ}
    (c : Rational X Y r) (alpha : RationalChowCohomology X s) :
    cohomologyEquiv Y (s + r) (pushforward X Y r s c alpha) =
      composition (SchemeOverField.point k) X Y s r (cohomologyEquiv X s alpha) c := sorry

/-- pullback of rational Chow cycles is compatible with
composition of correspondences: `(d ∘ c)⁺ α = c⁺ (d⁺ α)`. -/
theorem pullback_composition
    {X Y Z : SchemeOverField k} [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] [Smooth Z.hom] [Projective Z.hom]
    {r s t : ℤ} (c : Rational X Y r) (d : Rational Y Z s)
    (alpha : RationalChowHomology Z (-t)) :
    castHomologyDegree (congrArg Neg.neg (add_assoc r s t))
        (pullback X Z (r + s) t (composition X Y Z r s c d) alpha) =
      pullback X Y r (s + t) c (pullback Y Z s t d alpha) := by
  apply (homologyEquiv X (r + (s + t))).injective
  calc
    _ = castDegree (add_assoc r s t)
        (homologyEquiv X ((r + s) + t)
          (pullback X Z (r + s) t (composition X Y Z r s c d) alpha)) :=
      homologyEquiv_cast X (add_assoc r s t) _
    _ = _ := by
      simpa only [homologyEquiv_pullback] using
        (composition_assoc c d (homologyEquiv Z t alpha))

/-- pushforward of rational Chow cycles is compatible with
composition of correspondences: `(d ∘ c)₍*₎ α = d₍*₎ (c₍*₎ α)`. -/
theorem pushforward_composition
    {X Y Z : SchemeOverField k} [Smooth X.hom] [Projective X.hom]
    [Smooth Y.hom] [Projective Y.hom] [Smooth Z.hom] [Projective Z.hom]
    {r s t : ℤ} (c : Rational X Y r) (d : Rational Y Z s)
    (alpha : RationalChowCohomology X t) :
    castCohomologyDegree (add_assoc t r s).symm
        (pushforward X Z (r + s) t (composition X Y Z r s c d) alpha) =
      pushforward Y Z s (t + r) d (pushforward X Y r t c alpha) := by
  apply (cohomologyEquiv Z ((t + r) + s)).injective
  simp only [cohomologyEquiv_cast, cohomologyEquiv_pushforward]
  have h := congrArg (castDegree (add_assoc t r s).symm)
    (composition_assoc (cohomologyEquiv X t alpha) c d)
  simpa only [castDegree_symm_apply_apply] using h.symm


end RationalConstructions

end AlgebraicGeometry.Correspondence
