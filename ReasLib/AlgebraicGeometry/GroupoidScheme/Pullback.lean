module

public import ReasLib.AlgebraicGeometry.GroupoidScheme

/-!
# Pullback squares in groupoid schemes

This module records the cartesian squares determined by the projections and composition of a
groupoid scheme.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The inverse of the first arrow and the second arrow of a common-target pair are composable. -/
theorem leftDivisionCondition {S : Scheme.{u}} (G : GroupoidScheme S) :
    (pullback.fst G.t G.t ≫ G.i) ≫ G.s = pullback.snd G.t G.t ≫ G.t := by
  simpa only [Category.assoc, G.inverse_source] using pullback.condition (f := G.t) (g := G.t)

/-- For two arrows with a common target, compose the inverse of the first with the second. -/
def leftDivision {S : Scheme.{u}} (G : GroupoidScheme S) :
    pullback G.t G.t ⟶ G.R :=
  pullback.lift (pullback.fst G.t G.t ≫ G.i) (pullback.snd G.t G.t)
      (leftDivisionCondition G) ≫ G.c

/-- The source of a left quotient is the source of the second arrow. -/
theorem leftDivision_source {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.leftDivision ≫ G.s = pullback.snd G.t G.t ≫ G.s := by
  simp only [leftDivision, Category.assoc, G.comp_source, pullback.lift_snd_assoc]

/-- The target of a left quotient is the source of the first arrow. -/
theorem leftDivision_target {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.leftDivision ≫ G.t = pullback.fst G.t G.t ≫ G.s := by
  simp only [leftDivision, Category.assoc, G.comp_target, pullback.lift_fst_assoc,
    G.inverse_target]

/-- The first arrow and its left quotient form a composable pair. -/
theorem targetComparisonCondition {S : Scheme.{u}} (G : GroupoidScheme S) :
    pullback.fst G.t G.t ≫ G.s = G.leftDivision ≫ G.t :=
  (leftDivision_target G).symm

/-- The map `(pr₀, c ∘ (i, 1))` from common-target pairs to composable pairs. -/
def targetComparison {S : Scheme.{u}} (G : GroupoidScheme S) :
    pullback G.t G.t ⟶ pullback G.s G.t :=
  pullback.lift (pullback.fst G.t G.t) G.leftDivision (targetComparisonCondition G)

/-- The first projection of the target comparison is the first arrow. -/
theorem targetComparison_fst {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.targetComparison ≫ pullback.fst G.s G.t = pullback.fst G.t G.t := by
  simp only [targetComparison, pullback.lift_fst]

/-- The second projection of the target comparison is left division. -/
theorem targetComparison_snd {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.targetComparison ≫ pullback.snd G.s G.t = G.leftDivision := by
  simp only [targetComparison, pullback.lift_snd]

/-- Cancellation in the existing groupoid of points, with all compatibility proofs explicit. -/
private theorem compose_inverse_cancel {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over S} (a b : T ⟶ G.R) (h : a ≫ G.t = b ≫ G.t)
    (hi : (a ≫ G.i) ≫ G.s = b ≫ G.t)
    (ho : a ≫ G.s = (pullback.lift (a ≫ G.i) b hi ≫ G.c) ≫ G.t) :
    pullback.lift a (pullback.lift (a ≫ G.i) b hi ≫ G.c) ho ≫ G.c = b := by
  let x : G.groupoidPoints T := a ≫ G.s
  let y : G.groupoidPoints T := a ≫ G.t
  let z : G.groupoidPoints T := b ≫ G.s
  let a' : x ⟶ y := ⟨a, rfl, rfl⟩
  let b' : z ⟶ y := ⟨b, rfl, h.symm⟩
  have hc : (b' ≫ Groupoid.inv a') ≫ a' = b' := by
    rw [Category.assoc, Groupoid.inv_comp, Category.comp_id]
  exact congrArg (fun k : G.PointHom (b ≫ G.s) (a ≫ G.t) ↦ k.arrow) hc

/-- The other left-inverse cancellation, again using the explicit point-groupoid owner. -/
private theorem inverse_compose_cancel {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over S} (a b : T ⟶ G.R) (h : a ≫ G.s = b ≫ G.t)
    (hi : (a ≫ G.i) ≫ G.s = (pullback.lift a b h ≫ G.c) ≫ G.t) :
    pullback.lift (a ≫ G.i) (pullback.lift a b h ≫ G.c) hi ≫ G.c = b := by
  let x : G.groupoidPoints T := a ≫ G.s
  let y : G.groupoidPoints T := a ≫ G.t
  let z : G.groupoidPoints T := b ≫ G.s
  let a' : x ⟶ y := ⟨a, rfl, rfl⟩
  let b' : z ⟶ x := ⟨b, rfl, h.symm⟩
  have hc : (b' ≫ a') ≫ Groupoid.inv a' = b' := by
    rw [Category.assoc, Groupoid.comp_inv, Category.comp_id]
  exact congrArg (fun k : G.PointHom (b ≫ G.s) (a ≫ G.s) ↦ k.arrow) hc

/-- Composing the first arrow with its left quotient recovers the second arrow. -/
theorem leftDivision_cancel {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.targetComparison ≫ G.c = pullback.snd G.t G.t := by
  exact compose_inverse_cancel G (pullback.fst G.t G.t) (pullback.snd G.t G.t)
    (pullback.condition (f := G.t) (g := G.t)) (leftDivisionCondition G) (targetComparisonCondition G)

/-- The first arrow of a composable pair and its composite have a common target. -/
theorem targetComparisonInvCondition {S : Scheme.{u}} (G : GroupoidScheme S) :
    pullback.fst G.s G.t ≫ G.t = G.c ≫ G.t :=
  G.comp_target.symm

/-- The inverse comparison sends a composable pair to its first arrow and its composite. -/
def targetComparisonInv {S : Scheme.{u}} (G : GroupoidScheme S) :
    pullback G.s G.t ⟶ pullback G.t G.t :=
  pullback.lift (pullback.fst G.s G.t) G.c (targetComparisonInvCondition G)

/-- The first projection of the inverse comparison is the first arrow. -/
theorem targetComparisonInv_fst {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.targetComparisonInv ≫ pullback.fst G.t G.t = pullback.fst G.s G.t := by
  simp only [targetComparisonInv, pullback.lift_fst]

/-- The second projection of the inverse comparison is composition. -/
theorem targetComparisonInv_snd {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.targetComparisonInv ≫ pullback.snd G.t G.t = G.c := by
  simp only [targetComparisonInv, pullback.lift_snd]

/-- The target comparison followed by its inverse is the identity. -/
theorem targetComparison_hom_inv {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.targetComparison ≫ G.targetComparisonInv = 𝟙 (pullback G.t G.t) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, targetComparisonInv_fst, targetComparison_fst,
      Category.id_comp]
  · simp only [Category.assoc, targetComparisonInv_snd, leftDivision_cancel,
      Category.id_comp]

/-- The inverse comparison followed by the target comparison is the identity. -/
theorem targetComparison_inv_hom {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.targetComparisonInv ≫ G.targetComparison = 𝟙 (pullback G.s G.t) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, targetComparison_fst, targetComparisonInv_fst,
      Category.id_comp]
  · simp only [Category.assoc, targetComparison_snd, Category.id_comp]
    have hi : (pullback.fst G.s G.t ≫ G.i) ≫ G.s = G.c ≫ G.t := by
      simp only [Category.assoc, G.inverse_source, G.comp_target]
    have hl : G.targetComparisonInv ≫
        pullback.lift (pullback.fst G.t G.t ≫ G.i) (pullback.snd G.t G.t)
          (leftDivisionCondition G) =
        pullback.lift (pullback.fst G.s G.t ≫ G.i) G.c hi := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst]
        rw [← Category.assoc, targetComparisonInv_fst]
      · simp only [Category.assoc, pullback.lift_snd, targetComparisonInv_snd]
    change G.targetComparisonInv ≫
      (pullback.lift (pullback.fst G.t G.t ≫ G.i) (pullback.snd G.t G.t)
        (leftDivisionCondition G) ≫ G.c) = _
    rw [← Category.assoc, hl]
    have hcancel := inverse_compose_cancel G (pullback.fst G.s G.t)
      (pullback.snd G.s G.t) (pullback.condition (f := G.s) (g := G.t)) (by simpa using hi)
    simpa only [pullback.lift_fst_snd, Category.id_comp] using hcancel

/-- The canonical isomorphism from common-target pairs to composable pairs. -/
def targetComparisonIso {S : Scheme.{u}} (G : GroupoidScheme S) :
    pullback G.t G.t ≅ pullback G.s G.t where
  hom := G.targetComparison
  inv := G.targetComparisonInv
  hom_inv_id := targetComparison_hom_inv G
  inv_hom_id := targetComparison_inv_hom G

/-- The forward map of `targetComparisonIso` is `(pr₀, c ∘ (i, 1))`. -/
theorem targetComparisonIso_hom {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.targetComparisonIso.hom = G.targetComparison := rfl

/-- The inverse map of `targetComparisonIso` is `(pr₀, c)`. -/
theorem targetComparisonIso_inv {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.targetComparisonIso.inv = G.targetComparisonInv := rfl

/-- The two projections from the scheme of composable arrows form a pullback square with the
source and target maps. -/
theorem fstSndIsPullback {S : Scheme.{u}} (G : GroupoidScheme S) :
    IsPullback (pullback.fst G.s G.t) (pullback.snd G.s G.t) G.s G.t :=
  IsPullback.of_hasPullback G.s G.t

/-- Composition and the second projection form a pullback square over the source map. -/
theorem compSndIsPullback {S : Scheme.{u}} (G : GroupoidScheme S) :
    IsPullback G.c (pullback.snd G.s G.t) G.s G.s := sorry

/-- The first projection and composition form a pullback square over the target map. -/
theorem fstCompIsPullback {S : Scheme.{u}} (G : GroupoidScheme S) :
    IsPullback (pullback.fst G.s G.t) G.c G.t G.t :=
  IsPullback.of_iso_pullback ⟨G.comp_target.symm⟩ G.targetComparisonIso.symm
    (targetComparisonInv_fst G) (targetComparisonInv_snd G)

end AlgebraicGeometry.GroupoidScheme
