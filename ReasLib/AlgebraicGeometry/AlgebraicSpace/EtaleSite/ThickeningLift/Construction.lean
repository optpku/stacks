module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.TopologicalInvariance.Proof

/-!
# Actual scheme charts lifted across a thickening

Given a represented atlas square for a thickening and a scheme étale over its
closed fibre, lift that scheme using scheme thickening descent. The reduction
comparison identifies the actual spaces-étale pullback and both projections.
No lifted algebraic space or comparison isomorphism is required as input.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ThickeningLift

set_option backward.isDefEq.respectTransparency false

/-- A represented base change of any thickening is a scheme thickening.
In particular no finite-order hypothesis is needed. -/
theorem represented_isThickening
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (i : X ⟶ Y) [IsThickening i]
    {W W₀ : Over S} (w : ofOver W ⟶ Y) (x : ofOver W₀ ⟶ X) (g : W₀ ⟶ W)
    (sq : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) x (ofOverMap g) i w) :
    AlgebraicGeometry.IsThickening g.left := by
  have hi := (inferInstance : IsClosedImmersion i).presheaf
  letI : AlgebraicGeometry.IsClosedImmersion g.left := hi.property w x g sq
  have hs := surjective_presheaf_of_surjective hi.rep (inferInstance : Surjective i)
  letI : AlgebraicGeometry.Surjective g.left := hs.property w x g sq
  exact { toIsClosedImmersion := inferInstance, toSurjective := inferInstance }

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (i : X ⟶ Y) [IsThickening i]
    {W W₀ T : Over S} (w : ofOver W ⟶ Y) [Etale w]
    (x : ofOver W₀ ⟶ X) (g : W₀ ⟶ W)
    (sq : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) x (ofOverMap g) i w)
    (a : T ⟶ W₀) [AlgebraicGeometry.Etale a.left]

/-- The existing scheme lift, applied to the specified represented square. -/
def descendedChart : EtalePullbackDescent.DescendedChart i w x a := by
  letI := represented_isThickening i w x g sq
  exact EtalePullbackDescent.thickeningDescendedChart i w x g (nativeSquareOfPresheaf sq) a

/-- The lifted scheme chart over `Y`. -/
abbrev chart : smallEtaleSite Y := (descendedChart i w x g sq a).chart

/-- The specified map from the original chart to its thickening. -/
def chartImmersion : T ⟶ (chart i w x g sq a).left :=
  (descendedChart i w x g sq a).fromReduction

/-- The lifted chart retains its structure map to the original atlas. -/
def chartToAtlas : (chart i w x g sq a).left ⟶ W :=
  (descendedChart i w x g sq a).toAtlas

theorem chartToAtlas_etale : AlgebraicGeometry.Etale (chartToAtlas i w x g sq a).left :=
  (descendedChart i w x g sq a).etale_toAtlas

@[reassoc]
theorem chartToAtlas_fac :
    ofOverMap (chartToAtlas i w x g sq a) ≫ w = (chart i w x g sq a).hom :=
  (descendedChart i w x g sq a).toAtlas_fac

/-- Comparison with the actual categorical reduction of the constructed chart. -/
def reductionComparison : ofOver T ≅ ((spacesEtalePullback i).obj
    ((smallEtaleToSpaces Y).obj (chart i w x g sq a))).left :=
  (descendedChart i w x g sq a).comparison

@[simp, reassoc]
theorem reductionComparison_hom_fst :
    (reductionComparison i w x g sq a).hom ≫ pullback.fst (chart i w x g sq a).hom i =
      ofOverMap (chartImmersion i w x g sq a) :=
  (descendedChart i w x g sq a).comparison_fst

@[simp, reassoc]
theorem reductionComparison_hom_snd :
    (reductionComparison i w x g sq a).hom ≫ pullback.snd (chart i w x g sq a).hom i =
      ofOverMap a ≫ x :=
  (descendedChart i w x g sq a).comparison_snd

/-- The immersion and structure map form the actual cartesian reduction square. -/
theorem reduction_isPullback :
    IsPullback (ofOverMap (chartImmersion i w x g sq a)) (ofOverMap a ≫ x)
      (chart i w x g sq a).hom i := by
  apply IsPullback.of_iso_pullback _ (reductionComparison i w x g sq a)
    (reductionComparison_hom_fst i w x g sq a)
    (reductionComparison_hom_snd i w x g sq a)
  constructor
  change ofOverMap (chartImmersion i w x g sq a) ≫ (chart i w x g sq a).hom =
    (ofOverMap a ≫ x) ≫ i
  rw [← reductionComparison_hom_fst i w x g sq a, Category.assoc,
    pullback.condition, ← Category.assoc, reductionComparison_hom_snd]

/-- The scheme carrier is precisely the existing glued scheme lift. -/
@[simp]
theorem chart_left : (chart i w x g sq a).left.left =
    letI := represented_isThickening i w x g sq
    ((Scheme.etaleOverPullbackLift g.left).obj
      (MorphismProperty.Over.mk ⊤ a.left inferInstance)).left := rfl

/-- The immersion uses the inverse of the scheme reduction comparison, followed
by the first projection, as in scheme thickening descent. -/
@[simp]
theorem chartImmersion_left : (chartImmersion i w x g sq a).left =
    letI := represented_isThickening i w x g sq
    (Scheme.etaleOverPullbackLift_objIso g.left
      (MorphismProperty.Over.mk ⊤ a.left inferInstance)).inv.left ≫
    pullback.fst ((Scheme.etaleOverPullbackLift g.left).obj
      (MorphismProperty.Over.mk ⊤ a.left inferInstance)).hom g.left := rfl

/-- The underlying scheme square is the prescribed scheme reduction as well. -/
theorem schemeReduction_isPullback :
    IsPullback (chartImmersion i w x g sq a).left a.left
      (chartToAtlas i w x g sq a).left g.left := by
  letI := represented_isThickening i w x g sq
  let A : W₀.left.Etale := MorphismProperty.Over.mk ⊤ a.left inferInstance
  let E := (Scheme.etaleOverPullbackLift g.left).obj A
  let e := Scheme.etaleOverPullbackLift_objIso g.left A
  let eLeft : pullback E.hom g.left ≅ T.left :=
    { hom := e.hom.left
      inv := e.inv.left
      hom_inv_id := congrArg (fun z ↦ z.left) e.hom_inv_id
      inv_hom_id := congrArg (fun z ↦ z.left) e.inv_hom_id }
  change IsPullback (e.inv.left ≫ pullback.fst E.hom g.left) a.left E.hom g.left
  apply IsPullback.of_iso_pullback _ eLeft.symm rfl e.inv.w
  constructor
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (fun z ↦ z ≫ g.left) e.inv.w

/-- The constructed chart immersion is a scheme thickening, for arbitrary
thickenings of algebraic spaces. -/
theorem chartImmersion_isThickening :
    AlgebraicGeometry.IsThickening (chartImmersion i w x g sq a).left := by
  letI := represented_isThickening i w x g sq
  letI : AlgebraicGeometry.IsClosedImmersion (chartImmersion i w x g sq a).left :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion)
      (schemeReduction_isPullback i w x g sq a).flip inferInstance
  letI : AlgebraicGeometry.Surjective (chartImmersion i w x g sq a).left :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective)
      (schemeReduction_isPullback i w x g sq a).flip inferInstance
  exact { toIsClosedImmersion := inferInstance, toSurjective := inferInstance }

end AlgebraicGeometry.AlgebraicSpace.ThickeningLift
