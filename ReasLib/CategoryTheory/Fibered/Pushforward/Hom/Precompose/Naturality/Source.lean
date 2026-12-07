module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Precompose
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.Fibered
public import ReasLib.CategoryTheory.Fibered.Pushforward.Unit.Naturality.Map

/-!
# Source naturality of pushforward-unit precomposition

This file constructs the source-variable comparison at the neutral based-functor level. Its
objectwise data come from the canonical localization comparison for the pushforward map.
-/

@[expose] public section

universe uC uD uS uT uZ vC vD vS vT vZ

namespace CategoryTheory

open Limits
open scoped BasedFunctor Functor

namespace FiberedCategoryOver.Pushforward.Precompose.Source

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

variable (u : C ⥤ D)
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

variable {X : FiberedCategoryOver.{uC, vC, uS, vS} C}
variable {Y : FiberedCategoryOver.{uC, vC, uT, vT} C}
variable {Z : FiberedCategoryOver.{uD, vD, uZ, vZ} D}

set_option backward.isDefEq.respectTransparency false in
/-- The pullback compatibility for the objectwise source comparison of pushforward-unit
precomposition. -/
@[stacks 04WI "source naturality pullback compatibility"]
theorem app.w (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    u.map (F.toBasedFunctor.projectionIso.app x).inv ≫
        ((F.toBasedFunctor ⋙ Precompose.obj (hX := hY) u G).obj x).iso.hom =
      (Precompose.obj (hX := hX) u
          ((CartesianBasedFunctor.Pushforward.map u F hX.raw hY.raw hF).toBasedFunctor ⋙ G)
        |>.obj x).iso.hom ≫
        Z.p.map (G.toFunctor.map
          (Functor.Pushforward.Unit.mapIsoApp u F hF x).hom) := by
  have hQ :
      (FiberedCategoryOver.pushforward u Y hY).p.map
          ((u.pushforwardFractions Y.p).Q.map
            (Functor.Pushforward.Prelocalized.mapObjIso u F x).hom) =
        𝟙 _ ≫ u.map (F.toBasedFunctor.projectionIso.app x).inv ≫ 𝟙 _ := by
    exact Functor.congr_hom (Functor.Pushforward.Q.compProjection u Y.p hY.inverts)
      (Functor.Pushforward.Prelocalized.mapObjIso u F x).hom
  change u.map (F.toBasedFunctor.projectionIso.app x).inv ≫
      (((Functor.Pushforward.Unit.over u Y.p hY.raw).comp G.toOverIso).iso.inv.app
        (F.toFunctor.obj x)) =
    (((Functor.Pushforward.Unit.over u X.p hX.raw).comp
      ((CartesianBasedFunctor.Pushforward.map u F hX.raw hY.raw hF).toBasedFunctor ⋙
        G).toOverIso).iso.inv.app x) ≫
      Z.p.map (G.toFunctor.map (Functor.Pushforward.Unit.mapIsoApp u F hF x).hom)
  dsimp only [Functor.OverIso.comp, Functor.Pushforward.Unit.over,
    BasedFunctor.toOverIso, Functor.Pushforward.Unit.projectionIso,
    Functor.Pushforward.Unit.Explicit.projectionIso,
    Functor.Pushforward.projection.comparisonIso, Localization.Lifting.iso,
    Functor.Pushforward.projection.lifting, Localization.liftingConstructionLift,
    Functor.Pushforward.Prelocalized.projectionIso]
  dsimp only [BasedCategory.ofFunctor] at *
  simp only [BasedFunctor.projectionIso, Iso.app_inv, eqToIso.inv, eqToHom_app,
    pushforward.total, pushforward.p, Iso.trans_inv, Functor.isoWhiskerLeft_inv,
    Category.assoc, NatTrans.comp_app, NatIso.ofComponents_inv_app, Iso.refl_inv,
    Functor.whiskerLeft_app, eqToHom_refl, Functor.associator_inv_app,
    Category.comp_id, Category.id_comp, Functor.Pushforward.Unit.mapIsoApp,
    Functor.Pushforward.map.comparisonIso, Localization.Lifting.iso, eqToIso_refl,
    Iso.trans_hom, Iso.app_hom, Iso.refl_hom, NatTrans.id_app,
    Functor.mapIso_hom, Functor.map_comp]
  repeat erw [Functor.congr_hom G.w]
  erw [hQ]
  dsimp only [BasedFunctor.projectionIso, Iso.app, eqToIso]
  repeat first
    | erw [Category.id_comp]
    | erw [Category.comp_id]
    | erw [eqToHom_app]
    | erw [eqToHom_map]
    | erw [Functor.map_id]
    | erw [eqToHom_trans]

/-- The objectwise source comparison for pushforward-unit precomposition. Its pullback
components are the based projection comparison of `F` and the image under `G` of the canonical
pushforward-unit comparison. -/
@[stacks 04WI "source naturality pullback component"]
noncomputable def app (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    (Precompose.obj (hX := hX) u
        ((CartesianBasedFunctor.Pushforward.map u F hX.raw hY.raw hF).toBasedFunctor ⋙ G)).obj x ≅
      (F.toBasedFunctor ⋙ Precompose.obj (hX := hY) u G).obj x :=
  CategoricalPullback.mkIso
    (F.toBasedFunctor.projectionIso.app x).symm
    (G.toFunctor.mapIso (Functor.Pushforward.Unit.mapIsoApp u F hF x))
    (app.w u hX hY F hF G x)

/-- The first forward pullback component of the objectwise source comparison. -/
@[simp, stacks 04WI "source naturality forward first component"]
theorem app.hom.fst (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    (app u hX hY F hF G x).hom.fst =
      (F.toBasedFunctor.projectionIso.app x).inv := by
  rfl

/-- The second forward pullback component of the objectwise source comparison is the image of
the canonical pushforward-unit comparison. -/
@[simp, stacks 04WI "source naturality forward second component"]
theorem app.hom.snd (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    (app u hX hY F hF G x).hom.snd =
      G.toFunctor.map (Functor.Pushforward.Unit.mapIsoApp u F hF x).hom := by
  rfl

/-- The first inverse pullback component of the objectwise source comparison. -/
@[simp, stacks 04WI "source naturality inverse first component"]
theorem app.inv.fst (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    (app u hX hY F hF G x).inv.fst =
      (F.toBasedFunctor.projectionIso.app x).hom := by
  rfl

/-- The second inverse pullback component of the objectwise source comparison is the image of
the inverse canonical pushforward-unit comparison. -/
@[simp, stacks 04WI "source naturality inverse second component"]
theorem app.inv.snd (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    (app u hX hY F hF G x).inv.snd =
      G.toFunctor.map (Functor.Pushforward.Unit.mapIsoApp u F hF x).inv := by
  rfl

/-- The second forward pullback component, expanded into the localization comparison and the
prelocalized unit-object comparison. -/
@[stacks 04WI "source naturality forward comparison expansion"]
theorem app.hom.snd_comparison (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    (app u hX hY F hF G x).hom.snd =
      G.toFunctor.map
        ((Functor.Pushforward.map.comparisonIso u F hF).hom.app
            (Functor.Pushforward.Prelocalized.obj u X.p x) ≫
          (u.pushforwardFractions Y.p).Q.map
            (Functor.Pushforward.Prelocalized.mapObjIso u F x).hom) := by
  rfl

/-- The second inverse pullback component, expanded into the prelocalized unit-object
comparison and the inverse localization comparison. -/
@[stacks 04WI "source naturality inverse comparison expansion"]
theorem app.inv.snd_comparison (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    (app u hX hY F hF G x).inv.snd =
      G.toFunctor.map
        ((u.pushforwardFractions Y.p).Q.map
            (Functor.Pushforward.Prelocalized.mapObjIso u F x).inv ≫
          (Functor.Pushforward.map.comparisonIso u F hF).inv.app
            (Functor.Pushforward.Prelocalized.obj u X.p x)) := by
  rfl

/-- The objectwise source comparison is natural in the total source object. -/
@[stacks 04WI "source naturality component naturality"]
theorem app.naturality (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    {x y : X.total} (f : x ⟶ y) :
    (Precompose.obj (hX := hX) u
        ((CartesianBasedFunctor.Pushforward.map u F hX.raw hY.raw hF).toBasedFunctor ⋙ G)).map f ≫
        (app u hX hY F hF G y).hom =
      (app u hX hY F hF G x).hom ≫
        (F.toBasedFunctor ⋙ Precompose.obj (hX := hY) u G).map f := by
  apply CategoricalPullback.hom_ext
  · change X.p.map f ≫ (F.toBasedFunctor.projectionIso.app y).inv =
      (F.toBasedFunctor.projectionIso.app x).inv ≫ Y.p.map (F.toFunctor.map f)
    exact F.toBasedFunctor.projectionIso.inv.naturality f
  · change G.toFunctor.map
        ((Functor.Pushforward.Unit.functor u X.p ⋙ Functor.Pushforward.map u F hF).map f) ≫
        G.toFunctor.map (Functor.Pushforward.Unit.mapIsoApp u F hF y).hom =
      G.toFunctor.map (Functor.Pushforward.Unit.mapIsoApp u F hF x).hom ≫
        G.toFunctor.map
          ((F.toFunctor ⋙ Functor.Pushforward.Unit.functor u Y.p).map f)
    rw [← G.toFunctor.map_comp, ← G.toFunctor.map_comp]
    exact congrArg (fun g ↦ G.toFunctor.map g)
      (Functor.Pushforward.Unit.mapIsoApp.naturality u F hF f)

/-- Every forward source-comparison component lies over the identity of its source base
object. -/
@[stacks 04WI "source naturality component lift"]
theorem app.isHomLift (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    (FiberedCategoryOver.pullback u Z).p.IsHomLift
      (𝟙 (X.p.obj x)) (app u hX hY F hF G x).hom := by
  refine IsHomLift.of_fac' _ _ _ rfl
    (Functor.congr_obj F.toBasedFunctor.w x) ?_
  change (F.toBasedFunctor.projectionIso.app x).inv =
    𝟙 _ ≫ 𝟙 _ ≫ eqToHom (Functor.congr_obj F.toBasedFunctor.w x).symm
  simp [BasedFunctor.projectionIso]

/-- The source-variable natural isomorphism for pushforward-unit precomposition, at the neutral
based-functor level. -/
@[stacks 04WI "source naturality based isomorphism"]
noncomputable def iso (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    Precompose.obj (hX := hX) u
        ((CartesianBasedFunctor.Pushforward.map u F hX.raw hY.raw hF).toBasedFunctor ⋙ G) ≅
      F.toBasedFunctor ⋙ Precompose.obj (hX := hY) u G :=
  BasedNatIso.ofComponents (app u hX hY F hF G)
    (app.naturality u hX hY F hF G) (app.isHomLift u hX hY F hF G)

/-- The forward component of the source-variable natural isomorphism is the explicit pullback
comparison component. -/
@[simp, stacks 04WI "source naturality isomorphism forward component"]
theorem iso.hom.app (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    (iso u hX hY F hF G).hom.toNatTrans.app x = (app u hX hY F hF G x).hom := by
  rfl

/-- The inverse component of the source-variable natural isomorphism is the inverse explicit
pullback comparison component. -/
@[simp, stacks 04WI "source naturality isomorphism inverse component"]
theorem iso.inv.app (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    (iso u hX hY F hF G).inv.toNatTrans.app x = (app u hX hY F hF G x).inv := by
  rfl

/-- The first forward pullback component of the source-variable natural isomorphism. -/
@[simp, stacks 04WI "source naturality isomorphism forward first component"]
theorem iso.hom.app.fst (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    ((iso u hX hY F hF G).hom.toNatTrans.app x).fst =
      (F.toBasedFunctor.projectionIso.app x).inv := by
  rfl

/-- The second forward pullback component of the source-variable natural isomorphism. -/
@[simp, stacks 04WI "source naturality isomorphism forward second component"]
theorem iso.hom.app.snd (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    ((iso u hX hY F hF G).hom.toNatTrans.app x).snd =
      G.toFunctor.map (Functor.Pushforward.Unit.mapIsoApp u F hF x).hom := by
  rfl

/-- The first inverse pullback component of the source-variable natural isomorphism. -/
@[simp, stacks 04WI "source naturality isomorphism inverse first component"]
theorem iso.inv.app.fst (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    ((iso u hX hY F hF G).inv.toNatTrans.app x).fst =
      (F.toBasedFunctor.projectionIso.app x).hom := by
  rfl

/-- The second inverse pullback component of the source-variable natural isomorphism. -/
@[simp, stacks 04WI "source naturality isomorphism inverse second component"]
theorem iso.inv.app.snd (hX : ProjectionChoice u X) (hY : ProjectionChoice u Y)
    (F : CartesianBasedFunctor X.p Y.p)
    (hF : Functor.Pushforward.sourceMap.inverts u F)
    (G : (FiberedCategoryOver.pushforward u Y hY).toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (x : X.total) :
    ((iso u hX hY F hF G).inv.toNatTrans.app x).snd =
      G.toFunctor.map (Functor.Pushforward.Unit.mapIsoApp u F hF x).inv := by
  rfl

end FiberedCategoryOver.Pushforward.Precompose.Source

end CategoryTheory

-- Data audit: `Source.app` and `Source.iso` retain explicit hom and inverse data with proved laws.
-- Their `sorryAx` dependencies come only from the upstream proofs of pullback fiberedness,
-- pushforward projection compatibility, and preservation of strongly cartesian morphisms.
