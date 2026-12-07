module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Groupoids.TwoYoneda.SplitModel

/-!
# Evaluation from the two-Yoneda split model

This file owns evaluation at the identity as a based functor from the split co-Grothendieck
model, together with its object, morphism, and projection computations. The raw functor assembly
remains private so downstream code depends only on stable computations.
-/

@[expose] public section

universe v u vS uS

namespace CategoryTheory

open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]

namespace TwoYoneda

section SplitToOriginalImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Equality-induced vertical transformations compute by equality-induced arrows. -/
private theorem based_eqToHom_app {p : S ⥤ C} {U : C} {F G : BasedCategory.Yoneda.hom p U}
    (h : F = G) (a : Over U) :
    (eqToHom h : F ⟶ G).app a =
      eqToHom (congrArg (fun K : BasedCategory.Yoneda.hom p U ↦ K.obj a) h) := by
  cases h
  rfl

/-- Vertical composition computes componentwise. -/
private theorem based_comp_app {p : S ⥤ C} {U : C} {F G H : BasedCategory.Yoneda.hom p U}
    (α : F ⟶ G) (β : G ⟶ H) (a : Over U) :
    (α ≫ β).app a = α.app a ≫ β.app a := rfl

/-- Evaluation at the identity on objects of the split model: `(U, x) ↦ x(𝟙 U)`. -/
private def splitToOriginalObj (p : S ⥤ C) : splitCategory p → S :=
  fun X ↦
    ((X.2 : BasedCategory.Yoneda.hom p X.1)).obj (Over.mk (𝟙 X.1))

/-- Evaluation on a morphism `(f, η)` in the split model. It evaluates `η` at `𝟙 U` and then
applies the target based functor to `Over.mapIdentityToIdentity f`. -/
private def splitToOriginalMap (p : S ⥤ C)
    {X Y : splitCategory p} (φ : X ⟶ Y) :
    splitToOriginalObj p X ⟶ splitToOriginalObj p Y :=
  ((φ.2 :
      (X.2 : BasedCategory.Yoneda.hom p X.1) ⟶
        (TwoYoneda.map p φ.1).obj (Y.2 : BasedCategory.Yoneda.hom p Y.1)).app
          (Over.mk (𝟙 X.1))) ≫
    ((Y.2 : BasedCategory.Yoneda.hom p Y.1).map
      (Over.mapIdentityToIdentity φ.1))

/-- Evaluation on the identity co-Grothendieck morphism is the identity. -/
private theorem splitToOriginalMap_id (p : S ⥤ C) (X : splitCategory p) :
    splitToOriginalMap p (𝟙 X) = 𝟙 (splitToOriginalObj p X) := by
  dsimp [splitToOriginalMap]
  erw [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
    Functor.toPseudofunctor'_mapId, Cat.eqToHom_app]
  · erw [based_eqToHom_app]
    have ht : Over.mapIdentityToIdentity (𝟙 X.1) =
        eqToHom (congrArg (fun K : Over X.1 ⥤ Over X.1 ↦ K.obj (Over.mk (𝟙 X.1)))
          (Over.mapId_eq X.1)) := Over.mkIdTerminal.hom_ext _ _
    erw [ht, eqToHom_map, eqToHom_trans]
    rfl
  · exact ((presheaf p).map_id _).symm
/- Proof strategy: expand the co-Grothendieck identity, cancel its `mapId` comparison, and
identify the tautological slice arrow over `𝟙 X.1` with the identity. -/

/-- Evaluation on co-Grothendieck morphisms respects composition. -/
private theorem splitToOriginalMap_comp (p : S ⥤ C)
    {X Y Z : splitCategory p} (f : X ⟶ Y) (g : Y ⟶ Z) :
    splitToOriginalMap p (f ≫ g) =
      splitToOriginalMap p f ≫ splitToOriginalMap p g := by
  dsimp [splitToOriginalMap]
  erw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Functor.toPseudofunctor'_mapComp, Cat.eqToHom_app]
  · erw [based_comp_app, based_comp_app, based_eqToHom_app]
    let a := Over.mk (𝟙 X.1)
    let h := congrArg (fun K : Over X.1 ⥤ Over Z.1 ↦ K.obj a)
      (Over.mapComp_eq f.1 g.1)
    change (f.2.app a ≫ g.2.app ((Over.map f.1).obj a) ≫
      eqToHom (congrArg (fun b : Over Z.1 ↦ Z.2.obj b) h.symm)) ≫
        Z.2.map (Over.mapIdentityToIdentity (f.1 ≫ g.1)) = _
    erw [← eqToHom_map Z.2.toFunctor h.symm, Category.assoc, Category.assoc,
      ← Z.2.toFunctor.map_comp]
    have ht : eqToHom h.symm ≫ Over.mapIdentityToIdentity (f.1 ≫ g.1) =
        (Over.map g.1).map (Over.mapIdentityToIdentity f.1) ≫
          Over.mapIdentityToIdentity g.1 := Over.mkIdTerminal.hom_ext _ _
    rw [ht, Z.2.toFunctor.map_comp]
    have hn := g.2.toNatTrans.naturality (Over.mapIdentityToIdentity f.1)
    change Y.2.map (Over.mapIdentityToIdentity f.1) ≫ g.2.app (Over.mk (𝟙 Y.1)) =
      g.2.app ((Over.map f.1).obj a) ≫
        Z.2.map ((Over.map g.1).map (Over.mapIdentityToIdentity f.1)) at hn
    simp only [Category.assoc]
    erw [← reassoc_of% hn]
  · exact ((presheaf p).map_comp _ _).symm
/- Proof strategy: use naturality of the second fiber component at the tautological slice arrow,
then the co-Grothendieck `mapComp` comparison and functoriality of the target based functor. -/

/-- The underlying evaluation functor from the split total category to `S`. Its object and map
payload are explicit; the two functor laws are the named theorems above. -/
private def splitToOriginalFunctor (p : S ⥤ C) : splitCategory p ⥤ S where
  obj := splitToOriginalObj p
  map := splitToOriginalMap p
  map_id := splitToOriginalMap_id p
  map_comp := splitToOriginalMap_comp p

/-- The evaluation functor commutes strictly with the projections to `C`. -/
private theorem splitToOriginalFunctor_comp_projection (p : S ⥤ C) :
    splitToOriginalFunctor p ⋙ p = (splitModel p).p := by
  refine Functor.ext (fun X ↦ X.2.w_obj (Over.mk (𝟙 X.1))) ?_
  intro X Y φ
  letI : p.IsHomLift (𝟙 X.1) (φ.2.app (Over.mk (𝟙 X.1))) :=
    φ.2.isHomLift' (Over.mk (𝟙 X.1))
  letI : (Over.forget Y.1).IsHomLift φ.1 (Over.mapIdentityToIdentity φ.1) :=
    @IsHomLift.map C (Over Y.1) _ _ (Over.forget Y.1) _ _
      (Over.mapIdentityToIdentity φ.1)
  letI : p.IsHomLift φ.1 (Y.2.map (Over.mapIdentityToIdentity φ.1)) :=
    @BasedFunctor.preserves_isHomLift C _ (BasedCategory.ofFunctor (Over.forget Y.1))
      (BasedCategory.ofFunctor p) Y.2 _ _ _ _ φ.1 (Over.mapIdentityToIdentity φ.1)
      (@IsHomLift.map C (Over Y.1) _ _ (Over.forget Y.1) _ _
        (Over.mapIdentityToIdentity φ.1))
  letI : p.IsHomLift φ.1 (splitToOriginalMap p φ) :=
    IsHomLift.comp_lift_id_left p φ.1 (Y.2.map (Over.mapIdentityToIdentity φ.1))
      (φ.2.app (Over.mk (𝟙 X.1)))
  exact IsHomLift.fac' p φ.1 (splitToOriginalMap p φ)
/- Proof strategy: use `Functor.ext`. On objects evaluate the based-functor projection equality
at `Over.mk (𝟙 U)`; on arrows the natural-transformation component is vertical and the
tautological slice arrow lies over the co-Grothendieck base arrow. -/

end Implementation

/-- The canonical based functor over `C` from the split 2-Yoneda model to the original category. -/
@[stacks 076J "2-Yoneda comparison to the original fibred category"]
def splitToOriginal (p : S ⥤ C) :
    splitModel p ⥤ᵇ BasedCategory.ofFunctor p where
  toFunctor := Implementation.splitToOriginalFunctor p
  w := Implementation.splitToOriginalFunctor_comp_projection p

end SplitToOriginalImplementation

namespace splitToOriginal

/-- Evaluation at the identity in the split model commutes strictly with the projections to the
base category. -/
@[simp]
theorem comm (p : S ⥤ C) :
    (splitToOriginal p).toFunctor ⋙ p = (splitModel p).p := (splitToOriginal p).w

/-- Evaluation at the identity computes the object map of the canonical comparison:
the split object `(U, x)` is sent to `x.obj (Over.mk (𝟙 U))`. -/
@[simp]
theorem obj (p : S ⥤ C) (X : splitCategory p) :
    (splitToOriginal p).toFunctor.obj X =
      ((X.2 : BasedCategory.Yoneda.hom p X.1)).obj (Over.mk (𝟙 X.1)) := rfl
/- Proof strategy: unfold the public comparison through its private implementation; its object
component is definitionally evaluation of the stored based functor at the identity slice. -/

/-- Evaluation at the identity computes the morphism map of the canonical comparison. It first
evaluates the stored natural transformation at `Over.mk (𝟙 X.1)`, then applies the target based
functor to the canonical slice arrow represented by `φ.1`. -/
@[simp]
theorem map (p : S ⥤ C)
    {X Y : splitCategory p} (φ : X ⟶ Y) :
    (splitToOriginal p).toFunctor.map φ =
      ((φ.2 :
          (X.2 : BasedCategory.Yoneda.hom p X.1) ⟶
            (TwoYoneda.map p φ.1).obj (Y.2 : BasedCategory.Yoneda.hom p Y.1)).app
            (Over.mk (𝟙 X.1))) ≫
        ((Y.2 : BasedCategory.Yoneda.hom p Y.1).map
          (Over.mapIdentityToIdentity φ.1)) := rfl
/- Proof strategy: unfold the public comparison through its private implementation. -/

end splitToOriginal

end TwoYoneda

end CategoryTheory
