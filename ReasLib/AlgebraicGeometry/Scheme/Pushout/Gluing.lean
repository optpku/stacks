module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.Thickening

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Pushout.Gluing

variable {X X' Y : Scheme.{u}}

/-- The base-change square from schemes over the canonical pushout to schemes over `Y` and
`X'`, whose structural isomorphism compares the two iterated pullbacks to `X`. -/
noncomputable def square (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f] :
    CategoricalPullback.CatCommSqOver (Over.pullback f) (Over.pullback i)
      (Over (pushout i f)) where
  fst := Over.pullback (pushout.inr i f)
  snd := Over.pullback (pushout.inl i f)
  iso := (Over.pullbackComp f (pushout.inr i f)).symm ≪≫
    eqToIso (congrArg (fun k : X ⟶ pushout i f ↦ Over.pullback k)
      (pushout.condition : i ≫ pushout.inl i f = f ≫ pushout.inr i f).symm) ≪≫
    Over.pullbackComp i (pushout.inl i f)

/-- The first leg of `square i f` is base change along `Y ⟶ pushout i f`. -/
theorem square_fst (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f] :
    (square i f).fst = Over.pullback (pushout.inr i f) := rfl

/-- The second leg of `square i f` is base change along `X' ⟶ pushout i f`. -/
theorem square_snd (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f] :
    (square i f).snd = Over.pullback (pushout.inl i f) := rfl

/-- Base change from schemes over the canonical pushout to compatible schemes over `Y` and
`X'`. -/
abbrev baseChange (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f] :
    Over (pushout i f) ⥤ CategoricalPullback (Over.pullback f) (Over.pullback i) :=
  (square i f).comparison

/-- The first component of base change is pullback along `Y ⟶ pushout i f`. -/
theorem baseChange_obj_fst (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (Z : Over (pushout i f)) :
    ((baseChange i f).obj Z).fst = (Over.pullback (pushout.inr i f)).obj Z := rfl

/-- The second component of base change is pullback along `X' ⟶ pushout i f`. -/
theorem baseChange_obj_snd (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (Z : Over (pushout i f)) :
    ((baseChange i f).obj Z).snd = (Over.pullback (pushout.inl i f)).obj Z := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback-composition comparison preserves the projection to the original scheme. -/
theorem pullbackComp_hom_fst_fst {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (Z : Over C) :
    ((Over.pullbackComp f g).hom.app Z).left ≫
      pullback.fst (pullback.snd Z.hom g) f ≫ pullback.fst Z.hom g =
      pullback.fst Z.hom (f ≫ g) := by
  have h := congrArg (fun k ↦ k.left)
    (conjugateEquiv_counit (Over.mapPullbackAdj (f ≫ g))
      ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g)) (Over.mapComp f g).inv Z)
  change ((Over.pullbackComp f g).hom.app Z).left ≫
    (((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g)).counit.app Z).left =
    ((Over.mapComp f g).inv.app ((Over.pullback (f ≫ g)).obj Z)).left ≫ pullback.fst Z.hom (f ≫ g) at h
  simpa [Adjunction.comp_counit_app, Over.mapPullbackAdj_counit_app,
    Over.pullback, Over.mk, Over.mapComp, Category.assoc] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse pullback-composition comparison preserves the projection to the original scheme. -/
theorem pullbackComp_inv_fst {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (Z : Over C) :
    ((Over.pullbackComp f g).inv.app Z).left ≫ pullback.fst Z.hom (f ≫ g) =
      pullback.fst (pullback.snd Z.hom g) f ≫ pullback.fst Z.hom g := by
  have h := congrArg (fun k ↦ k.left)
    (conjugateEquiv_counit
      ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g)) (Over.mapPullbackAdj (f ≫ g))
      (Over.mapComp f g).hom Z)
  change ((Over.pullbackComp f g).inv.app Z).left ≫ pullback.fst Z.hom (f ≫ g) =
    ((Over.mapComp f g).hom.app _).left ≫
      (((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g)).counit.app Z).left at h
  simpa [Adjunction.comp_counit_app, Over.mapPullbackAdj_counit_app,
    Over.pullback, Over.mk, Over.mapComp, Category.assoc] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport between equal base-change functors preserves the first pullback projection. -/
theorem pullback_eqToIso_hom_fst {A B : Scheme.{u}} {f g : A ⟶ B}
    (h : f = g) (Z : Over B) :
    ((eqToIso (congrArg (fun k : A ⟶ B ↦ Over.pullback k) h)).hom.app Z).left ≫
      pullback.fst Z.hom g = pullback.fst Z.hom f := by
  cases h
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The overlap comparison of base change preserves the projection to the original scheme. -/
theorem baseChange_iso_hom_fst_fst {X X' Y : Scheme.{u}}
    (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (Z : Over (pushout i f)) :
    ((baseChange i f).obj Z).iso.hom.left ≫
        pullback.fst (pullback.snd Z.hom (pushout.inl i f)) i ≫
        pullback.fst Z.hom (pushout.inl i f) =
      pullback.fst (pullback.snd Z.hom (pushout.inr i f)) f ≫
        pullback.fst Z.hom (pushout.inr i f) := by
  change (((Over.pullbackComp f (pushout.inr i f)).symm ≪≫
    eqToIso (congrArg (fun k : X ⟶ pushout i f ↦ Over.pullback k)
      (pushout.condition : i ≫ pushout.inl i f = f ≫ pushout.inr i f).symm) ≪≫
    Over.pullbackComp i (pushout.inl i f)).hom.app Z).left ≫ _ = _
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Over.comp_left,
    Category.assoc, pullbackComp_hom_fst_fst]
  calc
    _ = ((Over.pullbackComp f (pushout.inr i f)).inv.app Z).left ≫
        pullback.fst Z.hom (f ≫ pushout.inr i f) :=
      congrArg (fun q ↦ ((Over.pullbackComp f (pushout.inr i f)).inv.app Z).left ≫ q)
        (pullback_eqToIso_hom_fst
          (pushout.condition : i ≫ pushout.inl i f = f ≫ pushout.inr i f).symm Z)
    _ = _ := pullbackComp_inv_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The underlying pullback of a morphism commutes with the first projections. -/
theorem pullback_map_left_fst {A B : Scheme.{u}} (f : A ⟶ B)
    {P Q : Over B} (k : P ⟶ Q) :
    ((Over.pullback f).map k).left ≫ pullback.fst Q.hom f =
      pullback.fst P.hom f ≫ k.left := by
  exact pullback.lift_fst _ _ _

/-- The overlap underlying a compatible pair is the selected pullback `P.fst.left ×_Y X`. -/
abbrev overlap (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) : Scheme.{u} :=
  ((Over.pullback f).obj P.fst).left

/-- The overlap is the selected pullback of `P.fst.hom` and `f`. -/
theorem overlap_def (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    overlap i f P = pullback P.fst.hom f := rfl

/-- The projection from the overlap to the scheme over `Y`. -/
abbrev toFst (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    overlap i f P ⟶ P.fst.left :=
  pullback.fst P.fst.hom f

/-- The first overlap projection is the selected pullback projection. -/
theorem toFst_def (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    toFst i f P = pullback.fst P.fst.hom f := rfl

/-- The projection from the overlap to the scheme over `X'`, transported through the structural
isomorphism of the compatible pair. -/
def toSnd (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    overlap i f P ⟶ P.snd.left :=
  P.iso.hom.left ≫ pullback.fst P.snd.hom i

/-- The second overlap projection is transport through `P.iso` followed by a pullback
projection. -/
theorem toSnd_def (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    toSnd i f P = P.iso.hom.left ≫ pullback.fst P.snd.hom i := rfl

/-- The first overlap projection is affine. -/
theorem toFstIsAffine (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    IsAffineHom (toFst i f P) := by
  rw [toFst_def]
  exact MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom f)

set_option backward.isDefEq.respectTransparency false in
/-- The second overlap projection is a thickening. -/
theorem toSndIsThickening (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    IsThickening (toSnd i f P) := by
  dsimp [toSnd]
  haveI : IsIso P.iso.hom.left := inferInstance
  haveI : IsClosedImmersion (pullback.fst P.snd.hom i) := inferInstance
  haveI : Surjective (pullback.fst P.snd.hom i) := inferInstance
  exact ⟨⟩

/-- The overlap span of a compatible pair has the canonical scheme pushout. -/
theorem hasPushout (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    HasPushout (toSnd i f P) (toFst i f P) :=
  @AlgebraicGeometry.Scheme.Pushout.instHasPushoutThickeningAffine
    (overlap i f P) P.snd.left P.fst.left (toSnd i f P) (toFst i f P)
      (toSndIsThickening i f P) (toFstIsAffine i f P)

/-- The selected pushout of the overlap span of a compatible pair. -/
noncomputable def gluedPushout (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) : Scheme.{u} :=
  @pushout Scheme.{u} _ _ _ _ (toSnd i f P) (toFst i f P) (hasPushout i f P)

/-- The coprojection from the component over `X'` into the selected glued pushout. -/
noncomputable def gluedInl (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    P.snd.left ⟶ gluedPushout i f P :=
  @pushout.inl Scheme.{u} _ _ _ _ (toSnd i f P) (toFst i f P) (hasPushout i f P)

/-- The coprojection from the component over `Y` into the selected glued pushout. -/
noncomputable def gluedInr (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    P.fst.left ⟶ gluedPushout i f P :=
  @pushout.inr Scheme.{u} _ _ _ _ (toSnd i f P) (toFst i f P) (hasPushout i f P)

set_option backward.isDefEq.respectTransparency false in
/-- The maps from the two components of a compatible pair to `pushout i f` agree on their
overlap. -/
theorem mapToPushout_condition (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    toSnd i f P ≫ P.snd.hom ≫ pushout.inl i f =
      toFst i f P ≫ P.fst.hom ≫ pushout.inr i f := by
  have h := Over.w P.iso.hom
  change P.iso.hom.left ≫ pullback.snd P.snd.hom i = pullback.snd P.fst.hom f at h
  dsimp [toSnd, toFst]
  simp only [Category.assoc, pullback.condition_assoc]
  rw [← Category.assoc, h, pushout.condition]

/-- The structure morphism from the pushout glued from `P` to the canonical pushout of `i` and
`f`. -/
noncomputable def mapToPushout (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    gluedPushout i f P ⟶ pushout i f :=
  @pushout.desc Scheme.{u} _ _ _ _ _ (toSnd i f P) (toFst i f P)
    (hasPushout i f P) (P.snd.hom ≫ pushout.inl i f)
      (P.fst.hom ≫ pushout.inr i f) (mapToPushout_condition i f P)

set_option backward.isDefEq.respectTransparency false in
/-- The structure morphism restricts on the `P.snd` component to its given map to `X'`. -/
theorem mapToPushout_inl (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    gluedInl i f P ≫ mapToPushout i f P =
      P.snd.hom ≫ pushout.inl i f := by
  letI := hasPushout i f P
  exact pushout.inl_desc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The structure morphism restricts on the `P.fst` component to its given map to `Y`. -/
theorem mapToPushout_inr (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    gluedInr i f P ≫ mapToPushout i f P =
      P.fst.hom ≫ pushout.inr i f := by
  letI := hasPushout i f P
  exact pushout.inr_desc _ _ _

/-- The scheme over `pushout i f` obtained by gluing a compatible pair along its overlap. -/
noncomputable def gluedObject (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) : Over (pushout i f) :=
  Over.mk (mapToPushout i f P)

/-- The underlying scheme of `gluedObject i f P` is the selected pushout of the overlap span. -/
theorem gluedObject_left (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    (gluedObject i f P).left = gluedPushout i f P := rfl

/-- The map on overlaps induced by a morphism of compatible pairs. -/
abbrev overlapMap (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    {P Q : CategoricalPullback (Over.pullback f) (Over.pullback i)} (k : P ⟶ Q) :
    overlap i f P ⟶ overlap i f Q :=
  ((Over.pullback f).map k.fst).left

/-- The overlap map is the underlying map produced by base change from `k.fst`. -/
theorem overlapMap_def (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    {P Q : CategoricalPullback (Over.pullback f) (Over.pullback i)} (k : P ⟶ Q) :
    overlapMap i f k = ((Over.pullback f).map k.fst).left := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The overlap map commutes with the first overlap projections. -/
theorem toFst_naturality (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P Q : CategoricalPullback (Over.pullback f) (Over.pullback i)} (k : P ⟶ Q) :
    toFst i f P ≫ k.fst.left = overlapMap i f k ≫ toFst i f Q := by
  simp [toFst, overlapMap, Over.pullback_map_left]

set_option backward.isDefEq.respectTransparency false in
/-- The overlap map commutes with the second overlap projections. -/
theorem toSnd_naturality (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P Q : CategoricalPullback (Over.pullback f) (Over.pullback i)} (k : P ⟶ Q) :
    toSnd i f P ≫ k.snd.left = overlapMap i f k ≫ toSnd i f Q := by
  have h := congrArg (fun k ↦ k.left) k.w
  dsimp at h
  dsimp [toSnd, overlapMap]
  calc
    _ = P.iso.hom.left ≫ ((Over.pullback i).map k.snd).left ≫
        pullback.fst Q.snd.hom i := by simp [Over.pullback_map_left, Category.assoc]
    _ = _ := by rw [← Category.assoc, ← h]; rfl

/-- The underlying morphism between glued pushouts induced by a morphism of compatible pairs. -/
noncomputable def gluedMapUnderlying (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P Q : CategoricalPullback (Over.pullback f) (Over.pullback i)} (k : P ⟶ Q) :
    (gluedObject i f P).left ⟶ (gluedObject i f Q).left :=
  @pushout.map Scheme.{u} _ _ _ _ _ _ _
    (toSnd i f P) (toFst i f P) (hasPushout i f P)
      (toSnd i f Q) (toFst i f Q) (hasPushout i f Q)
      k.snd.left k.fst.left (overlapMap i f k)
      (toSnd_naturality i f k) (toFst_naturality i f k)

set_option backward.isDefEq.respectTransparency false in
/-- The glued underlying morphism commutes with the structure maps to `pushout i f`. -/
theorem gluedMapUnderlying_over (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P Q : CategoricalPullback (Over.pullback f) (Over.pullback i)} (k : P ⟶ Q) :
    gluedMapUnderlying i f k ≫ mapToPushout i f Q = mapToPushout i f P := by
  apply @pushout.hom_ext _ _ _ _ _ (toSnd i f P) (toFst i f P)
    (hasPushout i f P)
  · simp [gluedMapUnderlying, mapToPushout, pushout.map, 
      Category.assoc]
  · simp [gluedMapUnderlying, mapToPushout, pushout.map, 
      Category.assoc]

/-- The morphism of schemes over `pushout i f` induced by a morphism of compatible pairs. -/
noncomputable def glueMap (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P Q : CategoricalPullback (Over.pullback f) (Over.pullback i)} (k : P ⟶ Q) :
    gluedObject i f P ⟶ gluedObject i f Q :=
  Over.homMk (gluedMapUnderlying i f k) (gluedMapUnderlying_over i f k)

/-- The underlying map of `glueMap i f k` is the canonical map between the selected pushouts. -/
theorem glueMap_left (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P Q : CategoricalPullback (Over.pullback f) (Over.pullback i)} (k : P ⟶ Q) :
    (glueMap i f k).left = gluedMapUnderlying i f k := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The glued map attached to an identity morphism is an identity. -/
theorem glueMap_id (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    glueMap i f (𝟙 P) = 𝟙 (gluedObject i f P) := by
  apply Over.OverMorphism.ext
  change gluedMapUnderlying i f (𝟙 P) = 𝟙 (gluedPushout i f P)
  apply @pushout.hom_ext _ _ _ _ _ (toSnd i f P) (toFst i f P)
    (hasPushout i f P) <;> simp [gluedMapUnderlying, gluedObject, gluedPushout, pushout.map]

set_option backward.isDefEq.respectTransparency false in
/-- Glued maps preserve composition. -/
theorem glueMap_comp (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    {P Q R : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    (k : P ⟶ Q) (l : Q ⟶ R) :
    glueMap i f (k ≫ l) = glueMap i f k ≫ glueMap i f l := by
  apply Over.OverMorphism.ext
  change gluedMapUnderlying i f (k ≫ l) =
    gluedMapUnderlying i f k ≫ gluedMapUnderlying i f l
  apply @pushout.hom_ext _ _ _ _ _ (toSnd i f P) (toFst i f P)
    (hasPushout i f P) <;> simp [gluedMapUnderlying, pushout.map, 
      Category.assoc]

/-- The pushout gluing functor from compatible schemes over `Y` and `X'` to schemes over the
canonical pushout. -/
noncomputable def glue (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f] :
    CategoricalPullback (Over.pullback f) (Over.pullback i) ⥤ Over (pushout i f) where
  obj := gluedObject i f
  map := glueMap i f
  map_id := glueMap_id i f
  map_comp := glueMap_comp i f

/-- On objects, `glue i f` has the selected pushout as underlying scheme. -/
theorem glue_obj_left (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i)) :
    ((glue i f).obj P).left = gluedPushout i f P := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The pullback-lift equation used by the first component of `toBaseChange`. -/
theorem toBaseChangeFst_condition (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : (glue i f).obj P ⟶ Z) :
    (gluedInr i f P ≫ k.left) ≫ Z.hom =
      P.fst.hom ≫ pushout.inr i f := by
  rw [Category.assoc, Over.w k]
  exact mapToPushout_inr i f P

/-- The first pullback lift is a morphism over `Y`. -/
theorem toBaseChangeFst_over (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : (glue i f).obj P ⟶ Z) :
      pullback.lift (gluedInr i f P ≫ k.left) P.fst.hom
        (toBaseChangeFst_condition i f k) ≫ pullback.snd Z.hom (pushout.inr i f) =
      P.fst.hom := by
  exact pullback.lift_snd _ _ _

/-- The first component of the adjunction map into base change. -/
noncomputable def toBaseChangeFst (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : (glue i f).obj P ⟶ Z) :
    P.fst ⟶ ((baseChange i f).obj Z).fst :=
  Over.homMk
    (pullback.lift (gluedInr i f P ≫ k.left) P.fst.hom
      (toBaseChangeFst_condition i f k))
    (toBaseChangeFst_over i f k)

set_option backward.isDefEq.respectTransparency false in
/-- The pullback-lift equation used by the second component of `toBaseChange`. -/
theorem toBaseChangeSnd_condition (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : (glue i f).obj P ⟶ Z) :
    (gluedInl i f P ≫ k.left) ≫ Z.hom =
      P.snd.hom ≫ pushout.inl i f := by
  rw [Category.assoc, Over.w k]
  exact mapToPushout_inl i f P

/-- The second pullback lift is a morphism over `X'`. -/
theorem toBaseChangeSnd_over (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : (glue i f).obj P ⟶ Z) :
      pullback.lift (gluedInl i f P ≫ k.left) P.snd.hom
        (toBaseChangeSnd_condition i f k) ≫ pullback.snd Z.hom (pushout.inl i f) =
      P.snd.hom := by
  exact pullback.lift_snd _ _ _

/-- The second component of the adjunction map into base change. -/
noncomputable def toBaseChangeSnd (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : (glue i f).obj P ⟶ Z) :
    P.snd ⟶ ((baseChange i f).obj Z).snd :=
  Over.homMk
    (pullback.lift (gluedInl i f P ≫ k.left) P.snd.hom
      (toBaseChangeSnd_condition i f k))
    (toBaseChangeSnd_over i f k)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two components of the adjunction map satisfy the categorical-pullback compatibility
condition. -/
theorem toBaseChange_w (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : (glue i f).obj P ⟶ Z) :
    (Over.pullback f).map (toBaseChangeFst i f k) ≫ ((baseChange i f).obj Z).iso.hom =
      P.iso.hom ≫ (Over.pullback i).map (toBaseChangeSnd i f k) := by
  let Q := (baseChange i f).obj Z
  let a := (Over.pullback f).map (toBaseChangeFst i f k) ≫ Q.iso.hom
  let b := P.iso.hom ≫ (Over.pullback i).map (toBaseChangeSnd i f k)
  have hi : Q.iso.hom.left ≫ pullback.fst Q.snd.hom i ≫
      pullback.fst Z.hom (pushout.inl i f) =
      pullback.fst Q.fst.hom f ≫ pullback.fst Z.hom (pushout.inr i f) :=
    baseChange_iso_hom_fst_fst i f Z
  have hf : ((Over.pullback f).map (toBaseChangeFst i f k)).left ≫
      pullback.fst Q.fst.hom f =
      pullback.fst P.fst.hom f ≫ (toBaseChangeFst i f k).left :=
    pullback_map_left_fst f (toBaseChangeFst i f k)
  have hs : ((Over.pullback i).map (toBaseChangeSnd i f k)).left ≫
      pullback.fst Q.snd.hom i =
      pullback.fst P.snd.hom i ≫ (toBaseChangeSnd i f k).left :=
    pullback_map_left_fst i (toBaseChangeSnd i f k)
  have hF : (toBaseChangeFst i f k).left ≫ pullback.fst Z.hom (pushout.inr i f) =
      gluedInr i f P ≫ k.left := pullback.lift_fst _ _ _
  have hS : (toBaseChangeSnd i f k).left ≫ pullback.fst Z.hom (pushout.inl i f) =
      gluedInl i f P ≫ k.left := pullback.lift_fst _ _ _
  have h := (Over.w a).trans (Over.w b).symm
  change a.left ≫ pullback.snd Q.snd.hom i = b.left ≫ pullback.snd Q.snd.hom i at h
  apply Over.OverMorphism.ext
  change a.left = b.left
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · change (a.left ≫ pullback.fst Q.snd.hom i) ≫
          pullback.fst Z.hom (pushout.inl i f) =
        (b.left ≫ pullback.fst Q.snd.hom i) ≫ pullback.fst Z.hom (pushout.inl i f)
      simp only [a, b, Over.comp_left, Category.assoc, hi, reassoc_of% hf,
        reassoc_of% hs, hF, hS]
      have q : toFst i f P ≫ gluedInr i f P = toSnd i f P ≫ gluedInl i f P :=
        (@pushout.condition Scheme.{u} _ _ _ _ (toSnd i f P) (toFst i f P)
          (hasPushout i f P)).symm
      simpa only [toFst, toSnd, Category.assoc] using congrArg (fun q ↦ q ≫ k.left) q
    · change (a.left ≫ pullback.fst Q.snd.hom i) ≫ Q.snd.hom =
        (b.left ≫ pullback.fst Q.snd.hom i) ≫ Q.snd.hom
      simpa only [Category.assoc, pullback.condition] using congrArg (fun q ↦ q ≫ i) h
  · exact h

/-- A morphism from a glued object to `Z` gives a compatible pair of morphisms into the two
base changes of `Z`. -/
noncomputable def toBaseChange (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : (glue i f).obj P ⟶ Z) :
    P ⟶ (baseChange i f).obj Z where
  fst := toBaseChangeFst i f k
  snd := toBaseChangeSnd i f k
  w := toBaseChange_w i f k

/-- The first projection of `toBaseChange i f k` is its canonical pullback lift. -/
theorem toBaseChange_fst (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : (glue i f).obj P ⟶ Z) :
    (toBaseChange i f k).fst = toBaseChangeFst i f k := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The maps induced from a compatible pair to the two pullbacks of `Z` agree on the overlap. -/
theorem fromBaseChange_condition (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : P ⟶ (baseChange i f).obj Z) :
    toSnd i f P ≫ k.snd.left ≫ pullback.fst Z.hom (pushout.inl i f) =
      toFst i f P ≫ k.fst.left ≫ pullback.fst Z.hom (pushout.inr i f) := by
  let Q := (baseChange i f).obj Z
  have hi : Q.iso.hom.left ≫ pullback.fst Q.snd.hom i ≫
      pullback.fst Z.hom (pushout.inl i f) =
      pullback.fst Q.fst.hom f ≫ pullback.fst Z.hom (pushout.inr i f) :=
    baseChange_iso_hom_fst_fst i f Z
  have hf : ((Over.pullback f).map k.fst).left ≫ pullback.fst Q.fst.hom f =
      pullback.fst P.fst.hom f ≫ k.fst.left := pullback_map_left_fst f k.fst
  have hs : ((Over.pullback i).map k.snd).left ≫ pullback.fst Q.snd.hom i =
      pullback.fst P.snd.hom i ≫ k.snd.left := pullback_map_left_fst i k.snd
  have h := congrArg (fun k ↦ k.left) k.w
  change ((Over.pullback f).map k.fst).left ≫ Q.iso.hom.left =
    P.iso.hom.left ≫ ((Over.pullback i).map k.snd).left at h
  have h' := congrArg (fun k ↦ k ≫ pullback.fst Q.snd.hom i ≫
    pullback.fst Z.hom (pushout.inl i f)) h
  simpa only [Category.assoc, hi, reassoc_of% hf, reassoc_of% hs,
    toSnd, toFst] using h'.symm

/-- The underlying map from a glued pushout obtained from a morphism into the base-change
pair. -/
noncomputable def fromBaseChangeUnderlying (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : P ⟶ (baseChange i f).obj Z) :
    ((glue i f).obj P).left ⟶ Z.left :=
  @pushout.desc Scheme.{u} _ _ _ _ _ (toSnd i f P) (toFst i f P)
    (hasPushout i f P) (k.snd.left ≫ pullback.fst Z.hom (pushout.inl i f))
      (k.fst.left ≫ pullback.fst Z.hom (pushout.inr i f))
      (fromBaseChange_condition i f k)

set_option backward.isDefEq.respectTransparency false in
/-- The map out of the glued pushout lies over `pushout i f`. -/
theorem fromBaseChange_over (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : P ⟶ (baseChange i f).obj Z) :
    fromBaseChangeUnderlying i f k ≫ Z.hom = mapToPushout i f P := by
  apply @pushout.hom_ext _ _ _ _ _ (toSnd i f P) (toFst i f P)
    (hasPushout i f P)
  · have h := Over.w k.snd
    change k.snd.left ≫ pullback.snd Z.hom (pushout.inl i f) = P.snd.hom at h
    simpa only [fromBaseChangeUnderlying, mapToPushout, Category.assoc,
      pushout.inl_desc, pushout.inl_desc_assoc, pullback.condition] using
      congrArg (fun k ↦ k ≫ pushout.inl i f) h
  · have h := Over.w k.fst
    change k.fst.left ≫ pullback.snd Z.hom (pushout.inr i f) = P.fst.hom at h
    simpa only [fromBaseChangeUnderlying, mapToPushout, Category.assoc,
      pushout.inr_desc, pushout.inr_desc_assoc, pullback.condition] using
      congrArg (fun k ↦ k ≫ pushout.inr i f) h

/-- A compatible pair of morphisms into the base changes of `Z` descends to a morphism from
the glued pushout to `Z`. -/
noncomputable def fromBaseChange (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : P ⟶ (baseChange i f).obj Z) :
    (glue i f).obj P ⟶ Z :=
  Over.homMk (fromBaseChangeUnderlying i f k) (fromBaseChange_over i f k)

/-- The underlying map of `fromBaseChange i f k` is the map induced by pushout descent. -/
theorem fromBaseChange_left (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : P ⟶ (baseChange i f).obj Z) :
    (fromBaseChange i f k).left = fromBaseChangeUnderlying i f k := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Descending a morphism after pulling it back recovers the original morphism. -/
theorem fromToBaseChange (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : (glue i f).obj P ⟶ Z) :
    fromBaseChange i f (toBaseChange i f k) = k := by
  apply Over.OverMorphism.ext
  change fromBaseChangeUnderlying i f (toBaseChange i f k) = k.left
  apply @pushout.hom_ext _ _ _ _ _ (toSnd i f P) (toFst i f P)
    (hasPushout i f P) <;>
    simp [fromBaseChangeUnderlying, toBaseChange, toBaseChangeFst, toBaseChangeSnd,
      gluedInl, gluedInr]

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a descended compatible pair recovers the original pair. -/
theorem toFromBaseChange (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : P ⟶ (baseChange i f).obj Z) :
    toBaseChange i f (fromBaseChange i f k) = k := by
  apply CategoricalPullback.hom_ext
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp [toBaseChange, toBaseChangeFst, fromBaseChange,
        fromBaseChangeUnderlying, gluedInr]
    · have h := Over.w k.fst
      change k.fst.left ≫ pullback.snd Z.hom (pushout.inr i f) = P.fst.hom at h
      simpa only [toBaseChange, toBaseChangeFst, Over.homMk_left, pullback.lift_snd] using h.symm
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp [toBaseChange, toBaseChangeSnd, fromBaseChange,
        fromBaseChangeUnderlying, gluedInl]
    · have h := Over.w k.snd
      change k.snd.left ≫ pullback.snd Z.hom (pushout.inl i f) = P.snd.hom at h
      simpa only [toBaseChange, toBaseChangeSnd, Over.homMk_left, pullback.lift_snd] using h.symm

/-- The pushout universal property identifies maps out of a glued object with compatible maps
into the two base changes. -/
noncomputable def homEquiv (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i))
    (Z : Over (pushout i f)) :
    ((glue i f).obj P ⟶ Z) ≃ (P ⟶ (baseChange i f).obj Z) where
  toFun := toBaseChange i f
  invFun := fromBaseChange i f
  left_inv := fromToBaseChange i f
  right_inv := toFromBaseChange i f

/-- The forward action of `homEquiv` is the canonical pair of pullback lifts. -/
theorem homEquiv_apply (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i))
    (Z : Over (pushout i f)) (k : (glue i f).obj P ⟶ Z) :
    homEquiv i f P Z k = toBaseChange i f k := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `homEquiv` in the compatible-pair variable, in inverse form. -/
theorem homEquiv_naturality_left_symm (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P' P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z : Over (pushout i f)} (k : P' ⟶ P) (l : P ⟶ (baseChange i f).obj Z) :
    fromBaseChange i f (k ≫ l) = (glue i f).map k ≫ fromBaseChange i f l := by
  apply Over.OverMorphism.ext
  change fromBaseChangeUnderlying i f (k ≫ l) =
    gluedMapUnderlying i f k ≫ fromBaseChangeUnderlying i f l
  apply @pushout.hom_ext _ _ _ _ _ (toSnd i f P') (toFst i f P')
    (hasPushout i f P') <;>
    simp [fromBaseChangeUnderlying, gluedMapUnderlying, pushout.map, 
      Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `homEquiv` in the scheme-over-the-pushout variable. -/
theorem homEquiv_naturality_right (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    {P : CategoricalPullback (Over.pullback f) (Over.pullback i)}
    {Z Z' : Over (pushout i f)} (k : (glue i f).obj P ⟶ Z) (l : Z ⟶ Z') :
    toBaseChange i f (k ≫ l) = toBaseChange i f k ≫ (baseChange i f).map l := by
  apply CategoricalPullback.hom_ext
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext <;>
      simp [toBaseChange, toBaseChangeFst, baseChange, square,
        Over.pullback_map_left, 
        Category.assoc]
  · apply Over.OverMorphism.ext
    apply pullback.hom_ext <;>
      simp [toBaseChange, toBaseChangeSnd, baseChange, square,
        Over.pullback_map_left, 
        Category.assoc]

/-- The natural hom-set equivalence underlying the gluing adjunction. -/
noncomputable def coreHomEquiv (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f] :
    Adjunction.CoreHomEquiv (glue i f) (baseChange i f) where
  homEquiv := homEquiv i f
  homEquiv_naturality_left_symm := homEquiv_naturality_left_symm i f
  homEquiv_naturality_right := homEquiv_naturality_right i f

/-- The hom-set equivalence of `coreHomEquiv` is the pushout/base-change equivalence. -/
theorem coreHomEquiv_homEquiv (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f] :
    (coreHomEquiv i f).homEquiv = homEquiv i f := rfl

/-- The pushout gluing functor is left adjoint to base change. -/
noncomputable def adjunction (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f] : glue i f ⊣ baseChange i f :=
  Adjunction.mkOfHomEquiv (coreHomEquiv i f)

/-- The hom-set equivalence of the gluing adjunction is the explicit pushout/base-change
equivalence. -/
theorem adjunction_homEquiv (i : X ⟶ X') (f : X ⟶ Y)
    [IsThickening i] [IsAffineHom f]
    (P : CategoricalPullback (Over.pullback f) (Over.pullback i))
    (Z : Over (pushout i f)) :
    (adjunction i f).homEquiv P Z = homEquiv i f P Z := by
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv (coreHomEquiv i f)) P) Z

/-- The unit of the adjunction from pushout gluing to base change is an isomorphism. -/
theorem unitIsIso (i : X ⟶ X') (f : X ⟶ Y) [IsThickening i] [IsAffineHom f] :
    IsIso (adjunction i f).unit := sorry

end AlgebraicGeometry.Scheme.Pushout.Gluing
