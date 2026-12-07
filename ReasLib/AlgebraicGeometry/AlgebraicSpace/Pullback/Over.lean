module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Base change in slices of algebraic spaces

The comparison morphism for base change, pullback along a scheme, and the explicit
slice pullback functor. These constructions use the fibre products in `Pullback`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The comparison morphism `X ×_Z Z' ⟶ Y ×_Z Z'` induced by `f : X ⟶ Y`. -/
noncomputable def overBaseChange {S : Scheme.{u}} {X Y Z Z' : AlgebraicSpace S}
    (f : X ⟶ Y) (h : Y ⟶ Z) (g : Z' ⟶ Z) :
    pullback (f ≫ h) g ⟶ pullback h g :=
  pullback.lift (pullback.fst (f ≫ h) g ≫ f) (pullback.snd (f ≫ h) g)
    (by simpa only [Category.assoc] using
      (pullback.condition (f := f ≫ h) (g := g)))

/-- The first projection of the base-change comparison is the original first projection
followed by `f`. -/
theorem overBaseChange_fst {S : Scheme.{u}} {X Y Z Z' : AlgebraicSpace S}
    (f : X ⟶ Y) (h : Y ⟶ Z) (g : Z' ⟶ Z) :
    overBaseChange f h g ≫ pullback.fst h g = pullback.fst (f ≫ h) g ≫ f := by
  unfold overBaseChange
  exact pullback.lift_fst _ _ _

/-- The second projection of the base-change comparison is the original second projection.
-/
theorem overBaseChange_snd {S : Scheme.{u}} {X Y Z Z' : AlgebraicSpace S}
    (f : X ⟶ Y) (h : Y ⟶ Z) (g : Z' ⟶ Z) :
    overBaseChange f h g ≫ pullback.snd h g = pullback.snd (f ≫ h) g := by
  unfold overBaseChange
  exact pullback.lift_snd _ _ _

/-- The functor of points of the fibre product of `X` with a scheme over `Y`. -/
def pullbackAlongSchemeFunctorOfPoints {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {V : Over S} (b : ofOver V ⟶ Y) : (Over S)ᵒᵖ ⥤ Type u :=
  let fP : X.functorOfPoints ⟶ Y.functorOfPoints := f
  let bP : (ofOver V).functorOfPoints ⟶ Y.functorOfPoints := b
  pullback fP bP

/-- The first projection of the functor-of-points fibre product. -/
def pullbackAlongSchemeFstNat {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {V : Over S} (b : ofOver V ⟶ Y) :
    pullbackAlongSchemeFunctorOfPoints f b ⟶ X.functorOfPoints :=
  let fP : X.functorOfPoints ⟶ Y.functorOfPoints := f
  let bP : (ofOver V).functorOfPoints ⟶ Y.functorOfPoints := b
  pullback.fst fP bP

/-- The second projection of the functor-of-points fibre product. -/
def pullbackAlongSchemeSndNat {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {V : Over S} (b : ofOver V ⟶ Y) :
    pullbackAlongSchemeFunctorOfPoints f b ⟶ (ofOver V).functorOfPoints :=
  let fP : X.functorOfPoints ⟶ Y.functorOfPoints := f
  let bP : (ofOver V).functorOfPoints ⟶ Y.functorOfPoints := b
  pullback.snd fP bP

/-- The fibre product `V ×_Y X` of an algebraic space morphism `f : X ⟶ Y` with
a morphism from a scheme `V` over `S`. -/
def pullbackAlongScheme {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {V : Over S} (b : ofOver V ⟶ Y) : AlgebraicSpace S :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOver f b Y.isSheaf Y.representableDiagonal

namespace pullbackAlongScheme

/-- The projection `V ×_Y X ⟶ X`. -/
def fst {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) {V : Over S}
    (b : ofOver V ⟶ Y) : pullbackAlongScheme f b ⟶ X :=
  pullbackAlongSchemeFstNat f b

/-- The projection `V ×_Y X ⟶ V`. -/
def snd {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) {V : Over S}
    (b : ofOver V ⟶ Y) : pullbackAlongScheme f b ⟶ ofOver V :=
  pullbackAlongSchemeSndNat f b

/-- The functor of points of `pullbackAlongScheme f b` is the presheaf pullback. -/
theorem functorOfPoints_eq {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {V : Over S} (b : ofOver V ⟶ Y) :
    (pullbackAlongScheme f b).functorOfPoints =
      pullbackAlongSchemeFunctorOfPoints f b :=
  rfl

/-- The two projections of `pullbackAlongScheme f b` commute with `f` and `b`. -/
theorem fst_comp {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {V : Over S} (b : ofOver V ⟶ Y) : fst f b ≫ f = snd f b ≫ b := by
  dsimp only [fst, snd, pullbackAlongSchemeFstNat, pullbackAlongSchemeSndNat]
  exact Limits.pullback.condition (C := (Over S)ᵒᵖ ⥤ Type u)
    (f := (f : X.functorOfPoints ⟶ Y.functorOfPoints))
    (g := (b : (ofOver V).functorOfPoints ⟶ Y.functorOfPoints))

/-- `V ×_Y X` is a fibre product of `f` and a morphism from a scheme over `Y`. -/
theorem isPullback {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {V : Over S} (b : ofOver V ⟶ Y) :
    IsPullback (fst f b) (snd f b) f b :=
  AlgebraicGeometry.AlgebraicSpace.isPullback f b

end pullbackAlongScheme

/-- The fibre product `X ×_W V` of an object `g : X ⟶ W` of `Over W` along
`f : V ⟶ W`. -/
def overPullbackObj {S : Scheme.{u}} {V W : AlgebraicSpace S} (f : V ⟶ W)
    (g : Over W) : AlgebraicSpace S :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOver g.hom f W.isSheaf W.representableDiagonal

/-- The first projection `X ×_W V ⟶ X`. -/
def overPullbackFst {S : Scheme.{u}} {V W : AlgebraicSpace S} (f : V ⟶ W)
    (g : Over W) : overPullbackObj f g ⟶ g.left :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverFst g.hom f W.isSheaf W.representableDiagonal

/-- The second projection `X ×_W V ⟶ V`, the structure morphism of the
base-changed object over `V`. -/
def overPullbackSnd {S : Scheme.{u}} {V W : AlgebraicSpace S} (f : V ⟶ W)
    (g : Over W) : overPullbackObj f g ⟶ V :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd g.hom f W.isSheaf W.representableDiagonal

/-- The explicit fibre-product projections form a commutative square. -/
@[reassoc]
theorem overPullback_condition {S : Scheme.{u}} {V W : AlgebraicSpace S}
    (f : V ⟶ W) (g : Over W) :
    overPullbackFst f g ≫ g.hom = overPullbackSnd f g ≫ f :=
  (AlgebraicGeometry.AlgebraicSpace.isPullback g.hom f).w

/-- The pair `(overPullbackFst f g ≫ u.left, overPullbackSnd f g)` is a cone
over `h.hom` and `f`. -/
theorem overPullback_fst_comp {S : Scheme.{u}} {V W : AlgebraicSpace S}
    (f : V ⟶ W) {g h : Over W} (u : g ⟶ h) :
    (overPullbackFst f g ≫ u.left) ≫ h.hom = overPullbackSnd f g ≫ f := by
  rw [Category.assoc, Over.w u]
  exact (AlgebraicGeometry.AlgebraicSpace.isPullback g.hom f).w

/-- The morphism `X ×_W V ⟶ X' ×_W V` induced by a morphism of objects of
`Over W`. -/
def overPullbackMap {S : Scheme.{u}} {V W : AlgebraicSpace S} (f : V ⟶ W)
    {g h : Over W} (u : g ⟶ h) :
    overPullbackObj f g ⟶ overPullbackObj f h :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift h.hom f (overPullbackFst f g ≫ u.left) (overPullbackSnd f g)
    (overPullback_fst_comp f u)

/-- The induced map of fibre products commutes with the first projections. -/
@[reassoc (attr := simp)]
theorem overPullbackMap_fst {S : Scheme.{u}} {V W : AlgebraicSpace S}
    (f : V ⟶ W) {g h : Over W} (a : g ⟶ h) :
    overPullbackMap f a ≫ overPullbackFst f h = overPullbackFst f g ≫ a.left :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift_fst _ _ _ _ _

/-- The induced map of fibre products commutes with the projections to `V`. -/
theorem overPullbackMap_snd {S : Scheme.{u}} {V W : AlgebraicSpace S}
    (f : V ⟶ W) {g h : Over W} (u : g ⟶ h) :
    overPullbackMap f u ≫ overPullbackSnd f h = overPullbackSnd f g :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift_snd _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The map of fibre products induced by an identity is the identity. -/
theorem overPullbackMap_id {S : Scheme.{u}} {V W : AlgebraicSpace S}
    (f : V ⟶ W) (g : Over W) :
    overPullbackMap f (𝟙 g) = 𝟙 (overPullbackObj f g) := by
  apply (AlgebraicGeometry.AlgebraicSpace.isPullback g.hom f).hom_ext
  · change overPullbackMap f (𝟙 g) ≫ overPullbackFst f g =
      𝟙 (overPullbackObj f g) ≫ overPullbackFst f g
    rw [overPullbackMap_fst, Over.id_left, Category.comp_id, Category.id_comp]
  · change overPullbackMap f (𝟙 g) ≫ overPullbackSnd f g =
      𝟙 (overPullbackObj f g) ≫ overPullbackSnd f g
    rw [overPullbackMap_snd, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The map of fibre products induced by a composite is the composite of the induced maps. -/
theorem overPullbackMap_comp {S : Scheme.{u}} {V W : AlgebraicSpace S}
    (f : V ⟶ W) {g h k : Over W} (a : g ⟶ h) (b : h ⟶ k) :
    overPullbackMap f (a ≫ b) = overPullbackMap f a ≫ overPullbackMap f b := by
  apply (AlgebraicGeometry.AlgebraicSpace.isPullback k.hom f).hom_ext
  · change overPullbackMap f (a ≫ b) ≫ overPullbackFst f k =
      (overPullbackMap f a ≫ overPullbackMap f b) ≫ overPullbackFst f k
    simp only [Category.assoc, overPullbackMap_fst, overPullbackMap_fst_assoc,
      Over.comp_left]
  · change overPullbackMap f (a ≫ b) ≫ overPullbackSnd f k =
      (overPullbackMap f a ≫ overPullbackMap f b) ≫ overPullbackSnd f k
    simp only [Category.assoc, overPullbackMap_snd]

/-- Slice base change along `f : V ⟶ W`, sending `g : X ⟶ W` to
`X ×_W V ⟶ V`. -/
def overPullback {S : Scheme.{u}} {V W : AlgebraicSpace S} (f : V ⟶ W) :
    Over W ⥤ Over V where
  obj g := Over.mk (overPullbackSnd f g)
  map u := Over.homMk (overPullbackMap f u) (overPullbackMap_snd f u)
  map_id g := by
    apply Over.OverMorphism.ext
    exact overPullbackMap_id f g
  map_comp a b := by
    apply Over.OverMorphism.ext
    exact overPullbackMap_comp f a b

/-- The structure morphism of `overPullback f` is the second projection of the
fibre product. -/
theorem overPullback_obj_hom {S : Scheme.{u}} {V W : AlgebraicSpace S}
    (f : V ⟶ W) (g : Over W) :
    ((overPullback f).obj g).hom = overPullbackSnd f g := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The explicit sheaf fibre product and the standard slice pullback are canonically
isomorphic. The comparison retains both fibre-product projections. -/
def overPullbackIso {S : Scheme.{u}} {V W : AlgebraicSpace S} (f : V ⟶ W) :
    overPullback f ≅ Over.pullback f :=
  NatIso.ofComponents
    (fun g ↦ Over.isoMk (AlgebraicGeometry.AlgebraicSpace.isPullback g.hom f).isoPullback
      (AlgebraicGeometry.AlgebraicSpace.isPullback g.hom f).isoPullback_hom_snd)
    (by
      intro g h a
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · change (overPullbackMap f a ≫ (AlgebraicGeometry.AlgebraicSpace.isPullback h.hom f).isoPullback.hom) ≫
            pullback.fst h.hom f =
          ((AlgebraicGeometry.AlgebraicSpace.isPullback g.hom f).isoPullback.hom ≫
            pullback.lift (pullback.fst g.hom f ≫ a.left) (pullback.snd g.hom f) _) ≫
              pullback.fst h.hom f
        simp only [Category.assoc, IsPullback.isoPullback_hom_fst,
          pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
        exact overPullbackMap_fst f a
      · change (overPullbackMap f a ≫ (AlgebraicGeometry.AlgebraicSpace.isPullback h.hom f).isoPullback.hom) ≫
            pullback.snd h.hom f =
          ((AlgebraicGeometry.AlgebraicSpace.isPullback g.hom f).isoPullback.hom ≫
            pullback.lift (pullback.fst g.hom f ≫ a.left) (pullback.snd g.hom f) _) ≫
              pullback.snd h.hom f
        simp only [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd]
        exact overPullbackMap_snd f a)

/-- The standard first projection recovers the explicit first projection. -/
@[reassoc (attr := simp)]
theorem overPullbackIso_hom_fst {S : Scheme.{u}} {V W : AlgebraicSpace S}
    (f : V ⟶ W) (g : Over W) :
    ((overPullbackIso f).hom.app g).left ≫ pullback.fst g.hom f =
      overPullbackFst f g :=
  (AlgebraicGeometry.AlgebraicSpace.isPullback g.hom f).isoPullback_hom_fst

/-- The standard structure map recovers the explicit second projection. -/
@[reassoc (attr := simp)]
theorem overPullbackIso_hom_snd {S : Scheme.{u}} {V W : AlgebraicSpace S}
    (f : V ⟶ W) (g : Over W) :
    ((overPullbackIso f).hom.app g).left ≫ pullback.snd g.hom f =
      overPullbackSnd f g :=
  (AlgebraicGeometry.AlgebraicSpace.isPullback g.hom f).isoPullback_hom_snd

/-- The inverse comparison retains the first projection as well. -/
@[reassoc (attr := simp)]
theorem overPullbackIso_inv_fst {S : Scheme.{u}} {V W : AlgebraicSpace S}
    (f : V ⟶ W) (g : Over W) :
    ((overPullbackIso f).inv.app g).left ≫ overPullbackFst f g =
      pullback.fst g.hom f :=
  (AlgebraicGeometry.AlgebraicSpace.isPullback g.hom f).isoPullback_inv_fst

/-- The inverse comparison retains the second projection as well. -/
@[reassoc (attr := simp)]
theorem overPullbackIso_inv_snd {S : Scheme.{u}} {V W : AlgebraicSpace S}
    (f : V ⟶ W) (g : Over W) :
    ((overPullbackIso f).inv.app g).left ≫ overPullbackSnd f g =
      pullback.snd g.hom f :=
  (AlgebraicGeometry.AlgebraicSpace.isPullback g.hom f).isoPullback_inv_snd

end AlgebraicGeometry.AlgebraicSpace
