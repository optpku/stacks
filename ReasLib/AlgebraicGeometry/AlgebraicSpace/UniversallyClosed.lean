module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Topology.Defs.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversalHomeomorphism

/-!
# Closed morphisms of algebraic spaces

A morphism of algebraic spaces is closed when it induces a closed map on
underlying point spaces, and universally closed when every base change is closed.
Closedness uses the canonical topology on `Points`; equivalent presentations of
that topology remain explicit parameters in the characterization theorems.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The map on points induced by `f` is a closed map with respect to the given
topologies on the source and target point spaces. -/
def isClosedMapOnPoints {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (τX : TopologicalSpace (Points X)) (τY : TopologicalSpace (Points Y))
    (f : X ⟶ Y) : Prop :=
  @IsClosedMap (Points X) (Points Y) τX τY (Points.map f)

/-- Being a closed map on points means closed sets in the source point space have
closed images in the target. -/
theorem isClosedMapOnPoints_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (τX : TopologicalSpace (Points X)) (τY : TopologicalSpace (Points Y))
    (f : X ⟶ Y) :
    isClosedMapOnPoints τX τY f ↔
      ∀ (U : Set (Points X)),
        @IsClosed (Points X) τX U → @IsClosed (Points Y) τY (Points.map f '' U) :=
  Iff.rfl

/-- The morphism property of inducing a closed map on canonical point spaces. -/
def pointsIsClosedMap {S : Scheme.{u}} : MorphismProperty (AlgebraicSpace S) :=
  fun {X Y} f ↦ IsClosedMap (Points.map f)

/-- A morphism induces a closed map on points if it does so for every pair of
canonical topologies on the source and target. -/
theorem pointsIsClosedMap_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    pointsIsClosedMap f ↔
      ∀ (τX : TopologicalSpace (Points X)) (τY : TopologicalSpace (Points Y)),
        IsPointsTopology X τX → IsPointsTopology Y τY →
          isClosedMapOnPoints τX τY f :=
  by
    have hcanon : ∀ (T : AlgebraicSpace S),
        IsPointsTopology T (instTopologicalSpacePoints T) := by
      intro T U p hp hs
      exact (Points.isOpenQuotientMap_mapOfOver p hp hs).isQuotientMap
    have heq : ∀ (T : AlgebraicSpace S) {τ : TopologicalSpace (Points T)},
        IsPointsTopology T τ →
          τ = instTopologicalSpacePoints T := by
      intro T τ hτ
      obtain ⟨U, p, hp, hs⟩ := T.atlas
      simpa [Points.mapOfOver] using (hτ U p hp hs).eq_coinduced.trans
        (Points.eq_coinduced_mapOfOver p hp hs).symm
    constructor
    · intro hf τX τY hX hY
      dsimp [pointsIsClosedMap] at hf
      change @IsClosedMap (Points X) (Points Y)
        (instTopologicalSpacePoints X)
        (instTopologicalSpacePoints Y) (Points.map f) at hf
      rw [← heq X hX, ← heq Y hY] at hf
      exact hf
    · intro hf
      exact hf _ _ (hcanon X) (hcanon Y)

/-- A morphism of algebraic spaces is closed if the induced map on underlying
point spaces is a closed map. -/
@[mk_iff]
class Closed {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The map on points induced by `f` is closed in the canonical topologies. -/
  isClosedMap : pointsIsClosedMap f

namespace Closed

/-- The identity morphism of an algebraic space is closed. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : Closed (𝟙 X) := by
  constructor
  intro U hU
  simpa only [Points.map_id, Set.image_id'] using hU

/-- A closed morphism induces a closed map on points for any pair of canonical
topologies. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} [Closed f]
    {τX : TopologicalSpace (Points X)} {τY : TopologicalSpace (Points Y)}
    (hX : IsPointsTopology X τX) (hY : IsPointsTopology Y τY) :
    isClosedMapOnPoints τX τY f :=
  (pointsIsClosedMap_iff f).mp (Closed.isClosedMap (f := f)) τX τY hX hY

/-- A morphism is closed as soon as it induces a closed map on canonical point
spaces. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : pointsIsClosedMap f) : Closed f :=
  ⟨hf⟩

end Closed

/-- A morphism of algebraic spaces is universally closed if every base change
induces a closed map on underlying point spaces. -/
@[mk_iff]
class UniversallyClosed {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- Every base change of `f` induces a closed map on points. -/
  universally_isClosedMap : universally pointsIsClosedMap f

namespace UniversallyClosed

/-- The identity morphism of an algebraic space is universally closed. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} :
    UniversallyClosed (𝟙 X) :=
  by
    constructor
    intro X' Y' i₁ i₂ f' hpb
    letI : IsIso f' := hpb.isIso_fst_of_isIso
    let h : Points X' ≃ₜ Points Y' :=
      { toEquiv :=
          { toFun := Points.map f'
            invFun := Points.map (inv f')
            left_inv := by
              intro x
              rw [← Points.map_comp, IsIso.hom_inv_id, Points.map_id]
            right_inv := by
              intro y
              rw [← Points.map_comp, IsIso.inv_hom_id, Points.map_id] }
        continuous_toFun := Points.continuous_map f'
        continuous_invFun := Points.continuous_map (inv f') }
    exact h.isClosedMap

/-- A universally closed morphism has the `universally pointsIsClosedMap`
morphism property. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    [UniversallyClosed f] : universally pointsIsClosedMap f :=
  UniversallyClosed.universally_isClosedMap

/-- Every base change of a universally closed morphism, expressed by an
`IsPullback` square, is a closed morphism. -/
theorem isClosed_of_isPullback {S : Scheme.{u}} {X Y Z P : AlgebraicSpace S}
    {f : X ⟶ Y} {g : Z ⟶ Y} {pZ : P ⟶ Z} {pX : P ⟶ X}
    [UniversallyClosed f] (h : IsPullback pZ pX g f) : Closed pZ :=
  Closed.of ((UniversallyClosed.spec (f := f)) _ _ _ h)

/-- The base-change projection `pullback.snd f g : Z ×_Y X ⟶ Z` of a universally
closed morphism `f : X ⟶ Y` is closed. -/
theorem pullback_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : UniversallyClosed f) (g : Z ⟶ Y) [HasPullback f g] :
    Closed (pullback.snd f g) :=
  ⟨hf.universally_isClosedMap _ _ _ (IsPullback.of_hasPullback f g).flip⟩

end UniversallyClosed

/-- A universally closed morphism of algebraic spaces is closed. -/
instance instClosed_of_universallyClosed {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [UniversallyClosed f] : Closed f :=
  Closed.of (MorphismProperty.universally_le _ _ (UniversallyClosed.spec (f := f)))

/-- Typeclass form of closedness of the chosen base-change projection of a
universally closed morphism. -/
instance instClosed_pullback_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Z ⟶ Y) [UniversallyClosed f] [HasPullback f g] :
    Closed (pullback.snd f g) :=
  UniversallyClosed.isClosed_of_isPullback (IsPullback.of_hasPullback f g).flip

/-- A morphism of algebraic spaces is universally closed if and only if every
base change, expressed by an `IsPullback` square, is a closed morphism. -/
theorem universallyClosed_iff_isClosed_of_isPullback {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    UniversallyClosed f ↔
      ∀ {Z P : AlgebraicSpace S} {g : Z ⟶ Y} {pZ : P ⟶ Z} {pX : P ⟶ X},
        IsPullback pZ pX g f → Closed pZ :=
  by
    constructor
    · intro hf Z P g pZ pX h
      letI := hf
      exact UniversallyClosed.isClosed_of_isPullback h
    · intro h
      refine ⟨?_⟩
      intro X' Y' i₁ i₂ f' hpb
      exact (h hpb).isClosedMap

/-- Universal closedness is stable under arbitrary base change. -/
instance universallyClosed_isStableUnderBaseChange {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderBaseChange
      (@UniversallyClosed S : MorphismProperty (AlgebraicSpace S)) :=
  by
    constructor
    intro X Y Y' B f g f' g' sq hg
    refine ⟨?_⟩
    intro X' Y' i₁ i₂ f'' hpb
    exact hg.universally_isClosedMap _ _ _ (hpb.paste_vert sq.flip)

namespace UniversallyClosed

/-- Universal closedness passes across a pullback square. -/
theorem of_isPullback {S : Scheme.{u}} {X Y Y' B : AlgebraicSpace S}
    {f : X ⟶ B} {g : Y ⟶ B} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) (hg : UniversallyClosed g) :
    UniversallyClosed g' :=
  ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hg.universally_isClosedMap⟩

end UniversallyClosed

/-- The second projection from a pullback of a universally closed morphism is
universally closed. -/
instance universallyClosed_pullback_snd {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Z ⟶ Y)
    [UniversallyClosed f] [HasPullback f g] :
    UniversallyClosed (pullback.snd f g) :=
  UniversallyClosed.of_isPullback (IsPullback.of_hasPullback f g) inferInstance

end AlgebraicGeometry.AlgebraicSpace
