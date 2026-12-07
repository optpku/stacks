module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.QuotientMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyOpen
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Submersive
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Submersive morphisms of algebraic spaces
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism of algebraic spaces is submersive when its map on points is a
quotient map for canonical point-space topologies. -/
@[mk_iff]
class Submersive {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The map on points induced by `f` is a quotient map for every pair of
  canonical topologies. -/
  isQuotientMap : pointsIsQuotientMap f

namespace Submersive

/-- The identity morphism of an algebraic space is submersive. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : Submersive (𝟙 X) := by
  constructor
  intro τX τY hX hY
  cases isPointsTopology_eq_canonical hX
  cases isPointsTopology_eq_canonical hY
  change @Topology.IsQuotientMap (Points X) (Points X)
    (instTopologicalSpacePoints X) (instTopologicalSpacePoints X) (Points.map (𝟙 X))
  have hmap : Points.map (𝟙 X) = (fun x => x) := funext Points.map_id
  rw [hmap]
  exact Topology.IsQuotientMap.id

/-- A submersive morphism induces a quotient map on points for any pair of
canonical topologies. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} [Submersive f]
    {τX : TopologicalSpace (Points X)} {τY : TopologicalSpace (Points Y)}
    (hX : IsPointsTopology X τX) (hY : IsPointsTopology Y τY) :
    isQuotientMapOnPoints τX τY f :=
  by exact Submersive.isQuotientMap.spec hX hY

/-- A morphism is submersive as soon as it induces a quotient map on canonical
point spaces. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : pointsIsQuotientMap f) : Submersive f :=
  by exact ⟨hf⟩

end Submersive

/-- A morphism of algebraic spaces is universally submersive when every base
change induces a quotient map on points. -/
@[mk_iff]
class UniversallySubmersive {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- Every base change of `f` induces a quotient map on points. -/
  universally_isQuotientMap : universally pointsIsQuotientMap f

namespace UniversallySubmersive

/-- The identity morphism of an algebraic space is universally submersive. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} :
    UniversallySubmersive (𝟙 X) :=
  by
    constructor
    intro X' Y' i₁ i₂ f' h
    haveI : IsIso f' := h.isIso_fst_of_isIso
    exact (by
      intro τX τY hX hY
      cases isPointsTopology_eq_canonical hX
      cases isPointsTopology_eq_canonical hY
      change @Topology.IsQuotientMap (Points X') (Points Y')
        (instTopologicalSpacePoints X') (instTopologicalSpacePoints Y') (Points.map f')
      exact (pointsIsOpenMap_of_isIso f').isQuotientMap
        (Points.continuous_map f') (Surjective.spec f'))

/-- A universally submersive morphism has the `universally pointsIsQuotientMap`
morphism property. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    [UniversallySubmersive f] : universally pointsIsQuotientMap f :=
  by exact UniversallySubmersive.universally_isQuotientMap

/-- Every base change of a universally submersive morphism, expressed by an
`IsPullback` square, is a submersive morphism. -/
theorem isSubmersive_of_isPullback {S : Scheme.{u}} {X Y Z P : AlgebraicSpace S}
    {f : X ⟶ Y} {g : Z ⟶ Y} {pZ : P ⟶ Z} {pX : P ⟶ X}
    [UniversallySubmersive f] (h : IsPullback pZ pX g f) : Submersive pZ :=
  by exact Submersive.of (UniversallySubmersive.spec _ _ _ h)

/-- Universally submersive morphisms of algebraic spaces are stable under
pullback along an arbitrary morphism, expressed by an `IsPullback` square. -/
theorem of_isPullback {S : Scheme.{u}} {X Y Y' B : AlgebraicSpace S}
    {f : X ⟶ B} {g : Y ⟶ B} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) (hg : UniversallySubmersive g) :
    UniversallySubmersive g' :=
  ⟨fun Z P i₁ i₂ q hq =>
    hg.universally_isQuotientMap (i₁ ≫ f') (i₂ ≫ f) q
      (hq.flip.paste_horiz sq).flip⟩

/-- The base-change projection `pullback.snd f g : Z ×_Y X ⟶ Z` of a universally
submersive morphism `f : X ⟶ Y` is universally submersive. -/
theorem pullback_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : UniversallySubmersive f) (g : Z ⟶ Y) [HasPullback f g] :
    UniversallySubmersive (pullback.snd f g) :=
  by
    exact UniversallySubmersive.of_isPullback
      (f := g) (g := f) (f' := pullback.fst f g) (g' := pullback.snd f g)
      (IsPullback.of_hasPullback f g) hf

end UniversallySubmersive

/-- A universally submersive morphism of algebraic spaces is submersive. -/
instance instSubmersive_of_universallySubmersive {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [UniversallySubmersive f] :
    Submersive f :=
  by
    exact Submersive.of
      ((UniversallySubmersive.spec (f := f)) (𝟙 _) (𝟙 _) f
        (IsPullback.of_vert_isIso ⟨by simp⟩))

/-- Pulling back a universally submersive morphism along any morphism for which
the pullback exists gives a universally submersive projection. -/
instance universallySubmersive_pullback_snd {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Z ⟶ Y)
    [UniversallySubmersive f] [HasPullback f g] :
    UniversallySubmersive (pullback.snd f g) :=
  by
    apply UniversallySubmersive.pullback_snd (f := f)
    exact (inferInstance : UniversallySubmersive f)

/-- A submersive morphism of algebraic spaces is surjective. -/
instance instSurjective_of_submersive {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [Submersive f] : Surjective f :=
  Surjective.of ((Submersive.spec (f := f)
    (isPointsTopology_canonical X) (isPointsTopology_canonical Y)).surjective)

/-- A morphism of algebraic spaces is universally submersive if and only if every
base change, expressed by an `IsPullback` square, is a submersive morphism. -/
theorem universallySubmersive_iff_isSubmersive_of_isPullback {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    UniversallySubmersive f ↔
      ∀ {Z P : AlgebraicSpace S} {g : Z ⟶ Y} {pZ : P ⟶ Z} {pX : P ⟶ X},
        IsPullback pZ pX g f → Submersive pZ :=
  by
    constructor
    · intro hf Z P g pZ pX h
      exact Submersive.of (hf.universally_isQuotientMap pX g pZ h)
    · intro h
      refine ⟨?_⟩
      intro Z P g pZ pX hpb
      exact (h hpb).isQuotientMap

set_option backward.isDefEq.respectTransparency false in
/-- Represented submersive scheme base changes make the map on algebraic-space
points a quotient map, by descent along a target atlas. -/
theorem pointsIsQuotientMap_of_submersive_presheaf {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (h : (over (@AlgebraicGeometry.Submersive : MorphismProperty Scheme.{u})).presheaf f) :
    pointsIsQuotientMap f := by
  obtain ⟨U, p, hp, hs⟩ := Y.atlas
  obtain ⟨V, t, a, sq⟩ := h.rep p
  let p' : ofOver U ⟶ Y := p
  let a' : ofOver V ⟶ X := a
  have ht : Topology.IsQuotientMap t.left := (h.property p a t sq).isQuotientMap
  have hc : (Points.map f) ∘ (Points.mapOfOver a') =
      (Points.mapOfOver p') ∘ t.left := by
    funext x
    change Points.map f (Points.map a' (ofOver.pointsEquiv V x)) = _
    rw [← Points.map_comp]
    have hw : a' ≫ f = ofOverMap t ≫ p' := sq.w
    rw [hw, Points.map_comp, ← ofOver.pointsEquiv_naturality]
    rfl
  have hq := ((Points.isOpenQuotientMap_mapOfOver p' hp hs).isQuotientMap).comp ht
  rw [← hc] at hq
  have hcont : Continuous (Points.mapOfOver a') :=
    (Points.continuous_map a').comp
      (ofOver.continuous_pointsEquiv V)
  have hres := Topology.IsQuotientMap.of_comp hcont (Points.continuous_map f) hq
  intro τX τY hX hY
  cases isPointsTopology_eq_canonical hX
  cases isPointsTopology_eq_canonical hY
  exact hres

/-- A quotient map on points of represented algebraic spaces is a submersive
morphism of the underlying schemes. -/
theorem submersive_of_pointsIsQuotientMap_ofOverMap
    {S : Scheme.{u}} {U V : Over S} (t : V ⟶ U)
    (h : pointsIsQuotientMap (ofOverMap t)) : AlgebraicGeometry.Submersive t.left := by
  have hq := h _ _ (isPointsTopology_canonical _) (isPointsTopology_canonical _)
  have hc := (ofOver.pointsHomeomorph U).symm.isQuotientMap.comp
    (hq.comp (ofOver.pointsHomeomorph V).isQuotientMap)
  have heq : (ofOver.pointsHomeomorph U).symm ∘
      (Points.map (ofOverMap t) ∘ (ofOver.pointsHomeomorph V)) = t.left := by
    funext x
    change (ofOver.pointsEquiv U).symm
      (Points.map (ofOverMap t) (ofOver.pointsEquiv V x)) = t.left x
    rw [← ofOver.pointsEquiv_naturality, Equiv.symm_apply_apply]
  rw [heq] at hc
  exact ⟨hc⟩

set_option backward.isDefEq.respectTransparency false in
/-- A representable morphism of algebraic spaces is universally submersive when
tested on represented scheme base changes if and only if every algebraic-space
base change induces a quotient map on canonical point spaces. -/
theorem universallySubmersive_presheaf_iff_universally_pointsIsQuotientMap
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) :
    (over (@AlgebraicGeometry.UniversallySubmersive : MorphismProperty Scheme.{u})).presheaf f ↔
      universally pointsIsQuotientMap f := by
  constructor
  · intro h P Z i₁ i₂ f' sq
    have h' : (over (@AlgebraicGeometry.UniversallySubmersive :
        MorphismProperty Scheme.{u})).presheaf f' :=
      (relative_isStableUnderBaseChange _).of_isPullback (sq.flip.map forgetToPresheaf) h
    apply pointsIsQuotientMap_of_submersive_presheaf
    refine ⟨h'.rep, ?_⟩
    intro U V g a t pb
    have ht : AlgebraicGeometry.UniversallySubmersive t.left := h'.property g a t pb
    exact ⟨MorphismProperty.universally_le _ _ ht.universally⟩
  · intro h
    refine ⟨hf, ?_⟩
    intro U V ξ a t sq
    change AlgebraicGeometry.UniversallySubmersive t.left
    constructor
    intro P Z i₁ i₂ f' hpb
    let P' : Over S := Over.mk (i₁ ≫ V.hom)
    let Z' : Over S := Over.mk (i₂ ≫ U.hom)
    let i₁' : P' ⟶ V := Over.homMk i₁
    let i₂' : Z' ⟶ U := Over.homMk i₂
    let f'' : P' ⟶ Z' := Over.homMk
      (U := Over.mk (i₁ ≫ V.hom)) (V := Over.mk (i₂ ≫ U.hom)) f' (by
        change f' ≫ (i₂ ≫ U.hom) = i₁ ≫ V.hom
        rw [← Category.assoc, hpb.w, Category.assoc, Over.w t])
    have sq' : IsPullback f'' i₁' i₂' t :=
      hpb.of_map (Over.forget S) (by
        apply Over.OverMorphism.ext
        exact hpb.w)
    have sqSpace : IsPullback (C := AlgebraicSpace S)
        (a : ofOver V ⟶ X) (ofOverMap t) f ξ :=
      sq.of_map forgetToPresheaf sq.w
    have hq : pointsIsQuotientMap (ofOverMap f'') :=
      h _ _ _ (((sq'.flip.map (ofOverFunctor S)).paste_horiz sqSpace).flip)
    exact (submersive_of_pointsIsQuotientMap_ofOverMap f'' hq).isQuotientMap

/-- A representable morphism that is universally submersive on represented
scheme base changes is universally a quotient map on points. -/
theorem universally_pointsIsQuotientMap_of_universallySubmersive_presheaf
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f)
    (h : (over (@AlgebraicGeometry.UniversallySubmersive :
      MorphismProperty Scheme.{u})).presheaf f) :
    universally pointsIsQuotientMap f :=
  (universallySubmersive_presheaf_iff_universally_pointsIsQuotientMap hf).mp h

/-- A representable morphism that is universally a quotient map on points is
universally submersive on represented scheme base changes. -/
theorem universallySubmersive_presheaf_of_universally_pointsIsQuotientMap
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) (h : universally pointsIsQuotientMap f) :
    (over (@AlgebraicGeometry.UniversallySubmersive : MorphismProperty Scheme.{u})).presheaf f :=
  (universallySubmersive_presheaf_iff_universally_pointsIsQuotientMap hf).mpr h

end AlgebraicGeometry.AlgebraicSpace
