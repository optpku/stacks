module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversalHomeomorphism

/-!
# Open and universally open morphisms of algebraic spaces

A morphism of algebraic spaces is open when it induces an open map on
underlying point spaces with their canonical topologies, and universally open
when every base change is open.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The map on points induced by `f` is an open map with respect to the given
topologies on the source and target point spaces. -/
def isOpenMapOnPoints {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (τX : TopologicalSpace (Points X)) (τY : TopologicalSpace (Points Y))
    (f : X ⟶ Y) : Prop :=
  @IsOpenMap (Points X) (Points Y) τX τY (Points.map f)

/-- Being an open map on points means open sets in the source point space have
open images in the target. -/
theorem isOpenMapOnPoints_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (τX : TopologicalSpace (Points X)) (τY : TopologicalSpace (Points Y))
    (f : X ⟶ Y) :
    isOpenMapOnPoints τX τY f ↔
      ∀ (U : Set (Points X)),
        @IsOpen (Points X) τX U → @IsOpen (Points Y) τY (Points.map f '' U) :=
  Iff.rfl

/-- The morphism property of inducing an open map on canonical point spaces. -/
def pointsIsOpenMap {S : Scheme.{u}} : MorphismProperty (AlgebraicSpace S) :=
  fun {X Y} f ↦
    @IsOpenMap (Points X) (Points Y)
      (instTopologicalSpacePoints X) (instTopologicalSpacePoints Y) (Points.map f)

/-- The canonical point topology makes every representable étale atlas a quotient map. -/
theorem isPointsTopology_canonical {S : Scheme.{u}} (X : AlgebraicSpace S) :
    IsPointsTopology X (instTopologicalSpacePoints X) := by
  intro U p hp hs
  exact (Points.isOpenQuotientMap_mapOfOver p hp hs).isQuotientMap

/-- A topology characterized by quotient maps from étale atlases is the canonical one. -/
theorem isPointsTopology_eq_canonical {S : Scheme.{u}} {X : AlgebraicSpace S}
    {τ : TopologicalSpace (Points X)} (hτ : IsPointsTopology X τ) :
    τ = instTopologicalSpacePoints X := by
  obtain ⟨U, p, hp, hs⟩ := X.atlas
  exact (hτ U p hp hs).eq_coinduced.trans (Points.eq_coinduced_mapOfOver p hp hs).symm

/-- A morphism induces an open map on points if it does so for every pair of
canonical topologies on the source and target. -/
theorem pointsIsOpenMap_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    pointsIsOpenMap f ↔
      ∀ (τX : TopologicalSpace (Points X)) (τY : TopologicalSpace (Points Y)),
        IsPointsTopology X τX → IsPointsTopology Y τY →
          isOpenMapOnPoints τX τY f :=
  by
    constructor
    · intro hf τX τY hX hY
      rw [isPointsTopology_eq_canonical hX, isPointsTopology_eq_canonical hY]
      exact hf
    · intro hf
      exact hf _ _ (isPointsTopology_canonical X) (isPointsTopology_canonical Y)

/-- An isomorphism of algebraic spaces induces an open map on points. -/
theorem pointsIsOpenMap_of_isIso {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [IsIso f] : pointsIsOpenMap f := by
  let h : Points X ≃ₜ Points Y :=
    { toEquiv :=
        { toFun := Points.map f
          invFun := Points.map (inv f)
          left_inv := by
            intro x
            rw [← Points.map_comp, IsIso.hom_inv_id, Points.map_id]
          right_inv := by
            intro x
            rw [← Points.map_comp, IsIso.inv_hom_id, Points.map_id] }
      continuous_toFun := Points.continuous_map f
      continuous_invFun := Points.continuous_map (inv f) }
  exact h.isOpenMap

/-- A morphism of algebraic spaces is open if the induced map on underlying
point spaces is an open map. -/
@[mk_iff]
class Open {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- The map on points induced by `f` is open in the canonical topologies. -/
  isOpenMap : pointsIsOpenMap f

namespace Open

/-- The identity morphism of an algebraic space is open. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} : Open (𝟙 X) := by
  refine ⟨?_⟩
  change IsOpenMap (Points.map (𝟙 X))
  intro U hU
  simpa using (IsOpenMap.id U hU)

/-- An open morphism induces an open map on points for any pair of canonical
topologies. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} [Open f]
    {τX : TopologicalSpace (Points X)} {τY : TopologicalSpace (Points Y)}
    (hX : IsPointsTopology X τX) (hY : IsPointsTopology Y τY) :
    isOpenMapOnPoints τX τY f :=
  (pointsIsOpenMap_iff f).mp (Open.isOpenMap (f := f)) τX τY hX hY

/-- A morphism is open as soon as it induces an open map on canonical point
spaces. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : pointsIsOpenMap f) : Open f :=
  ⟨hf⟩

end Open

/-- A morphism of algebraic spaces is universally open if every base change
induces an open map on underlying point spaces. -/
@[mk_iff]
class UniversallyOpen {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- Every base change of `f` induces an open map on points. -/
  universally_isOpenMap : universally pointsIsOpenMap f

/-- Universally open morphisms of algebraic spaces are stable under base change. -/
instance universallyOpen_isStableUnderBaseChange {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderBaseChange
      (@UniversallyOpen S : MorphismProperty (AlgebraicSpace S)) := by
  constructor
  intro X Y Y' B f g f' g' sq hg
  exact ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hg.universally_isOpenMap⟩

namespace UniversallyOpen

/-- The identity morphism of an algebraic space is universally open. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} :
    UniversallyOpen (𝟙 X) := by
  constructor
  intro X' Y' i₁ i₂ f' hpb
  letI : IsIso f' := hpb.isIso_fst_of_isIso
  exact pointsIsOpenMap_of_isIso f'

/-- A universally open morphism has the `universally pointsIsOpenMap`
morphism property. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    [UniversallyOpen f] : universally pointsIsOpenMap f :=
  UniversallyOpen.universally_isOpenMap

/-- Every base change of a universally open morphism, expressed by an
`IsPullback` square, is an open morphism. -/
theorem isOpen_of_isPullback {S : Scheme.{u}} {X Y Z P : AlgebraicSpace S}
    {f : X ⟶ Y} {g : Z ⟶ Y} {pZ : P ⟶ Z} {pX : P ⟶ X}
    [UniversallyOpen f] (h : IsPullback pZ pX g f) : Open pZ :=
  Open.of ((UniversallyOpen.spec (f := f)) _ _ _ h)

/-- Universally open morphisms of algebraic spaces are stable under pullback
along an arbitrary morphism, expressed by an `IsPullback` square. -/
theorem of_isPullback {S : Scheme.{u}} {X Y Y' B : AlgebraicSpace S}
    {f : X ⟶ B} {g : Y ⟶ B} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) (hg : UniversallyOpen g) :
    UniversallyOpen g' :=
  ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback sq hg.universally_isOpenMap⟩

/-- The base-change projection `pullback.snd f g : Z ×_Y X ⟶ Z` of a universally
open morphism `f : X ⟶ Y` is universally open. -/
theorem pullback_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : UniversallyOpen f) (g : Z ⟶ Y) [HasPullback f g] :
    UniversallyOpen (pullback.snd f g) :=
  UniversallyOpen.of_isPullback (IsPullback.of_hasPullback f g) hf

end UniversallyOpen

/-- A universally open morphism of algebraic spaces is open. -/
instance instOpen_of_universallyOpen {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [UniversallyOpen f] : Open f :=
  Open.of (MorphismProperty.universally_le _ _ (UniversallyOpen.spec (f := f)))

/-- The base-change projection of a universally open morphism is universally open
whenever the pullback exists. -/
instance universallyOpen_pullback_snd {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Z ⟶ Y)
    [UniversallyOpen f] [HasPullback f g] :
    UniversallyOpen (pullback.snd f g) :=
  UniversallyOpen.pullback_snd inferInstance g

/-- A morphism of algebraic spaces is universally open if and only if every
base change, expressed by an `IsPullback` square, is an open morphism. -/
theorem universallyOpen_iff_isOpen_of_isPullback {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    UniversallyOpen f ↔
      ∀ {Z P : AlgebraicSpace S} {g : Z ⟶ Y} {pZ : P ⟶ Z} {pX : P ⟶ X},
        IsPullback pZ pX g f → Open pZ :=
  by
    constructor
    · intro hf Z P g pZ pX h
      exact UniversallyOpen.isOpen_of_isPullback h
    · intro h
      refine ⟨?_⟩
      intro X' Y' i₁ i₂ f' hpb
      exact (h hpb).isOpenMap

/-- A represented pullback square is also a pullback of algebraic spaces. -/
private theorem universallyOpen_isPullback_of_presheaf
    {S : Scheme.{u}} {P X Y B : AlgebraicSpace S}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ B} {g : Y ⟶ B}
    (sq : IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) a b f g) :
    IsPullback a b f g := by
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk (C := AlgebraicSpace S) sq.w
    (fun c ↦ sq.lift c.fst c.snd c.condition)
    (fun c ↦ sq.lift_fst _ _ _) (fun c ↦ sq.lift_snd _ _ _)
    (fun c m hm₁ hm₂ ↦ sq.hom_ext
      (hm₁.trans (sq.lift_fst _ _ _).symm)
      (hm₂.trans (sq.lift_snd _ _ _).symm)))

/-- The scheme comparison homeomorphisms preserve openness of a morphism. -/
private theorem universallyOpen_pointsIsOpenMap_ofOverMap_iff
    {S : Scheme.{u}} {U V : Over S} (f : U ⟶ V) :
    pointsIsOpenMap (ofOverMap f) ↔ IsOpenMap f.left := by
  have h : Points.map (ofOverMap f) ∘ ofOver.pointsHomeomorph U =
      ofOver.pointsHomeomorph V ∘ f.left := by
    funext x
    exact (ofOver.pointsEquiv_naturality f x).symm
  change IsOpenMap (Points.map (ofOverMap f)) ↔ IsOpenMap f.left
  rw [← (ofOver.pointsHomeomorph U).comp_isOpenMap_iff', h,
    (ofOver.pointsHomeomorph V).comp_isOpenMap_iff]

set_option backward.isDefEq.respectTransparency false in
/-- For representable morphisms of algebraic spaces, universal openness tested on
represented scheme pullbacks agrees with universal openness on point spaces.
-/
theorem universallyOpen_presheaf_iff_universallyOpen
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) :
    (over (@AlgebraicGeometry.UniversallyOpen : MorphismProperty Scheme.{u})).presheaf f ↔
      UniversallyOpen f := by
  constructor
  · intro h
    constructor
    intro P Z i₁ i₂ f' sq
    intro U hU
    rw [Points.isOpen_iff]
    intro V p hp
    obtain ⟨W, b, a, hab⟩ := hf (p ≫ i₂)
    let a' : ofOver W ⟶ X := a
    have outer : IsPullback (ofOverMap b) a' (p ≫ i₂) f :=
      (universallyOpen_isPullback_of_presheaf
        (P := ofOver W) (X := X) (Y := ofOver V) (B := Y) hab).flip
    let l : ofOver W ⟶ P :=
      sq.lift (ofOverMap b ≫ p) a' ((Category.assoc _ _ _).trans outer.w)
    have top : IsPullback (ofOverMap b) l p f' := outer.of_bot' sq
    have hb : AlgebraicGeometry.UniversallyOpen b.left := h.property (p ≫ i₂) a b hab
    have hbOpen : pointsIsOpenMap (ofOverMap b) :=
      (universallyOpen_pointsIsOpenMap_ofOverMap_iff b).mpr b.left.isOpenMap
    have himage : Points.map p ⁻¹' (Points.map f' '' U) =
        Points.map (ofOverMap b) '' (Points.map l ⁻¹' U) := by
      ext v
      constructor
      · rintro ⟨x, hx, hxv⟩
        obtain ⟨w, hwv, hwx⟩ := Points.exists_of_map_eq top v x hxv.symm
        exact ⟨w, by simpa only [Set.mem_preimage, hwx] using hx, hwv⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨Points.map l w, hw, (Points.pullbackComparison_condition top w).symm⟩
    have hopen : IsOpen (Points.map p ⁻¹' (Points.map f' '' U)) := by
      rw [himage]
      exact hbOpen _ ((Points.continuous_map l).isOpen_preimage U hU)
    exact (ofOver.continuous_pointsEquiv V).isOpen_preimage _ hopen
  · intro h
    refine ⟨hf, ?_⟩
    intro V W g a b sq
    have sq' := universallyOpen_isPullback_of_presheaf
      (P := ofOver W) (X := X) (Y := ofOver V) (B := Y) sq
    have hb : UniversallyOpen (ofOverMap b) := UniversallyOpen.of_isPullback sq' h
    constructor
    intro A B i₁ i₂ f' hpb
    let A' : Over S := Over.mk (i₁ ≫ W.hom)
    let B' : Over S := Over.mk (i₂ ≫ V.hom)
    let j₁ : A' ⟶ W := Over.homMk i₁
    let j₂ : B' ⟶ V := Over.homMk i₂
    let b' : A' ⟶ B' := Over.homMk f' (by
      change f' ≫ (i₂ ≫ V.hom) = i₁ ≫ W.hom
      rw [← Category.assoc, hpb.w, Category.assoc, b.w])
    have hs : IsPullback b' j₁ j₂ b :=
      IsPullback.of_map (Over.forget S) (by ext; exact hpb.w) hpb
    have ht := universallyOpen_isPullback_of_presheaf
      (P := ofOver A') (X := ofOver B') (Y := ofOver W) (B := ofOver V) (hs.map yoneda)
    exact (universallyOpen_pointsIsOpenMap_ofOverMap_iff b').mp
      (hb.universally_isOpenMap _ _ _ ht)

/-- A representable morphism satisfying the scheme universal openness
property is universally open as a morphism of algebraic spaces. -/
theorem universallyOpen_of_presheaf
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f)
    (h : (over (@AlgebraicGeometry.UniversallyOpen : MorphismProperty Scheme.{u})).presheaf f) :
    UniversallyOpen f :=
  (universallyOpen_presheaf_iff_universallyOpen hf).mp h

/-- A representable universally open morphism satisfies the scheme universal
openness property. -/
theorem universallyOpen_presheaf_of_universallyOpen
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) (h : UniversallyOpen f) :
    (over (@AlgebraicGeometry.UniversallyOpen : MorphismProperty Scheme.{u})).presheaf f :=
  (universallyOpen_presheaf_iff_universallyOpen hf).mpr h

/-- For representable morphisms, scheme universal openness is equivalent to
openness of every base change represented by an `IsPullback` square. -/
theorem universallyOpen_presheaf_iff_isOpen_of_isPullback
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) :
    (over (@AlgebraicGeometry.UniversallyOpen : MorphismProperty Scheme.{u})).presheaf f ↔
      ∀ {Z P : AlgebraicSpace S} {g : Z ⟶ Y} {pZ : P ⟶ Z} {pX : P ⟶ X},
        IsPullback pZ pX g f → Open pZ := by
  rw [universallyOpen_presheaf_iff_universallyOpen hf]
  exact universallyOpen_iff_isOpen_of_isPullback f

end AlgebraicGeometry.AlgebraicSpace
