module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.FunctorPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Stackification
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification

/-!
# Quotient stacks with small Hom types

The small groupoid-valued functor of points gives a prestack and an fppf quotient stack
in the original universe of categories fibred in groupoids over the base scheme.
-/

@[expose] public section

-- Exposed constructions use private endpoint and functor laws in their proof fields.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Limits Opposite AlgebraicSpace
open scoped Bicategory Pseudofunctor.CoGrothendieck

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.SmallQuotient

/-- The prestack `[U /ₚ R]` associated to a groupoid in algebraic spaces, obtained as the
co-Grothendieck construction of `groupoidPresheaf`. -/
def preQuotient {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    GroupoidsOver S :=
  FiberedCategoryOver.Groupoids.ofFunctor
    (Pseudofunctor.CoGrothendieck.groupoidPresheafProjection G.groupoidPresheaf)

/-- The projection of `[U /ₚ R]` is the co-Grothendieck projection of `groupoidPresheaf`. -/
theorem preQuotient_p {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (preQuotient G).p =
      Pseudofunctor.CoGrothendieck.groupoidPresheafProjection G.groupoidPresheaf :=
  rfl

/-- The selected stackification presentation of `[U /ₚ R]`. -/
def stackificationPresentation {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    AlgebraicGeometry.GroupoidsOver.Stackification.Presentation (preQuotient G).p :=
  AlgebraicGeometry.GroupoidsOver.Stackification.presentation (preQuotient G).p

/-- The comparison of `stackificationPresentation G` is a stackification of `[U /ₚ R]`. -/
theorem stackificationPresentation_spec {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor.IsStackification (Scheme.fppfTopology.over S)
      (stackificationPresentation G).comparison :=
  (stackificationPresentation G).isStackification

/-- The quotient stack `[U / R]` associated to a groupoid in algebraic spaces, obtained by
stackifying `[U /ₚ R]`. -/
@[reducible]
def quotientStack {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    GroupoidsOver S :=
  (stackificationPresentation G).target.toGroupoids

/-- The quotient stack is the target of the selected stackification of `[U /ₚ R]`. -/
theorem quotientStack_spec {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (quotientStack G) = (stackificationPresentation G).target.toGroupoids := rfl

/-- The quotient stack `[U / R]` is a stack in groupoids on the big fppf site of `S`. -/
@[reducible]
def quotientStack_isStack {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    IsStack.InGroupoids (Scheme.fppfTopology.over S) (quotientStack G).p :=
  StackOver.Groupoids.isStack (stackificationPresentation G).target

/-- The stackification comparison `1`-morphism `[U /ₚ R] ⟶ [U / R]`. -/
def stackificationHom {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : (preQuotient G) ⟶ (quotientStack G) :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    (stackificationPresentation G).comparison.toBasedFunctor

/-- `stackificationHom` is a stackification of `[U /ₚ R]`. -/
theorem stackificationHom_isStackification {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    FiberedCategoryOver.Groupoids.Hom.IsStackification
      (Scheme.fppfTopology.over S) (stackificationHom G) := by
  exact (stackificationPresentation G).isStackification

/-- A point of the object space defines an object of the groupoid prestack. -/
private def atlasToPreQuotientObj {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (x : G.U.left.toGroupoids.total) :
    (preQuotient G).total where
  base := x.unop.fst.unop
  fiber := x.unop.snd

/-- Identity arrows have the endpoints prescribed by morphisms of points. -/
private theorem atlasToPreQuotientMap_endpoints {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {x y : G.U.left.toGroupoids.total} (f : x ⟶ y) :
    G.s.left.app (op x.unop.fst.unop)
        (G.e.left.app (op x.unop.fst.unop) x.unop.snd) = x.unop.snd ∧
      G.t.left.app (op x.unop.fst.unop)
        (G.e.left.app (op x.unop.fst.unop) x.unop.snd) =
          (G.groupoidPresheaf.map f.unop.val).obj y.unop.snd := by
  have hs : G.e.left ≫ G.s.left = 𝟙 G.U.left := by
    simpa only [Over.comp_left, Over.id_left] using
      congrArg (fun k : G.U ⟶ G.U => k.left) G.identity_source
  have ht : G.e.left ≫ G.t.left = 𝟙 G.U.left := by
    simpa only [Over.comp_left, Over.id_left] using
      congrArg (fun k : G.U ⟶ G.U => k.left) G.identity_target
  constructor
  · exact congrArg (fun k : G.U.left ⟶ G.U.left => k.app (op x.unop.fst.unop) x.unop.snd) hs
  · change _ = G.U.left.functorOfPoints.map f.unop.val y.unop.snd
    rw [f.unop.property]
    exact congrArg (fun k : G.U.left ⟶ G.U.left => k.app (op x.unop.fst.unop) x.unop.snd) ht

/-- A morphism of points defines a prestack arrow with its base map and an identity arrow. -/
private def atlasToPreQuotientMap {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {x y : G.U.left.toGroupoids.total} (f : x ⟶ y) :
    atlasToPreQuotientObj G x ⟶ atlasToPreQuotientObj G y where
  base := f.unop.val.unop
  fiber := FunctorPointHom.ofArrow
    (G.e.left.app (op x.unop.fst.unop) x.unop.snd)
    (atlasToPreQuotientMap_endpoints G f).1 (atlasToPreQuotientMap_endpoints G f).2

set_option backward.isDefEq.respectTransparency false in
/-- The prestack arrow assigned to an identity of points is an identity. -/
private theorem atlasToPreQuotientMap_id {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (x : G.U.left.toGroupoids.total) :
    atlasToPreQuotientMap G (𝟙 x) = 𝟙 (atlasToPreQuotientObj G x) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply FunctorPointHom.ext
  change _ = FunctorPointHom.arrow
    (((G.groupoidPresheaf ⋙ Grpd.forgetToCat).toPseudofunctor'.mapId
      ⟨op x.unop.fst.unop⟩).inv.toNatTrans.app x.unop.snd)
  simp only [Functor.toPseudofunctor'_mapId, eqToIso.inv, Cat.eqToHom_app]
  have transport {a b : G.functorPoints x.unop.fst.unop} (h : a = b) :
      FunctorPointHom.arrow (eqToHom h) = G.e.left.app (op x.unop.fst.unop) a := by
    cases h
    rfl
  exact (transport _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The prestack arrow assignment preserves composition of morphisms of points. -/
private theorem atlasToPreQuotientMap_comp {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {x y z : G.U.left.toGroupoids.total}
    (f : x ⟶ y) (g : y ⟶ z) :
    atlasToPreQuotientMap G (f ≫ g) =
      atlasToPreQuotientMap G f ≫ atlasToPreQuotientMap G g := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  have transport {T : Over S} {a b : G.functorPoints T} (h : a = b) :
      FunctorPointHom.arrow (eqToHom h) = G.e.left.app (op T) a := by
    cases h
    rfl
  have hf : (atlasToPreQuotientMap G f).fiber = @eqToHom (G.functorPoints x.unop.fst.unop) _ _ _ f.unop.property.symm := by
    apply FunctorPointHom.ext
    exact (transport _).symm
  have hg : (atlasToPreQuotientMap G g).fiber = @eqToHom (G.functorPoints y.unop.fst.unop) _ _ _ g.unop.property.symm := by
    apply FunctorPointHom.ext
    exact (transport _).symm
  change (atlasToPreQuotientMap G (f ≫ g)).fiber =
    (atlasToPreQuotientMap G f).fiber ≫
      (G.groupoidPresheaf.map f.unop.val).map (atlasToPreQuotientMap G g).fiber ≫ _
  rw [hf, hg]
  simp only [eqToHom_map, Functor.toPseudofunctor'_mapComp,
    eqToIso.inv, Cat.eqToHom_app, eqToHom_trans]
  apply FunctorPointHom.ext
  exact (transport _).symm

/-- The point inclusion sends points of the object space to objects of the groupoid prestack. -/
def atlasToPreQuotientFunctor {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.U.left.toGroupoids.total ⥤ (preQuotient G).total where
  obj := atlasToPreQuotientObj G
  map := atlasToPreQuotientMap G
  map_id := atlasToPreQuotientMap_id G
  map_comp := atlasToPreQuotientMap_comp G

/-- The point inclusion preserves the underlying scheme of each point. -/
theorem atlasToPreQuotientFunctor_base {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (x : G.U.left.toGroupoids.total) :
    ((atlasToPreQuotientFunctor G).obj x).base = x.unop.fst.unop := rfl

/-- The point inclusion commutes with projection to schemes over the base. -/
private theorem atlasToPreQuotientFunctor_over {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    atlasToPreQuotientFunctor G ⋙ (preQuotient G).p = G.U.left.toGroupoids.p := rfl

/-- The canonical morphism from the object-space fibration to the groupoid prestack. -/
def atlasToPreQuotient {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : G.U.left.toGroupoids ⟶ preQuotient G :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    (BasedFunctor.ofFunctor (atlasToPreQuotientFunctor G) (atlasToPreQuotientFunctor_over G))

/-- The canonical atlas of the quotient stack is point inclusion followed by stackification. -/
def atlas {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    G.U.left.toGroupoids ⟶ quotientStack G :=
  atlasToPreQuotient G ≫ stackificationHom G

/-- The quotient atlas factors through the groupoid prestack and stackification. -/
theorem atlas_eq {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    atlas G = atlasToPreQuotient G ≫ stackificationHom G := rfl

/-! ## Comparison with the quotient of scheme-valued points

The two prestacks have different Hom universes. The common-source comparison below
uses Yoneda on objects and arrows before applying the heterogeneous stackification API.
-/

/-- Yoneda on the objects of the small prestack; the test scheme is retained. -/
def yonedaPreQuotientObj {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (x : (preQuotient G).total) :
    (Pseudofunctor.CoGrothendieck ((G.points ⋙ Grpd.forgetToCat).toPseudofunctor')) where
  base := x.base
  fiber := yonedaEquiv.symm x.fiber

/-- Yoneda on a prestack arrow retains its base map and applies Yoneda to its arrow section. -/
def yonedaPreQuotientMap {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {x y : (preQuotient G).total} (f : x ⟶ y) :
    yonedaPreQuotientObj G x ⟶ yonedaPreQuotientObj G y where
  base := f.base
  fiber :=
    { arrow := yonedaEquiv.symm f.fiber.arrow
      source := by
        change yonedaEquiv.symm f.fiber.arrow ≫ G.s.left = yonedaEquiv.symm x.fiber
        rw [yonedaEquiv_symm_naturality_right, f.fiber.source]
      target := by
        change yonedaEquiv.symm f.fiber.arrow ≫ G.t.left =
          yoneda.map f.base ≫ yonedaEquiv.symm y.fiber
        rw [yonedaEquiv_symm_naturality_right, f.fiber.target]
        exact (yonedaEquiv_symm_naturality_left f.base _ y.fiber).symm }

set_option backward.isDefEq.respectTransparency false in
/-- Yoneda identifies the transport arrows in the two point groupoids. -/
private theorem yonedaPreQuotient_transport_arrow {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over S} {x y : G.functorPoints T}
    {z : G.spacePoints T} (h : x = y) (h' : yonedaEquiv.symm x = z) :
    yonedaEquiv.symm (FunctorPointHom.arrow (eqToHom h)) =
      SpacePointHom.arrow (@eqToHom (G.spacePoints T) _ _ _ h') := by
  cases h
  cases h'
  exact (yonedaEquiv_symm_naturality_right _ G.e.left _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Yoneda on total prestack arrows preserves identities. -/
theorem yonedaPreQuotientMap_id {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (x : (preQuotient G).total) :
    yonedaPreQuotientMap G (𝟙 x) = 𝟙 (yonedaPreQuotientObj G x) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply SpacePointHom.ext
  change yonedaEquiv.symm (FunctorPointHom.arrow
    (((G.groupoidPresheaf ⋙ Grpd.forgetToCat).toPseudofunctor'.mapId
      ⟨op x.base⟩).inv.toNatTrans.app x.fiber)) =
    SpacePointHom.arrow
      (((G.points ⋙ Grpd.forgetToCat).toPseudofunctor'.mapId
        ⟨op x.base⟩).inv.toNatTrans.app (yonedaPreQuotientObj G x).fiber)
  simp only [Functor.toPseudofunctor'_mapId, eqToIso.inv, Cat.eqToHom_app]
  exact yonedaPreQuotient_transport_arrow G _ _

/-- Composition of point arrows depends only on their underlying arrows. -/
private theorem spacePoint_comp_arrow_congr {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over S}
    {a b c a' b' c' : G.spacePoints T}
    (f : a ⟶ b) (g : b ⟶ c) (f' : a' ⟶ b') (g' : b' ⟶ c')
    (hf : f.arrow = f'.arrow) (hg : g.arrow = g'.arrow) :
    SpacePointHom.arrow (f ≫ g) = SpacePointHom.arrow (f' ≫ g') := by
  have ha : a = a' := f.source.symm.trans
    ((congrArg (fun k => k ≫ G.s.left) hf).trans f'.source)
  have hb : b = b' := f.target.symm.trans
    ((congrArg (fun k => k ≫ G.t.left) hf).trans f'.target)
  have hc : c = c' := g.target.symm.trans
    ((congrArg (fun k => k ≫ G.t.left) hg).trans g'.target)
  cases ha
  cases hb
  cases hc
  have hff : f = f' := SpacePointHom.ext hf
  have hgg : g = g' := SpacePointHom.ext hg
  subst f'
  subst g'
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Yoneda on total prestack arrows preserves composition. -/
theorem yonedaPreQuotientMap_comp {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {x y z : (preQuotient G).total}
    (f : x ⟶ y) (g : y ⟶ z) :
    yonedaPreQuotientMap G (f ≫ g) =
      yonedaPreQuotientMap G f ≫ yonedaPreQuotientMap G g := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply SpacePointHom.ext
  have small_transport {T : Over S} {a b c : G.functorPoints T}
      (k : a ⟶ b) (h : b = c) :
      FunctorPointHom.arrow (k ≫ eqToHom h) = k.arrow := by
    cases h
    exact congrArg FunctorPointHom.arrow (Category.comp_id k)
  have large_transport {T : Over S} {a b c : G.spacePoints T}
      (k : a ⟶ b) (h : b = c) :
      SpacePointHom.arrow (k ≫ eqToHom h) = k.arrow := by
    cases h
    exact congrArg SpacePointHom.arrow (Category.comp_id k)
  change yonedaEquiv.symm (FunctorPointHom.arrow
    (f.fiber ≫ (G.groupoidPresheaf.map f.base.op).map g.fiber ≫ _)) =
    SpacePointHom.arrow
      ((yonedaPreQuotientMap G f).fiber ≫
        (G.points.map f.base.op).map (yonedaPreQuotientMap G g).fiber ≫ _)
  simp only [Functor.toPseudofunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app,
    ← Category.assoc, small_transport, large_transport]
  refine (congrArg SpacePointHom.arrow
    (FunctorPointHom.toSpacePointHom_comp f.fiber
      ((G.groupoidPresheaf.map f.base.op).map g.fiber))).trans ?_
  apply spacePoint_comp_arrow_congr G
  · rfl
  · exact (yonedaEquiv_symm_naturality_left f.base _ g.fiber.arrow).symm

/-- The explicit Yoneda functor between the small and scheme-valued prestacks. -/
def yonedaPreQuotientFunctor {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (preQuotient G).total ⥤ (Pseudofunctor.CoGrothendieck ((G.points ⋙ Grpd.forgetToCat).toPseudofunctor')) where
  obj := yonedaPreQuotientObj G
  map := yonedaPreQuotientMap G
  map_id := yonedaPreQuotientMap_id G
  map_comp := yonedaPreQuotientMap_comp G

/-- Yoneda preserves the projection to test schemes. -/
theorem yonedaPreQuotientFunctor_over {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    yonedaPreQuotientFunctor G ⋙ (Pseudofunctor.CoGrothendieck.groupoidPresheafProjection G.points) =
      (preQuotient G).p := rfl

/-- The cartesian Yoneda comparison, before stackification. -/
def yonedaPreQuotient {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor (preQuotient G).p (Pseudofunctor.CoGrothendieck.groupoidPresheafProjection G.points) :=
  CartesianBasedFunctor.ofTargetInGroupoids
    (BasedFunctor.ofFunctor (yonedaPreQuotientFunctor G) (yonedaPreQuotientFunctor_over G))

/-- The prestack Yoneda comparison is an equivalence over the site. -/
theorem yonedaPreQuotient_isEquivalence {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (yonedaPreQuotient G).toBasedFunctor.IsEquivalence := sorry

/-- The same small prestack maps to the large quotient by Yoneda followed by stackification. -/
def yonedaToFppfQuotient {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor (preQuotient G).p (fppfQuotientStack G).p :=
  (yonedaPreQuotient G).comp (fppfQuotientStackPresentation G).comparison

/-- The Yoneda comparison followed by the large stackification is a stackification
of the small prestack. -/
theorem yonedaToFppfQuotient_isStackification {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor.IsStackification (Scheme.fppfTopology.over S)
      (yonedaToFppfQuotient G) := by
  refine ⟨?_, inferInstance⟩
  letI := yonedaPreQuotient_isEquivalence G
  exact CartesianBasedFunctor.IsLocalEquivalence.comp
    (CartesianBasedFunctor.IsLocalEquivalence.of_isEquivalence
      (Scheme.fppfTopology.over S) (yonedaPreQuotient G))
    (fppfQuotientStackPresentation G).isStackification.isLocalEquivalence

/-- The canonical comparison data from the original-universe quotient to the
scheme-valued-point quotient.

This is the selected universal-property lift supplied by the common
`CartesianBasedFunctor.IsStackification` owner.  In particular, the comparison
functor and its compatibility isomorphism are fields of that lift; this
declaration does not choose a witness from `existsUnique_fppfComparison`. -/
noncomputable def fppfComparisonChoice {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor.IsStackification.ComparisonChoice
      (stackificationPresentation G).comparison
      (yonedaToFppfQuotient G) :=
  CartesianBasedFunctor.IsStackification.comparisonChoice
    (stackificationPresentation G).isStackification
    (yonedaToFppfQuotient_isStackification G)

/-- The canonical cartesian comparison from the small quotient stack to the
large scheme-valued-point quotient stack. -/
noncomputable def fppfComparison {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor (quotientStack G).p (fppfQuotientStack G).p :=
  (fppfComparisonChoice G).comparison

/-- The selected large/small comparison is an equivalence over the fppf site. -/
theorem fppfComparison_isEquivalence {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (fppfComparison G).toBasedFunctor.IsEquivalence :=
  (fppfComparisonChoice G).isEquivalence

/-- The canonical Yoneda-triangle isomorphism for `fppfComparison`. -/
noncomputable def fppfComparison_iso {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (CartesianBasedFunctor.precomp (fppfQuotientStack G).p
        (stackificationPresentation G).comparison).obj (fppfComparison G) ≅
      yonedaToFppfQuotient G :=
  (fppfComparisonChoice G).iso

/-- Large and small quotients are canonically equivalent: the comparison is characterized
by the Yoneda triangle and is unique up to a unique compatible 2-isomorphism.
This proposition exports no selected data from an unproved existence claim. -/
theorem existsUnique_fppfComparison {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ∃ e : CartesianBasedFunctor (quotientStack G).p (fppfQuotientStack G).p,
      e.toBasedFunctor.IsEquivalence ∧
        ∃ α : (CartesianBasedFunctor.precomp (fppfQuotientStack G).p
            (stackificationPresentation G).comparison).obj e ≅ yonedaToFppfQuotient G,
          ∀ (H : CartesianBasedFunctor (quotientStack G).p (fppfQuotientStack G).p)
              (α' : (CartesianBasedFunctor.precomp (fppfQuotientStack G).p
                (stackificationPresentation G).comparison).obj H ≅ yonedaToFppfQuotient G),
            ∃! β : e ≅ H,
              (CartesianBasedFunctor.precomp (fppfQuotientStack G).p
                (stackificationPresentation G).comparison).mapIso β ≪≫ α' = α :=
  CartesianBasedFunctor.IsStackification.comparisonUnique
    (stackificationPresentation G).comparison (yonedaToFppfQuotient G)
    (stackificationPresentation G).isStackification (yonedaToFppfQuotient_isStackification G)


/-! ## Compatibility with the generic quotient of an internal sheaf groupoid

The comparison uses the very same sections and arrow sections. It is not a
second quotient construction.  The canonical comparison data below are read
from the shared stackification universal-property owner; the older
`existsUnique_sheafFppfComparison` proposition remains as the uniqueness API.
-/

section SheafComparison

set_option backward.isDefEq.respectTransparency false

/-- Forgetting representability retains the test scheme and the object section. -/
def sheafPreQuotientObj {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (x : (preQuotient G).total) :
    G.toSheafGroupoid.prestack.total where
  base := x.base
  fiber := x.fiber

/-- The section comparison retains the base morphism and the arrow section. -/
def sheafPreQuotientMap {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {x y : (preQuotient G).total} (f : x ⟶ y) :
    sheafPreQuotientObj G x ⟶ sheafPreQuotientObj G y where
  base := f.base
  fiber := CategoryTheory.SheafGroupoid.PointHom.mk.{u+1, u, u}
    (G := G.toSheafGroupoid) (T := x.base)
    (x := x.fiber) (y := G.U.left.functorOfPoints.map f.base.op y.fiber)
    f.fiber.arrow f.fiber.source f.fiber.target

private theorem sheafPointHom_ext {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over S}
    {x y : G.toSheafGroupoid.spacePoints T} {f g : x ⟶ y}
    (h : f.arrow = g.arrow) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem smallEqToHom_arrow {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over S} {x y : G.functorPoints T} (h : x = y) :
    (eqToHom h : x ⟶ y).arrow = G.e.left.app (op T) x := by
  cases h
  rfl

private theorem sheafEqToHom_arrow {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over S}
    {x y : G.toSheafGroupoid.spacePoints T} (h : x = y) :
    (eqToHom h : x ⟶ y).arrow = G.e.left.app (op T) x := by
  cases h
  rfl

/-- The comparison of section prestacks preserves identity arrows. -/
theorem sheafPreQuotientMap_id {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (x : (preQuotient G).total) :
    sheafPreQuotientMap G (𝟙 x) = 𝟙 (sheafPreQuotientObj G x) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext
    (sheafPreQuotientMap G (𝟙 x)) (𝟙 (sheafPreQuotientObj G x)) rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply sheafPointHom_ext G
  change FunctorPointHom.arrow (G := G) (T := x.base)
      (((G.groupoidPresheaf ⋙ Grpd.forgetToCat).toPseudofunctor'.mapId
        ⟨op x.base⟩).inv.toNatTrans.app x.fiber) =
    CategoryTheory.SheafGroupoid.PointHom.arrow (G := G.toSheafGroupoid) (T := x.base)
      (((G.toSheafGroupoid.points ⋙ Grpd.forgetToCat).toPseudofunctor'.mapId
        ⟨op x.base⟩).inv.toNatTrans.app (sheafPreQuotientObj G x).fiber)
  simp only [Functor.toPseudofunctor'_mapId, eqToIso.inv, Cat.eqToHom_app]
  exact (smallEqToHom_arrow G (T := x.base) _).trans
    (sheafEqToHom_arrow G (T := x.base) _).symm


/-- The comparison of section prestacks preserves composition of arrows. -/
theorem sheafPreQuotientMap_comp {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {x y z : (preQuotient G).total}
    (f : x ⟶ y) (g : y ⟶ z) :
    sheafPreQuotientMap G (f ≫ g) =
      sheafPreQuotientMap G f ≫ sheafPreQuotientMap G g := sorry

/-- The explicit section comparison of the two prestacks. -/
def sheafPreQuotientFunctor {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (preQuotient G).total ⥤ G.toSheafGroupoid.prestack.total where
  obj := sheafPreQuotientObj G
  map := sheafPreQuotientMap G
  map_id := sheafPreQuotientMap_id G
  map_comp := sheafPreQuotientMap_comp G

/-- The section comparison lies strictly over the test scheme. -/
theorem sheafPreQuotientFunctor_over {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    sheafPreQuotientFunctor G ⋙ G.toSheafGroupoid.prestack.p = (preQuotient G).p := rfl

/-- The cartesian section comparison of algebraic-space and internal-sheaf prestacks. -/
def sheafPreQuotient {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor (preQuotient G).p G.toSheafGroupoid.prestack.p :=
  CartesianBasedFunctor.ofTargetInGroupoids
    (BasedFunctor.ofFunctor (sheafPreQuotientFunctor G) (sheafPreQuotientFunctor_over G))

/-- The inverse section comparison retains the same scheme and section. -/
def fromSheafPreQuotientObj {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (x : G.toSheafGroupoid.prestack.total) :
    (preQuotient G).total where
  base := x.base
  fiber := x.fiber

/-- The inverse section comparison retains the same base map and arrow section. -/
def fromSheafPreQuotientMap {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {x y : G.toSheafGroupoid.prestack.total} (f : x ⟶ y) :
    fromSheafPreQuotientObj G x ⟶ fromSheafPreQuotientObj G y where
  base := f.base
  fiber := ⟨f.fiber.arrow, f.fiber.source, f.fiber.target⟩

/-- Retaining the base map and arrow section is injective on sheaf-prestack arrows. -/
theorem fromSheafPreQuotientMap_injective {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (x y : G.toSheafGroupoid.prestack.total) :
    Function.Injective (fromSheafPreQuotientMap G (x := x) (y := y)) := by
  intro f g h
  exact congrArg (sheafPreQuotientMap G) h

/-- The inverse section comparison is injective in the other direction as well. -/
theorem sheafPreQuotientMap_injective {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (x y : (preQuotient G).total) :
    Function.Injective (sheafPreQuotientMap G (x := x) (y := y)) := by
  intro f g h
  exact congrArg (fromSheafPreQuotientMap G) h

/-- The explicit inverse functor on section prestacks. -/
def fromSheafPreQuotientFunctor {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toSheafGroupoid.prestack.total ⥤ (preQuotient G).total where
  obj := fromSheafPreQuotientObj G
  map := fromSheafPreQuotientMap G
  map_id x := by
    apply sheafPreQuotientMap_injective G
    exact (sheafPreQuotientMap_id G (fromSheafPreQuotientObj G x)).symm
  map_comp f g := by
    apply sheafPreQuotientMap_injective G
    exact (sheafPreQuotientMap_comp G
      (fromSheafPreQuotientMap G f) (fromSheafPreQuotientMap G g)).symm

/-- The section comparison is a strict isomorphism over the site. In particular,
its inverse is explicit and is not selected from the equivalence proposition. -/
def sheafPreQuotientStrictIso {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    BasedCategory.StrictIso (BasedCategory.ofFunctor (preQuotient G).p)
      (BasedCategory.ofFunctor G.toSheafGroupoid.prestack.p) where
  functor := sheafPreQuotientFunctor G
  inverse := fromSheafPreQuotientFunctor G
  unit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  counit_eq := Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)
  functor_w := sheafPreQuotientFunctor_over G

/-- The section comparison is an equivalence over the site, with the explicit
inverse on sections. -/
theorem sheafPreQuotient_isEquivalence {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (sheafPreQuotient G).toBasedFunctor.IsEquivalence :=
  ⟨⟨(sheafPreQuotientStrictIso G).toQuasiInverse⟩⟩

/-- The generic internal-sheaf quotient receives the same small section prestack. -/
def toSheafQuotient {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor (preQuotient G).p G.toSheafGroupoid.quotientStack.p :=
  (sheafPreQuotient G).comp G.toSheafGroupoid.quotientStackPresentation.comparison

/-- The generic internal-sheaf quotient stackifies the algebraic-space section prestack. -/
theorem toSheafQuotient_isStackification {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor.IsStackification (Scheme.fppfTopology.over S)
      (toSheafQuotient G) := by
  refine ⟨?_, inferInstance⟩
  letI := sheafPreQuotient_isEquivalence G
  exact CartesianBasedFunctor.IsLocalEquivalence.comp
    (CartesianBasedFunctor.IsLocalEquivalence.of_isEquivalence
      (Scheme.fppfTopology.over S) (sheafPreQuotient G))
    G.toSheafGroupoid.quotientStackPresentation.isStackification.isLocalEquivalence

/-- The canonical comparison data from the small quotient to the generic
internal-sheaf quotient.  This is the direct bridge to the existing
`SheafGroupoid.quotientStack` owner; no second quotient construction is
introduced here. -/
noncomputable def sheafComparisonChoice {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor.IsStackification.ComparisonChoice
      (stackificationPresentation G).comparison
      (toSheafQuotient G) :=
  CartesianBasedFunctor.IsStackification.comparisonChoice
    (stackificationPresentation G).isStackification
    (toSheafQuotient_isStackification G)

/-- The canonical cartesian comparison from the small quotient stack to the
generic quotient of the associated internal sheaf groupoid. -/
noncomputable def sheafComparison {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor (quotientStack G).p
      G.toSheafGroupoid.quotientStack.p :=
  (sheafComparisonChoice G).comparison

/-- The small-to-generic quotient comparison is an equivalence over the fppf site. -/
theorem sheafComparison_isEquivalence {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (sheafComparison G).toBasedFunctor.IsEquivalence :=
  (sheafComparisonChoice G).isEquivalence

/-- The compatibility isomorphism for the small-to-generic quotient comparison. -/
noncomputable def sheafComparison_iso {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (CartesianBasedFunctor.precomp G.toSheafGroupoid.quotientStack.p
        (stackificationPresentation G).comparison).obj (sheafComparison G) ≅
      toSheafQuotient G :=
  (sheafComparisonChoice G).iso

/-- The canonical comparison data from the generic internal-sheaf quotient to
the scheme-valued-point quotient.  It reuses the same stackification owner as
`fppfComparisonChoice`; the two quotient names therefore differ only by their
explicit Hom universe. -/
noncomputable def sheafFppfComparisonChoice {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor.IsStackification.ComparisonChoice
      (toSheafQuotient G)
      (yonedaToFppfQuotient G) :=
  CartesianBasedFunctor.IsStackification.comparisonChoice
    (toSheafQuotient_isStackification G)
    (yonedaToFppfQuotient_isStackification G)

/-- The canonical cartesian comparison from the generic internal-sheaf quotient
to the scheme-valued-point quotient. -/
noncomputable def sheafFppfComparison {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    CartesianBasedFunctor G.toSheafGroupoid.quotientStack.p
      (fppfQuotientStack G).p :=
  (sheafFppfComparisonChoice G).comparison

/-- The generic-to-large quotient comparison is an equivalence over the fppf site. -/
theorem sheafFppfComparison_isEquivalence {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (sheafFppfComparison G).toBasedFunctor.IsEquivalence :=
  (sheafFppfComparisonChoice G).isEquivalence

/-- The compatibility isomorphism for the generic-to-large quotient comparison. -/
noncomputable def sheafFppfComparison_iso {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (CartesianBasedFunctor.precomp (fppfQuotientStack G).p
        (toSheafQuotient G)).obj (sheafFppfComparison G) ≅
      yonedaToFppfQuotient G :=
  (sheafFppfComparisonChoice G).iso

/-- The generic sheaf quotient and the scheme-point quotient have canonically
 equivalent targets. The equivalence respects the specified section/Yoneda
triangle and is unique up to a unique compatible isomorphism. Thus the two
public quotient names are presentations of the same quotient stack.
No functor or inverse is extracted from this existence proposition. -/
theorem existsUnique_sheafFppfComparison {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ∃ e : CartesianBasedFunctor G.toSheafGroupoid.quotientStack.p (fppfQuotientStack G).p,
      e.toBasedFunctor.IsEquivalence ∧
        ∃ α : (CartesianBasedFunctor.precomp (fppfQuotientStack G).p
            (toSheafQuotient G)).obj e ≅ yonedaToFppfQuotient G,
          ∀ (H : CartesianBasedFunctor G.toSheafGroupoid.quotientStack.p
              (fppfQuotientStack G).p)
              (α' : (CartesianBasedFunctor.precomp (fppfQuotientStack G).p
                (toSheafQuotient G)).obj H ≅ yonedaToFppfQuotient G),
            ∃! β : e ≅ H,
              (CartesianBasedFunctor.precomp (fppfQuotientStack G).p
                (toSheafQuotient G)).mapIso β ≪≫ α' = α :=
  CartesianBasedFunctor.IsStackification.comparisonUnique
    (toSheafQuotient G) (yonedaToFppfQuotient G)
    (toSheafQuotient_isStackification G) (yonedaToFppfQuotient_isStackification G)


end SheafComparison

end AlgebraicGeometry.GroupoidAlgebraicSpace.SmallQuotient
