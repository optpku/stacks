module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.CategoryTheory.Sites.SheafGroupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Base change of groupoids in algebraic spaces

Base change along a morphism of algebraic spaces transports groupoid structure through
preservation of pullbacks. The slice-adjunction counit gives the projection morphism over
the original base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The base-changed composition map, transported through the composable-arrow comparison. -/
def baseChangeComposition {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    pullback ((Over.pullback f).map G.s) ((Over.pullback f).map G.t) ⟶
      (Over.pullback f).obj G.R :=
  (PreservesPullback.iso (Over.pullback f) G.s G.t).inv ≫ (Over.pullback f).map G.c

/-- Base-changed composition has the base-changed source of its second arrow. -/
theorem baseChangeCompSource {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    baseChangeComposition f G ≫ (Over.pullback f).map G.s =
      pullback.snd ((Over.pullback f).map G.s) ((Over.pullback f).map G.t) ≫
        (Over.pullback f).map G.s := by
  unfold baseChangeComposition
  rw [Category.assoc, ← (Over.pullback f).map_comp, G.comp_source]
  simp only [Functor.map_comp, PreservesPullback.iso_inv_snd_assoc]

/-- Base-changed composition has the base-changed target of its first arrow. -/
theorem baseChangeCompTarget {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    baseChangeComposition f G ≫ (Over.pullback f).map G.t =
      pullback.fst ((Over.pullback f).map G.s) ((Over.pullback f).map G.t) ≫
        (Over.pullback f).map G.t := by
  unfold baseChangeComposition
  rw [Category.assoc, ← (Over.pullback f).map_comp, G.comp_target]
  simp only [Functor.map_comp, PreservesPullback.iso_inv_fst_assoc]

/-- The base-changed unit has the required source. -/
theorem baseChangeUnitSource {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    (Over.pullback f).map G.e ≫ (Over.pullback f).map G.s =
      𝟙 ((Over.pullback f).obj G.U) := by
  rw [← (Over.pullback f).map_comp, G.identity_source, (Over.pullback f).map_id]

/-- The base-changed unit has the required target. -/
theorem baseChangeUnitTarget {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    (Over.pullback f).map G.e ≫ (Over.pullback f).map G.t =
      𝟙 ((Over.pullback f).obj G.U) := by
  rw [← (Over.pullback f).map_comp, G.identity_target, (Over.pullback f).map_id]

/-- The base-changed inverse exchanges source and target. -/
theorem baseChangeInvSource {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    (Over.pullback f).map G.i ≫ (Over.pullback f).map G.s =
      (Over.pullback f).map G.t := by
  rw [← (Over.pullback f).map_comp, G.inverse_source]

/-- The base-changed inverse exchanges target and source. -/
theorem baseChangeInvTarget {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    (Over.pullback f).map G.i ≫ (Over.pullback f).map G.t =
      (Over.pullback f).map G.s := by
  rw [← (Over.pullback f).map_comp, G.inverse_target]

private theorem baseChangeComposition_transpose {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) {T : Over B'}
    (a b : T ⟶ (Over.pullback f).obj G.R)
    (h : a ≫ (Over.pullback f).map G.s = b ≫ (Over.pullback f).map G.t) :
    ((Over.mapPullbackAdj f).homEquiv T G.R).symm
        (pullback.lift a b h ≫ baseChangeComposition f G) =
      pullback.lift
          (((Over.mapPullbackAdj f).homEquiv T G.R).symm a)
          (((Over.mapPullbackAdj f).homEquiv T G.R).symm b)
          (by rw [← Adjunction.homEquiv_naturality_right_symm,
            ← Adjunction.homEquiv_naturality_right_symm, h]) ≫ G.c := by
  rw [baseChangeComposition, ← Category.assoc,
    Adjunction.homEquiv_naturality_right_symm]
  congr 1
  apply pullback.hom_ext
  · rw [← Adjunction.homEquiv_naturality_right_symm, Category.assoc,
      PreservesPullback.iso_inv_fst, pullback.lift_fst, pullback.lift_fst]
  · rw [← Adjunction.homEquiv_naturality_right_symm, Category.assoc,
      PreservesPullback.iso_inv_snd, pullback.lift_snd, pullback.lift_snd]

/-- Base-changed composition is associative on every object of points. -/
theorem baseChangeAssociativity {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    ∀ {T : Over B'} (a b d : T ⟶ (Over.pullback f).obj G.R)
      (h_ab : a ≫ (Over.pullback f).map G.s = b ≫ (Over.pullback f).map G.t)
      (h_bd : b ≫ (Over.pullback f).map G.s = d ≫ (Over.pullback f).map G.t)
      (h_ab_d : (pullback.lift a b h_ab ≫ baseChangeComposition f G) ≫
        (Over.pullback f).map G.s = d ≫ (Over.pullback f).map G.t)
      (h_a_bd : a ≫ (Over.pullback f).map G.s =
        (pullback.lift b d h_bd ≫ baseChangeComposition f G) ≫
          (Over.pullback f).map G.t),
      pullback.lift (pullback.lift a b h_ab ≫ baseChangeComposition f G) d h_ab_d ≫
          baseChangeComposition f G =
        pullback.lift a (pullback.lift b d h_bd ≫ baseChangeComposition f G) h_a_bd ≫
          baseChangeComposition f G := by
  intro T a b d h_ab h_bd h_ab_d h_a_bd
  apply ((Over.mapPullbackAdj f).homEquiv T G.R).symm.injective
  simp only [baseChangeComposition_transpose]
  exact G.associativity _ _ _ _ _ _ _

/-- Base-changed composition has the right identity law on every object of points. -/
theorem baseChangeRightIdentity {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    ∀ {T : Over B'} (a : T ⟶ (Over.pullback f).obj G.R)
      (h : a ≫ (Over.pullback f).map G.s =
        ((a ≫ (Over.pullback f).map G.s) ≫ (Over.pullback f).map G.e) ≫
          (Over.pullback f).map G.t),
      pullback.lift a ((a ≫ (Over.pullback f).map G.s) ≫ (Over.pullback f).map G.e) h ≫
        baseChangeComposition f G = a := by
  intro T a h
  apply ((Over.mapPullbackAdj f).homEquiv T G.R).symm.injective
  simp only [baseChangeComposition_transpose, Adjunction.homEquiv_naturality_right_symm]
  exact G.right_identity _ _

/-- Base-changed composition has the left identity law on every object of points. -/
theorem baseChangeLeftIdentity {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    ∀ {T : Over B'} (a : T ⟶ (Over.pullback f).obj G.R)
      (h : ((a ≫ (Over.pullback f).map G.t) ≫ (Over.pullback f).map G.e) ≫
          (Over.pullback f).map G.s = a ≫ (Over.pullback f).map G.t),
      pullback.lift ((a ≫ (Over.pullback f).map G.t) ≫ (Over.pullback f).map G.e) a h ≫
        baseChangeComposition f G = a := by
  intro T a h
  apply ((Over.mapPullbackAdj f).homEquiv T G.R).symm.injective
  simp only [baseChangeComposition_transpose, Adjunction.homEquiv_naturality_right_symm]
  exact G.left_identity _ _

/-- An arrow followed by its base-changed inverse composes to the identity at its target. -/
theorem baseChangeInverseComp {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    ∀ {T : Over B'} (a : T ⟶ (Over.pullback f).obj G.R)
      (h : a ≫ (Over.pullback f).map G.s =
        (a ≫ (Over.pullback f).map G.i) ≫ (Over.pullback f).map G.t),
      pullback.lift a (a ≫ (Over.pullback f).map G.i) h ≫ baseChangeComposition f G =
        (a ≫ (Over.pullback f).map G.t) ≫ (Over.pullback f).map G.e := by
  intro T a h
  apply ((Over.mapPullbackAdj f).homEquiv T G.R).symm.injective
  simp only [baseChangeComposition_transpose, Adjunction.homEquiv_naturality_right_symm]
  exact G.inverse_comp _ _

/-- An inverse followed by its base-changed arrow composes to the identity at its source. -/
theorem baseChangeCompInverse {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    ∀ {T : Over B'} (a : T ⟶ (Over.pullback f).obj G.R)
      (h : (a ≫ (Over.pullback f).map G.i) ≫ (Over.pullback f).map G.s =
        a ≫ (Over.pullback f).map G.t),
      pullback.lift (a ≫ (Over.pullback f).map G.i) a h ≫ baseChangeComposition f G =
        (a ≫ (Over.pullback f).map G.s) ≫ (Over.pullback f).map G.e := by
  intro T a h
  apply ((Over.mapPullbackAdj f).homEquiv T G.R).symm.injective
  simp only [baseChangeComposition_transpose, Adjunction.homEquiv_naturality_right_symm]
  exact G.comp_inverse _ _

/-- Base change of a groupoid in algebraic spaces along a morphism of bases. -/
def baseChange {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B) : GroupoidAlgebraicSpace B' where
  U := (Over.pullback f).obj G.U
  R := (Over.pullback f).obj G.R
  s := (Over.pullback f).map G.s
  t := (Over.pullback f).map G.t
  e := (Over.pullback f).map G.e
  i := (Over.pullback f).map G.i
  c := baseChangeComposition f G
  comp_source := baseChangeCompSource f G
  comp_target := baseChangeCompTarget f G
  identity_source := baseChangeUnitSource f G
  identity_target := baseChangeUnitTarget f G
  inverse_source := baseChangeInvSource f G
  inverse_target := baseChangeInvTarget f G
  associativity := baseChangeAssociativity f G
  right_identity := baseChangeRightIdentity f G
  left_identity := baseChangeLeftIdentity f G
  inverse_comp := baseChangeInverseComp f G
  comp_inverse := baseChangeCompInverse f G

/-- The object space of a base-changed groupoid is the slice pullback of the original object
space. -/
theorem baseChange_U {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B) :
    (baseChange f G).U = (Over.pullback f).obj G.U := by
  rfl

/-- The arrow space of a base-changed groupoid is the slice pullback of the original arrow
space. -/
theorem baseChange_R {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B) :
    (baseChange f G).R = (Over.pullback f).obj G.R := by
  rfl

/-- The source map of a base-changed groupoid is the base-changed source map. -/
theorem baseChange_s {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B) :
    (baseChange f G).s = (Over.pullback f).map G.s := by
  rfl

/-- The target map of a base-changed groupoid is the base-changed target map. -/
theorem baseChange_t {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B) :
    (baseChange f G).t = (Over.pullback f).map G.t := by
  rfl

/-- The composition of a base-changed groupoid is transported by the composable-arrow
comparison. -/
theorem baseChange_c {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B) :
    (baseChange f G).c = baseChangeComposition f G := by
  rfl

/-- The unit of a base-changed groupoid is the base-changed unit. -/
theorem baseChange_e {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B) :
    (baseChange f G).e = (Over.pullback f).map G.e := by
  rfl

/-- The inverse of a base-changed groupoid is the base-changed inverse. -/
theorem baseChange_i {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B) :
    (baseChange f G).i = (Over.pullback f).map G.i := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The underlying comparison map lies over the ambient base. -/
theorem changeBaseComposable_condition {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    ((PreservesPullback.iso (Over.forget B)
        ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
      (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
      ((Over.map f).obj (pullback G.s G.t)).hom =
        (pullback ((Over.map f).map G.s) ((Over.map f).map G.t)).hom := by
  let e := PreservesPullback.iso (Over.forget B)
    ((Over.map f).map G.s) ((Over.map f).map G.t)
  let e' := PreservesPullback.iso (Over.forget B') G.s G.t
  have hfst : (e.hom ≫ e'.inv) ≫ (pullback.fst G.s G.t).left =
      (pullback.fst ((Over.map f).map G.s) ((Over.map f).map G.t)).left := by
    change (e.hom ≫ e'.inv) ≫ (Over.forget B').map (pullback.fst G.s G.t) = _
    dsimp only [e, e']
    erw [Category.assoc, PreservesPullback.iso_inv_fst]
    exact PreservesPullback.iso_hom_fst (Over.forget B) _ _
  change (e.hom ≫ e'.inv) ≫ (pullback G.s G.t).hom ≫ f = _
  calc
    _ = ((e.hom ≫ e'.inv) ≫ (pullback.fst G.s G.t).left) ≫ G.R.hom ≫ f := by
      rw [← Over.w (pullback.fst G.s G.t)]
      simp only [Category.assoc]
    _ = (pullback.fst ((Over.map f).map G.s) ((Over.map f).map G.t)).left ≫
        G.R.hom ≫ f := by rw [hfst]
    _ = _ := Over.w (pullback.fst ((Over.map f).map G.s) ((Over.map f).map G.t))

/-- The canonical comparison from composable arrows after changing the ambient base to the
ambient-base image of the original composable-arrow object. -/
def changeBaseComposable {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    pullback ((Over.map f).map G.s) ((Over.map f).map G.t) ⟶
      (Over.map f).obj (pullback G.s G.t) :=
  Over.homMk
    ((PreservesPullback.iso (Over.forget B)
        ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
      (PreservesPullback.iso (Over.forget B') G.s G.t).inv)
    (changeBaseComposable_condition f G)

set_option backward.isDefEq.respectTransparency false in
private theorem changeBaseComposable_fst {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    changeBaseComposable f G ≫ (Over.map f).map (pullback.fst G.s G.t) =
      pullback.fst ((Over.map f).map G.s) ((Over.map f).map G.t) := by
  ext1
  change ((PreservesPullback.iso (Over.forget B)
      ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
    (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
      (Over.forget B').map (pullback.fst G.s G.t) = _
  erw [Category.assoc, PreservesPullback.iso_inv_fst (Over.forget B') G.s G.t,
    PreservesPullback.iso_hom_fst (Over.forget B)
      ((Over.map f).map G.s) ((Over.map f).map G.t)]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem changeBaseComposable_snd {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    changeBaseComposable f G ≫ (Over.map f).map (pullback.snd G.s G.t) =
      pullback.snd ((Over.map f).map G.s) ((Over.map f).map G.t) := by
  ext1
  change ((PreservesPullback.iso (Over.forget B)
      ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
    (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
      (Over.forget B').map (pullback.snd G.s G.t) = _
  erw [Category.assoc, PreservesPullback.iso_inv_snd (Over.forget B') G.s G.t,
    PreservesPullback.iso_hom_snd (Over.forget B)
      ((Over.map f).map G.s) ((Over.map f).map G.t)]
  rfl

/-- Composition after changing the ambient base has the required source. -/
theorem changeBaseCompSource {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    (changeBaseComposable f G ≫ (Over.map f).map G.c) ≫ (Over.map f).map G.s =
      pullback.snd ((Over.map f).map G.s) ((Over.map f).map G.t) ≫
        (Over.map f).map G.s := by
  apply Over.OverMorphism.ext
  dsimp [changeBaseComposable]
  change
    (((PreservesPullback.iso (Over.forget B)
        ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
      (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫ G.c.left ≫ G.s.left =
      (pullback.snd ((Over.map f).map G.s) ((Over.map f).map G.t)).left ≫ G.s.left)
  have hcomp : G.c.left ≫ G.s.left =
      (pullback.snd G.s G.t).left ≫ G.s.left :=
    congrArg (fun k => k.left) G.comp_source
  have hsnd :
      ((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
        (Over.forget B').map (pullback.snd G.s G.t) =
      (Over.forget B).map
        (pullback.snd ((Over.map f).map G.s) ((Over.map f).map G.t)) := by
    erw [Category.assoc, PreservesPullback.iso_inv_snd]
    exact PreservesPullback.iso_hom_snd (Over.forget B)
      ((Over.map f).map G.s) ((Over.map f).map G.t)
  have hsnd_left :
      ((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
        (pullback.snd G.s G.t).left =
      (pullback.snd ((Over.map f).map G.s) ((Over.map f).map G.t)).left := by
    change
      ((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
        (Over.forget B').map (pullback.snd G.s G.t) =
      (Over.forget B).map
        (pullback.snd ((Over.map f).map G.s) ((Over.map f).map G.t))
    exact hsnd
  have hcomp_assoc :
      (((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫ G.c.left) ≫ G.s.left =
        ((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
          ((pullback.snd G.s G.t).left ≫ G.s.left) := by
    rw [Category.assoc]
    congr 1
  calc
    _ = ((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
          ((pullback.snd G.s G.t).left ≫ G.s.left) := hcomp_assoc
    _ = _ := by
      change
        (((PreservesPullback.iso (Over.forget B)
            ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
          (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
            (pullback.snd G.s G.t).left) ≫ G.s.left =
          (pullback.snd ((Over.map f).map G.s) ((Over.map f).map G.t)).left ≫
            G.s.left
      rw [hsnd_left]
      rfl

/-- Composition after changing the ambient base has the required target. -/
theorem changeBaseCompTarget {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    (changeBaseComposable f G ≫ (Over.map f).map G.c) ≫ (Over.map f).map G.t =
      pullback.fst ((Over.map f).map G.s) ((Over.map f).map G.t) ≫
        (Over.map f).map G.t := by
  apply Over.OverMorphism.ext
  dsimp [changeBaseComposable]
  change
    (((PreservesPullback.iso (Over.forget B)
        ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
      (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫ G.c.left ≫ G.t.left =
      (pullback.fst ((Over.map f).map G.s) ((Over.map f).map G.t)).left ≫ G.t.left)
  have hcomp : G.c.left ≫ G.t.left =
      (pullback.fst G.s G.t).left ≫ G.t.left :=
    congrArg (fun k => k.left) G.comp_target
  have hfst :
      ((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
        (Over.forget B').map (pullback.fst G.s G.t) =
      (Over.forget B).map
        (pullback.fst ((Over.map f).map G.s) ((Over.map f).map G.t)) := by
    erw [Category.assoc, PreservesPullback.iso_inv_fst]
    exact PreservesPullback.iso_hom_fst (Over.forget B)
      ((Over.map f).map G.s) ((Over.map f).map G.t)
  have hfst_left :
      ((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
        (pullback.fst G.s G.t).left =
      (pullback.fst ((Over.map f).map G.s) ((Over.map f).map G.t)).left := by
    change
      ((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
        (Over.forget B').map (pullback.fst G.s G.t) =
      (Over.forget B).map
        (pullback.fst ((Over.map f).map G.s) ((Over.map f).map G.t))
    exact hfst
  have hcomp_assoc :
      (((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫ G.c.left) ≫ G.t.left =
        ((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
          ((pullback.fst G.s G.t).left ≫ G.t.left) := by
    rw [Category.assoc]
    congr 1
  calc
    _ = ((PreservesPullback.iso (Over.forget B)
          ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
        (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
          ((pullback.fst G.s G.t).left ≫ G.t.left) := hcomp_assoc
    _ = _ := by
      change
        (((PreservesPullback.iso (Over.forget B)
            ((Over.map f).map G.s) ((Over.map f).map G.t)).hom ≫
          (PreservesPullback.iso (Over.forget B') G.s G.t).inv) ≫
            (pullback.fst G.s G.t).left) ≫ G.t.left =
          (pullback.fst ((Over.map f).map G.s) ((Over.map f).map G.t)).left ≫
            G.t.left
      rw [hfst_left]
      rfl

/-- The unit retains its source after changing the ambient base. -/
theorem changeBaseUnitSource {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    (Over.map f).map G.e ≫ (Over.map f).map G.s = 𝟙 ((Over.map f).obj G.U) := by
  rw [← (Over.map f).map_comp, G.identity_source, (Over.map f).map_id]

/-- The unit retains its target after changing the ambient base. -/
theorem changeBaseUnitTarget {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    (Over.map f).map G.e ≫ (Over.map f).map G.t = 𝟙 ((Over.map f).obj G.U) := by
  rw [← (Over.map f).map_comp, G.identity_target, (Over.map f).map_id]

/-- Inversion exchanges source and target after changing the ambient base. -/
theorem changeBaseInvSource {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    (Over.map f).map G.i ≫ (Over.map f).map G.s = (Over.map f).map G.t := by
  rw [← (Over.map f).map_comp, G.inverse_source]

/-- Inversion exchanges target and source after changing the ambient base. -/
theorem changeBaseInvTarget {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    (Over.map f).map G.i ≫ (Over.map f).map G.t = (Over.map f).map G.s := by
  rw [← (Over.map f).map_comp, G.inverse_target]

private theorem changeBaseComposition_left {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') {T : Over B}
    (g : T.left ⟶ B') (a b : T ⟶ (Over.map f).obj G.R)
    (a' b' : Over.mk g ⟶ G.R)
    (h : a ≫ (Over.map f).map G.s = b ≫ (Over.map f).map G.t)
    (h' : a' ≫ G.s = b' ≫ G.t) (ha : a.left = a'.left) (hb : b.left = b'.left) :
    (pullback.lift a b h ≫ (changeBaseComposable f G ≫ (Over.map f).map G.c)).left =
      (pullback.lift a' b' h' ≫ G.c).left := by
  change (pullback.lift a b h ≫ changeBaseComposable f G).left ≫ G.c.left =
    (pullback.lift a' b' h').left ≫ G.c.left
  congr 1
  apply PullbackCone.IsLimit.hom_ext
    (isLimitOfHasPullbackOfPreservesLimit (Over.forget B') G.s G.t)
  · change ((pullback.lift a b h ≫ changeBaseComposable f G) ≫
        (Over.map f).map (pullback.fst G.s G.t)).left =
      (pullback.lift a' b' h' ≫ pullback.fst G.s G.t).left
    rw [Category.assoc, changeBaseComposable_fst, pullback.lift_fst,
      pullback.lift_fst, ha]
  · change ((pullback.lift a b h ≫ changeBaseComposable f G) ≫
        (Over.map f).map (pullback.snd G.s G.t)).left =
      (pullback.lift a' b' h' ≫ pullback.snd G.s G.t).left
    rw [Category.assoc, changeBaseComposable_snd, pullback.lift_snd,
      pullback.lift_snd, hb]

private theorem changeBasePoint_base {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') {T : Over B}
    (a b : T ⟶ (Over.map f).obj G.R)
    (h : a ≫ (Over.map f).map G.s = b ≫ (Over.map f).map G.t) :
    b.left ≫ G.R.hom = a.left ≫ G.R.hom := by
  calc
    b.left ≫ G.R.hom = (b.left ≫ G.t.left) ≫ G.U.hom := by simp
    _ = (a.left ≫ G.s.left) ≫ G.U.hom := by
      rw [show a.left ≫ G.s.left = b.left ≫ G.t.left from
        congrArg (fun k ↦ k.left) h]
    _ = a.left ≫ G.R.hom := by simp

/-- Composition remains associative after changing the ambient base. -/
theorem changeBaseAssociativity {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    ∀ {T : Over B} (a b d : T ⟶ (Over.map f).obj G.R)
      (h_ab : a ≫ (Over.map f).map G.s = b ≫ (Over.map f).map G.t)
      (h_bd : b ≫ (Over.map f).map G.s = d ≫ (Over.map f).map G.t)
      (h_ab_d :
        (pullback.lift a b h_ab ≫ (changeBaseComposable f G ≫ (Over.map f).map G.c)) ≫
          (Over.map f).map G.s = d ≫ (Over.map f).map G.t)
      (h_a_bd : a ≫ (Over.map f).map G.s =
        (pullback.lift b d h_bd ≫ (changeBaseComposable f G ≫ (Over.map f).map G.c)) ≫
          (Over.map f).map G.t),
      pullback.lift
          (pullback.lift a b h_ab ≫ (changeBaseComposable f G ≫ (Over.map f).map G.c))
          d h_ab_d ≫ (changeBaseComposable f G ≫ (Over.map f).map G.c) =
        pullback.lift a
          (pullback.lift b d h_bd ≫ (changeBaseComposable f G ≫ (Over.map f).map G.c))
          h_a_bd ≫ (changeBaseComposable f G ≫ (Over.map f).map G.c) := by
  intro T a b d h_ab h_bd h_ab_d h_a_bd
  let g := a.left ≫ G.R.hom
  let a' : Over.mk g ⟶ G.R := Over.homMk a.left rfl
  let b' : Over.mk g ⟶ G.R :=
    Over.homMk b.left (changeBasePoint_base f G a b h_ab)
  let d' : Over.mk g ⟶ G.R := Over.homMk d.left
    ((changeBasePoint_base f G b d h_bd).trans (changeBasePoint_base f G a b h_ab))
  have h_ab' : a' ≫ G.s = b' ≫ G.t := by
    ext1
    exact congrArg (fun k ↦ k.left) h_ab
  have h_bd' : b' ≫ G.s = d' ≫ G.t := by
    ext1
    exact congrArg (fun k ↦ k.left) h_bd
  have h_ab_d' : (pullback.lift a' b' h_ab' ≫ G.c) ≫ G.s = d' ≫ G.t := by
    simpa only [Category.assoc, G.comp_source, pullback.lift_snd_assoc] using h_bd'
  have h_a_bd' : a' ≫ G.s = (pullback.lift b' d' h_bd' ≫ G.c) ≫ G.t := by
    simpa only [Category.assoc, G.comp_target, pullback.lift_fst_assoc] using h_ab'
  have hc_ab := changeBaseComposition_left f G g a b a' b' h_ab h_ab' rfl rfl
  have hc_bd := changeBaseComposition_left f G g b d b' d' h_bd h_bd' rfl rfl
  ext1
  exact (changeBaseComposition_left f G g _ _ _ _ h_ab_d h_ab_d' hc_ab rfl).trans
    ((congrArg (fun k ↦ k.left)
      (G.associativity a' b' d' h_ab' h_bd' h_ab_d' h_a_bd')).trans
      (changeBaseComposition_left f G g a
        (pullback.lift b d h_bd ≫ (changeBaseComposable f G ≫ (Over.map f).map G.c))
        a' (pullback.lift b' d' h_bd' ≫ G.c) h_a_bd h_a_bd' rfl hc_bd).symm)

/-- Composition retains the right identity law after changing the ambient base. -/
theorem changeBaseRightIdentity {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    ∀ {T : Over B} (a : T ⟶ (Over.map f).obj G.R)
      (h : a ≫ (Over.map f).map G.s =
        ((a ≫ (Over.map f).map G.s) ≫ (Over.map f).map G.e) ≫ (Over.map f).map G.t),
      pullback.lift a ((a ≫ (Over.map f).map G.s) ≫ (Over.map f).map G.e) h ≫
          (changeBaseComposable f G ≫ (Over.map f).map G.c) = a := by
  intro T a h
  let a' : Over.mk (a.left ≫ G.R.hom) ⟶ G.R := Over.homMk a.left rfl
  have h' : a' ≫ G.s = ((a' ≫ G.s) ≫ G.e) ≫ G.t := by simp [Category.assoc, G.identity_target]
  ext1
  rw [changeBaseComposition_left f G (a.left ≫ G.R.hom)
    a ((a ≫ (Over.map f).map G.s) ≫ (Over.map f).map G.e) a'
    ((a' ≫ G.s) ≫ G.e) h h' rfl rfl]
  exact congrArg (fun k ↦ k.left) (G.right_identity a' h')

/-- Composition retains the left identity law after changing the ambient base. -/
theorem changeBaseLeftIdentity {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    ∀ {T : Over B} (a : T ⟶ (Over.map f).obj G.R)
      (h : ((a ≫ (Over.map f).map G.t) ≫ (Over.map f).map G.e) ≫
          (Over.map f).map G.s = a ≫ (Over.map f).map G.t),
      pullback.lift ((a ≫ (Over.map f).map G.t) ≫ (Over.map f).map G.e) a h ≫
          (changeBaseComposable f G ≫ (Over.map f).map G.c) = a := by
  intro T a h
  let a' : Over.mk (a.left ≫ G.R.hom) ⟶ G.R := Over.homMk a.left rfl
  have h' : ((a' ≫ G.t) ≫ G.e) ≫ G.s = a' ≫ G.t := by simp [Category.assoc, G.identity_source]
  ext1
  rw [changeBaseComposition_left f G (a.left ≫ G.R.hom)
    ((a ≫ (Over.map f).map G.t) ≫ (Over.map f).map G.e) a
    ((a' ≫ G.t) ≫ G.e) a' h h' rfl rfl]
  exact congrArg (fun k ↦ k.left) (G.left_identity a' h')

/-- An arrow followed by its inverse retains the identity law after changing the ambient
base. -/
theorem changeBaseInverseComp {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    ∀ {T : Over B} (a : T ⟶ (Over.map f).obj G.R)
      (h : a ≫ (Over.map f).map G.s =
        (a ≫ (Over.map f).map G.i) ≫ (Over.map f).map G.t),
      pullback.lift a (a ≫ (Over.map f).map G.i) h ≫
          (changeBaseComposable f G ≫ (Over.map f).map G.c) =
        (a ≫ (Over.map f).map G.t) ≫ (Over.map f).map G.e := by
  intro T a h
  let a' : Over.mk (a.left ≫ G.R.hom) ⟶ G.R := Over.homMk a.left rfl
  have h' : a' ≫ G.s = (a' ≫ G.i) ≫ G.t := by simp [Category.assoc, G.inverse_target]
  ext1
  rw [changeBaseComposition_left f G (a.left ≫ G.R.hom)
    a (a ≫ (Over.map f).map G.i) a' (a' ≫ G.i) h h' rfl rfl]
  exact congrArg (fun k ↦ k.left) (G.inverse_comp a' h')

/-- An inverse followed by its arrow retains the identity law after changing the ambient
base. -/
theorem changeBaseCompInverse {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B') :
    ∀ {T : Over B} (a : T ⟶ (Over.map f).obj G.R)
      (h : (a ≫ (Over.map f).map G.i) ≫ (Over.map f).map G.s =
        a ≫ (Over.map f).map G.t),
      pullback.lift (a ≫ (Over.map f).map G.i) a h ≫
          (changeBaseComposable f G ≫ (Over.map f).map G.c) =
        (a ≫ (Over.map f).map G.s) ≫ (Over.map f).map G.e := by
  intro T a h
  let a' : Over.mk (a.left ≫ G.R.hom) ⟶ G.R := Over.homMk a.left rfl
  have h' : (a' ≫ G.i) ≫ G.s = a' ≫ G.t := by simp [Category.assoc, G.inverse_source]
  ext1
  rw [changeBaseComposition_left f G (a.left ≫ G.R.hom)
    (a ≫ (Over.map f).map G.i) a (a' ≫ G.i) a' h h' rfl rfl]
  exact congrArg (fun k ↦ k.left) (G.comp_inverse a' h')

/-- Regard a groupoid in algebraic spaces over `B'` as a groupoid over `B` along
`f : B' ⟶ B`. -/
def changeBase {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B') : GroupoidAlgebraicSpace B where
  U := (Over.map f).obj G.U
  R := (Over.map f).obj G.R
  s := (Over.map f).map G.s
  t := (Over.map f).map G.t
  e := (Over.map f).map G.e
  i := (Over.map f).map G.i
  c := changeBaseComposable f G ≫ (Over.map f).map G.c
  comp_source := changeBaseCompSource f G
  comp_target := changeBaseCompTarget f G
  identity_source := changeBaseUnitSource f G
  identity_target := changeBaseUnitTarget f G
  inverse_source := changeBaseInvSource f G
  inverse_target := changeBaseInvTarget f G
  associativity := changeBaseAssociativity f G
  right_identity := changeBaseRightIdentity f G
  left_identity := changeBaseLeftIdentity f G
  inverse_comp := changeBaseInverseComp f G
  comp_inverse := changeBaseCompInverse f G

/-- The object space of a groupoid regarded over a larger base is the mapped object space. -/
theorem changeBase_U {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B') :
    (changeBase f G).U = (Over.map f).obj G.U := by
  rfl

/-- The arrow space of a groupoid regarded over a larger base is the mapped arrow space. -/
theorem changeBase_R {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B') :
    (changeBase f G).R = (Over.map f).obj G.R := by
  rfl

/-- The source map of a groupoid regarded over a larger base is the mapped source map. -/
theorem changeBase_s {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B') :
    (changeBase f G).s = (Over.map f).map G.s := by
  rfl

/-- The target map of a groupoid regarded over a larger base is the mapped target map. -/
theorem changeBase_t {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B') :
    (changeBase f G).t = (Over.map f).map G.t := by
  rfl

/-- The composition map over the larger base uses the canonical composable-arrow comparison. -/
theorem changeBase_c {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B') :
    (changeBase f G).c = changeBaseComposable f G ≫ (Over.map f).map G.c := by
  rfl

/-- The unit map over the larger base is the mapped unit map. -/
theorem changeBase_e {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B') :
    (changeBase f G).e = (Over.map f).map G.e := by
  rfl

/-- The inverse map over the larger base is the mapped inverse map. -/
theorem changeBase_i {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B') :
    (changeBase f G).i = (Over.map f).map G.i := by
  rfl

/-- The canonical projection commutes with the source maps. -/
theorem baseChangeProjectionMapSource {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    (changeBase f (baseChange f G)).s ≫ (Over.mapPullbackAdj f).counit.app G.U =
      (Over.mapPullbackAdj f).counit.app G.R ≫ G.s := by
  change (Over.map f).map ((Over.pullback f).map G.s) ≫
      (Over.mapPullbackAdj f).counit.app G.U =
    (Over.mapPullbackAdj f).counit.app G.R ≫ G.s
  exact (Over.mapPullbackAdj f).counit.naturality G.s

/-- The canonical projection commutes with the target maps. -/
theorem baseChangeProjectionMapTarget {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    (changeBase f (baseChange f G)).t ≫ (Over.mapPullbackAdj f).counit.app G.U =
      (Over.mapPullbackAdj f).counit.app G.R ≫ G.t := by
  change (Over.map f).map ((Over.pullback f).map G.t) ≫
      (Over.mapPullbackAdj f).counit.app G.U =
    (Over.mapPullbackAdj f).counit.app G.R ≫ G.t
  exact (Over.mapPullbackAdj f).counit.naturality G.t

/-- The canonical projection commutes with composition. -/
theorem baseChangeProjectionMapComposition {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    (changeBase f (baseChange f G)).c ≫ (Over.mapPullbackAdj f).counit.app G.R =
      composableMap ((Over.mapPullbackAdj f).counit.app G.U) ((Over.mapPullbackAdj f).counit.app G.R)
          (baseChangeProjectionMapSource f G) (baseChangeProjectionMapTarget f G) ≫
        G.c := by
  dsimp [changeBase, baseChange]
  let τ : NatTrans (Over.pullback f ⋙ Over.map f) (𝟭 (Over B)) :=
    (Over.mapPullbackAdj f).counit
  let e := PreservesPullback.iso (Over.pullback f) G.s G.t |>.inv
  let k : pullback ((Over.map f).map ((Over.pullback f).map G.s))
      ((Over.map f).map ((Over.pullback f).map G.t)) ⟶
      (Over.map f).obj (pullback ((Over.pullback f).map G.s) ((Over.pullback f).map G.t)) :=
    changeBaseComposable f (baseChange f G)
  have hn {X Y : Over B} (h : X ⟶ Y) :
      (Over.map f).map ((Over.pullback f).map h) ≫ τ.app Y = τ.app X ≫ h :=
    by
      have hn' := NatTrans.naturality τ h
      change (Over.map f).map ((Over.pullback f).map h) ≫ τ.app Y = τ.app X ≫ h at hn'
      exact hn'
  have hk : k ≫ (Over.map f).map e ≫ τ.app (pullback G.s G.t) =
      @composableMap S _ B (changeBase f (baseChange f G)) G
        (τ.app G.U) (τ.app G.R)
        (baseChangeProjectionMapSource f G) (baseChangeProjectionMapTarget f G) := by
    apply pullback.hom_ext
    · have h₁ : (k ≫ (Over.map f).map e ≫ τ.app (pullback G.s G.t)) ≫
            pullback.fst G.s G.t =
          (k ≫ (Over.map f).map (e ≫ (Over.pullback f).map (pullback.fst G.s G.t))) ≫
            τ.app G.R := by
        change (k ≫ (Over.map f).map e ≫ τ.app (pullback G.s G.t) ≫
            pullback.fst G.s G.t) =
          (k ≫ (Over.map f).map e ≫
            (Over.map f).map ((Over.pullback f).map (pullback.fst G.s G.t)) ≫
            τ.app G.R)
        exact (congrArg (fun q ↦ k ≫ (Over.map f).map e ≫ q)
          (hn (pullback.fst G.s G.t))).symm
      have h₂ : k ≫ (Over.map f).map
          (e ≫ (Over.pullback f).map (pullback.fst G.s G.t)) =
          pullback.fst ((Over.map f).map ((Over.pullback f).map G.s))
            ((Over.map f).map ((Over.pullback f).map G.t)) := by
        exact (congrArg (fun q ↦ k ≫ (Over.map f).map q)
          (PreservesPullback.iso_inv_fst (Over.pullback f) G.s G.t)).trans
            (changeBaseComposable_fst f (baseChange f G))
      have h₃ : @composableMap S _ B (changeBase f (baseChange f G)) G
          (τ.app G.U) (τ.app G.R)
          (baseChangeProjectionMapSource f G) (baseChangeProjectionMapTarget f G) ≫
            pullback.fst G.s G.t =
          pullback.fst ((Over.map f).map ((Over.pullback f).map G.s))
            ((Over.map f).map ((Over.pullback f).map G.t)) ≫ τ.app G.R := by
        apply pullback.lift_fst
      exact h₁.trans ((congrArg (fun q ↦ q ≫ τ.app G.R) h₂).trans h₃.symm)
    · have h₁ : (k ≫ (Over.map f).map e ≫ τ.app (pullback G.s G.t)) ≫
            pullback.snd G.s G.t =
          (k ≫ (Over.map f).map (e ≫ (Over.pullback f).map (pullback.snd G.s G.t))) ≫
            τ.app G.R := by
        change (k ≫ (Over.map f).map e ≫ τ.app (pullback G.s G.t) ≫
            pullback.snd G.s G.t) =
          (k ≫ (Over.map f).map e ≫
            (Over.map f).map ((Over.pullback f).map (pullback.snd G.s G.t)) ≫
            τ.app G.R)
        exact (congrArg (fun q ↦ k ≫ (Over.map f).map e ≫ q)
          (hn (pullback.snd G.s G.t))).symm
      have h₂ : k ≫ (Over.map f).map
          (e ≫ (Over.pullback f).map (pullback.snd G.s G.t)) =
          pullback.snd ((Over.map f).map ((Over.pullback f).map G.s))
            ((Over.map f).map ((Over.pullback f).map G.t)) := by
        exact (congrArg (fun q ↦ k ≫ (Over.map f).map q)
          (PreservesPullback.iso_inv_snd (Over.pullback f) G.s G.t)).trans
            (changeBaseComposable_snd f (baseChange f G))
      have h₃ : @composableMap S _ B (changeBase f (baseChange f G)) G
          (τ.app G.U) (τ.app G.R)
          (baseChangeProjectionMapSource f G) (baseChangeProjectionMapTarget f G) ≫
            pullback.snd G.s G.t =
          pullback.snd ((Over.map f).map ((Over.pullback f).map G.s))
            ((Over.map f).map ((Over.pullback f).map G.t)) ≫ τ.app G.R := by
        apply pullback.lift_snd
      exact h₁.trans ((congrArg (fun q ↦ q ≫ τ.app G.R) h₂).trans h₃.symm)
  have hc : (k ≫ (Over.map f).map (e ≫ (Over.pullback f).map G.c)) ≫ τ.app G.R =
      (k ≫ (Over.map f).map e ≫ τ.app (pullback G.s G.t)) ≫ G.c := by
    rw [Functor.map_comp]
    exact congrArg (fun q ↦ k ≫ (Over.map f).map e ≫ q) (hn G.c)
  exact hc.trans (congrArg (fun q ↦ q ≫ G.c) hk)

/-- After transporting `baseChange f G` back over `B` via `Over.map f`, the canonical object
and arrow projections define a morphism of groupoids in algebraic spaces. -/
def baseChangeProjection {S : Scheme.{u}} {B B' : AlgebraicSpace S} (f : B' ⟶ B)
    (G : GroupoidAlgebraicSpace B) : Hom (changeBase f (baseChange f G)) G where
  obj := (Over.mapPullbackAdj f).counit.app G.U
  arrow := (Over.mapPullbackAdj f).counit.app G.R
  map_s := baseChangeProjectionMapSource f G
  map_t := baseChangeProjectionMapTarget f G
  map_c := baseChangeProjectionMapComposition f G

/-- The object component of the base-change projection is the slice-pullback counit. -/
theorem baseChangeProjection_obj {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    (baseChangeProjection f G).obj = (Over.mapPullbackAdj f).counit.app G.U := by
  rfl

/-- The arrow component of the base-change projection is the slice-pullback counit. -/
theorem baseChangeProjection_arrow {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupoidAlgebraicSpace B) :
    (baseChangeProjection f G).arrow = (Over.mapPullbackAdj f).counit.app G.R := by
  rfl

end AlgebraicGeometry.GroupoidAlgebraicSpace

namespace CategoryTheory.SheafGroupoid

universe v

variable {E : Type u} [Category.{v} E] [HasPullbacks E]
variable {U R : E} (s t : R ⟶ U)

/-- Change the ordering of composable arrows by the canonical pullback symmetry. -/
def reverseComposition (c : pullback t s ⟶ R) : pullback s t ⟶ R :=
  pullback.lift (pullback.snd s t) (pullback.fst s t) pullback.condition.symm ≫ c

/-- Reversing the convention exchanges the two generalized arrows. -/
@[simp]
theorem reverseComposition_lift (c : pullback t s ⟶ R)
    {X : E} (a b : X ⟶ R) (h : a ≫ s = b ≫ t) :
    pullback.lift a b h ≫ reverseComposition s t c =
      pullback.lift b a h.symm ≫ c := by
  unfold reverseComposition
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp [Category.assoc, pullback.lift_fst, pullback.lift_snd]

/-- All internal groupoid laws transport through the change from `pullback t s`
to `pullback s t`. The reversed laws use target as source and source as target. -/
theorem reverseComposition_laws {e : U ⟶ R} {i : R ⟶ R}
    {c : pullback t s ⟶ R} (h : Laws s t e i c) :
    Laws t s e i (reverseComposition s t c) := by
  rcases h with ⟨hes, het, his, hit, hcs, hct, hl, hr, hri, hir, ha⟩
  refine ⟨het, hes, hit, his, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold reverseComposition
    rw [Category.assoc, hct, ← Category.assoc, pullback.lift_snd]
  · unfold reverseComposition
    rw [Category.assoc, hcs, ← Category.assoc, pullback.lift_fst]
  · intro X r h
    rw [reverseComposition_lift]
    exact hr X r h.symm
  · intro X r h
    rw [reverseComposition_lift]
    exact hl X r h.symm
  · intro X r h
    rw [reverseComposition_lift]
    exact hir X r h.symm
  · intro X r h
    rw [reverseComposition_lift]
    exact hri X r h.symm
  · intro X a b d hab hbd hL hR
    simp only [reverseComposition_lift] at hL hR ⊢
    exact (ha X d b a hbd.symm hab.symm hR.symm hL.symm).symm

end CategoryTheory.SheafGroupoid
