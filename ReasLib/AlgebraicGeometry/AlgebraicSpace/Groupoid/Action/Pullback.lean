module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.InvariantBaseChange

/-!
# Pullback of invariant actions of group algebraic spaces

An invariant morphism from a space with a group action induces an action on each
fibre product over its target. The associated action pre-relation is canonically
isomorphic to the invariant base change of the original action pre-relation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open ModObj
open scoped CategoryTheory.MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Over.ConstructProducts.over_binaryProduct_of_pullback

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace

namespace AlgebraicGeometry.GroupAlgebraicSpace.Action

open AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The two projections of the induced action on `U' = pullback φ f` form a cone over
`φ` and `f`. -/
private theorem smulPullback_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (Xg : Action G) {X X' : Over B} (φ : Xg.X ⟶ X)
    (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    ((G.X ◁ Limits.pullback.fst φ f) ≫ γ[G.X, Xg.X]) ≫ φ =
      (snd G.X (Limits.pullback φ f) ≫ Limits.pullback.snd φ f) ≫ f := by
  have h' : (Limits.prod.lift γ[G.X, Xg.X] (snd G.X Xg.X) ≫ Limits.prod.fst) ≫ φ =
      (Limits.prod.lift γ[G.X, Xg.X] (snd G.X Xg.X) ≫ Limits.prod.snd) ≫ φ := hφ
  have h : γ[G.X, Xg.X] ≫ φ = snd G.X Xg.X ≫ φ := by
    simpa only [prod.lift_fst, prod.lift_snd] using h'
  simp only [Category.assoc, h, whiskerLeft_snd_assoc, Limits.pullback.condition]

/-- The action map of the induced `G`-action on `U' = pullback φ f`. -/
def smulPullback {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
    (Xg : Action G) {X X' : Over B} (φ : Xg.X ⟶ X)
    (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    G.X ⊗ Limits.pullback φ f ⟶ Limits.pullback φ f :=
  Limits.pullback.lift ((G.X ◁ Limits.pullback.fst φ f) ≫ γ[G.X, Xg.X])
    (snd G.X (Limits.pullback φ f) ≫ Limits.pullback.snd φ f)
    (by exact smulPullback_condition G Xg φ hφ f)

/-- The induced `G`-action on `U' = pullback φ f` along an invariant morphism `φ`. -/
def pullback {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
    (Xg : Action G) {X X' : Over B} (φ : Xg.X ⟶ X)
    (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    Action G where
  X := Limits.pullback φ f
  mod :=
    { smul := smulPullback G Xg φ hφ f
      one_smul := by
        change (η[G.X] ▷ Limits.pullback φ f) ≫ smulPullback G Xg φ hφ f =
          (λ_ (Limits.pullback φ f)).hom
        apply Limits.pullback.hom_ext
        · simpa only [Category.assoc, smulPullback, Limits.pullback.lift_fst,
            ← whisker_exchange_assoc, one_smul_self, leftUnitor_naturality]
        · simp only [Category.assoc, smulPullback, Limits.pullback.lift_snd,
            whiskerRight_snd_assoc, leftUnitor_hom]
      mul_smul := by
        change (μ[G.X] ▷ Limits.pullback φ f) ≫ smulPullback G Xg φ hφ f =
          (α_ G.X G.X (Limits.pullback φ f)).hom ≫
            (G.X ◁ smulPullback G Xg φ hφ f) ≫ smulPullback G Xg φ hφ f
        apply Limits.pullback.hom_ext
        · simp only [Category.assoc, smulPullback, Limits.pullback.lift_fst,
            ← whiskerLeft_comp_assoc, Limits.pullback.lift_fst,
            ← whisker_exchange_assoc, mul_smul_self,
            associator_naturality_right_assoc]
        · simp only [Category.assoc, smulPullback, Limits.pullback.lift_snd,
            whiskerRight_snd_assoc, whiskerLeft_snd_assoc, Limits.pullback.lift_snd,
            associator_hom_snd_snd_assoc] }

/-- The underlying object of the induced action is `U' = pullback φ f`. -/
theorem pullback_X {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
    (Xg : Action G) {X X' : Over B} (φ : Xg.X ⟶ X)
    (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    (pullback G Xg φ hφ f).X = Limits.pullback φ f := by rfl

/-- The action map of the induced action is `smulPullback`. -/
theorem pullback_smul {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)
    (Xg : Action G) {X X' : Over B} (φ : Xg.X ⟶ X)
    (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    γ[G.X, (pullback G Xg φ hφ f).X] = smulPullback G Xg φ hφ f := by rfl

end AlgebraicGeometry.GroupAlgebraicSpace.Action

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- Invariance makes `(g, u') ↦ (g, u)` a cone over `t ≫ φ` and `f`. -/
private theorem actionPullbackArrowHom_w {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (Xg : GroupAlgebraicSpace.Action G) {X X' : Over B}
    (φ : Xg.X ⟶ X) (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ)
    (f : X' ⟶ X) :
    (G.X ◁ Limits.pullback.fst φ f) ≫ ((ofAction G Xg).toPreRelation.t ≫ φ) =
      (snd G.X (Limits.pullback φ f) ≫ Limits.pullback.snd φ f) ≫ f := by
  have ht : (ofAction G Xg).toPreRelation.t = γ[G.X, Xg.X] :=
    Limits.prod.lift_fst _ _
  rw [ht]
  exact GroupAlgebraicSpace.Action.smulPullback_condition G Xg φ hφ f

/-- The canonical map `G.X ⊗ pullback φ f ⟶ pullback (t ≫ φ) f` induced by
invariance. -/
def actionPullbackArrowHom {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (Xg : GroupAlgebraicSpace.Action G) {X X' : Over B}
    (φ : Xg.X ⟶ X) (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ)
    (f : X' ⟶ X) :
    G.X ⊗ Limits.pullback φ f ⟶
      pullback ((ofAction G Xg).toPreRelation.t ≫ φ) f :=
  Limits.pullback.lift (G.X ◁ Limits.pullback.fst φ f)
    (snd G.X (Limits.pullback φ f) ≫ Limits.pullback.snd φ f)
    (by exact actionPullbackArrowHom_w G Xg φ hφ f)

/-- The pair `(g, u)` and the `X'`-coordinate of `X' ×_X (G ⊗ U)` form a cone over
`φ` and `f`. -/
private theorem actionPullbackArrowInv_w {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (Xg : GroupAlgebraicSpace.Action G) {X X' : Over B}
    (φ : Xg.X ⟶ X) (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ)
    (f : X' ⟶ X) :
    (Limits.pullback.fst ((ofAction G Xg).toPreRelation.t ≫ φ) f ≫
        snd G.X Xg.X) ≫ φ =
      Limits.pullback.snd ((ofAction G Xg).toPreRelation.t ≫ φ) f ≫ f := by
  have hs : (ofAction G Xg).toPreRelation.s = snd G.X Xg.X :=
    Limits.prod.lift_snd _ _
  have h : (ofAction G Xg).toPreRelation.t ≫ φ = snd G.X Xg.X ≫ φ :=
    hφ.trans (congrArg (fun k => k ≫ φ) hs)
  change (_ ≫ snd G.X Xg.X) ≫ φ = _
  rw [Category.assoc, ← h]
  exact Limits.pullback.condition

/-- Inverse of `actionPullbackArrowHom`, pairing the group coordinate with the
induced point of `U'`. -/
def actionPullbackArrowInv {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (Xg : GroupAlgebraicSpace.Action G) {X X' : Over B}
    (φ : Xg.X ⟶ X) (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ)
    (f : X' ⟶ X) :
    pullback ((ofAction G Xg).toPreRelation.t ≫ φ) f ⟶
      G.X ⊗ Limits.pullback φ f :=
  CartesianMonoidalCategory.lift
    (Limits.pullback.fst ((ofAction G Xg).toPreRelation.t ≫ φ) f ≫ fst G.X Xg.X)
    (Limits.pullback.lift
      (Limits.pullback.fst ((ofAction G Xg).toPreRelation.t ≫ φ) f ≫ snd G.X Xg.X)
      (Limits.pullback.snd ((ofAction G Xg).toPreRelation.t ≫ φ) f)
      (by exact actionPullbackArrowInv_w G Xg φ hφ f))

/-- Canonical isomorphism `G.X ⊗ U' ≅ X' ×_X (G ⊗ U)` induced by invariance of
`φ`, as an identification of chosen fibre products in `Over B`. -/
def actionPullbackArrowIso {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (Xg : GroupAlgebraicSpace.Action G) {X X' : Over B}
    (φ : Xg.X ⟶ X) (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ)
    (f : X' ⟶ X) :
    G.X ⊗ Limits.pullback φ f ≅
      pullback ((ofAction G Xg).toPreRelation.t ≫ φ) f :=
  { hom := actionPullbackArrowHom G Xg φ hφ f
    inv := actionPullbackArrowInv G Xg φ hφ f
    hom_inv_id := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [actionPullbackArrowHom, actionPullbackArrowInv, Category.assoc]
      · apply Limits.pullback.hom_ext
        · simp [actionPullbackArrowHom, actionPullbackArrowInv, Category.assoc]
        · simp [actionPullbackArrowHom, actionPullbackArrowInv, Category.assoc]
    inv_hom_id := by
      apply Limits.pullback.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · simp [actionPullbackArrowHom, actionPullbackArrowInv, Category.assoc]
        · simp [actionPullbackArrowHom, actionPullbackArrowInv, Category.assoc]
      · simp [actionPullbackArrowHom, actionPullbackArrowInv, Category.assoc] }

/-- Triangle witnessing that `actionPullbackArrowIso` identifies the induced-action
pre-relation with the invariant base change. -/
private theorem toPreRelation_pullback_w {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (Xg : GroupAlgebraicSpace.Action G) {X X' : Over B}
    (φ : Xg.X ⟶ X) (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ)
    (f : X' ⟶ X) :
    (actionPullbackArrowIso G Xg φ hφ f).hom ≫
        ((ofAction G Xg).toPreRelation.baseChange hφ f).hom =
      (ofAction G
        (GroupAlgebraicSpace.Action.pullback G Xg φ hφ f)).toPreRelation.hom := by
  change _ = Limits.prod.lift (GroupAlgebraicSpace.Action.smulPullback G Xg φ hφ f)
    (snd G.X (Limits.pullback φ f))
  apply Limits.prod.hom_ext
  · apply Limits.pullback.hom_ext
    · simp [actionPullbackArrowIso, actionPullbackArrowHom,
        AlgebraicSpace.PreRelation.baseChange, AlgebraicSpace.PreRelation.t,
        AlgebraicSpace.PreRelation.s, AlgebraicSpace.PreRelation.ofHom, Over.mk,
        AlgebraicSpace.PreRelation.cofork, Cofork.baseChangeLeft, Limits.pullback.map,
        toPreRelation, ofAction, actionTarget,
        GroupAlgebraicSpace.Action.smulPullback, Category.assoc]
    · simp [actionPullbackArrowIso, actionPullbackArrowHom,
        AlgebraicSpace.PreRelation.baseChange, AlgebraicSpace.PreRelation.t,
        AlgebraicSpace.PreRelation.s, AlgebraicSpace.PreRelation.ofHom, Over.mk,
        AlgebraicSpace.PreRelation.cofork, Cofork.baseChangeLeft, Limits.pullback.map,
        toPreRelation, ofAction, actionTarget,
        GroupAlgebraicSpace.Action.smulPullback, Category.assoc]
  · apply Limits.pullback.hom_ext <;>
      simp [actionPullbackArrowIso, actionPullbackArrowHom,
        AlgebraicSpace.PreRelation.baseChange, AlgebraicSpace.PreRelation.t,
        AlgebraicSpace.PreRelation.s, AlgebraicSpace.PreRelation.ofHom, Over.mk,
        AlgebraicSpace.PreRelation.cofork, Cofork.baseChangeRight, Limits.pullback.map,
        toPreRelation, ofAction, actionSource,
        Category.assoc]

/-- The underlying pre-relation of the induced `G`-action on `U'` is canonically
isomorphic to the invariant base change of the original action groupoid. -/
def toPreRelation_pullback {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (Xg : GroupAlgebraicSpace.Action G) {X X' : Over B}
    (φ : Xg.X ⟶ X) (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ)
    (f : X' ⟶ X) :
    (ofAction G
        (GroupAlgebraicSpace.Action.pullback G Xg φ hφ f)).toPreRelation ≅
      (ofAction G Xg).toPreRelation.baseChange hφ f :=
  Over.isoMk (actionPullbackArrowIso G Xg φ hφ f)
    (by exact toPreRelation_pullback_w G Xg φ hφ f)

/-- The action comparison identifies defining maps of the two pre-relations. -/
theorem toPreRelation_pullback_hom {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (Xg : GroupAlgebraicSpace.Action G) {X X' : Over B}
    (φ : Xg.X ⟶ X) (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ)
    (f : X' ⟶ X) :
    (toPreRelation_pullback G Xg φ hφ f).hom.left ≫
        ((ofAction G Xg).toPreRelation.baseChange hφ f).hom =
      (ofAction G
        (GroupAlgebraicSpace.Action.pullback G Xg φ hφ f)).toPreRelation.hom := by
  exact (toPreRelation_pullback G Xg φ hφ f).hom.w

/-- The action comparison identifies target projections of the two pre-relations. -/
theorem toPreRelation_pullback_t {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (Xg : GroupAlgebraicSpace.Action G) {X X' : Over B}
    (φ : Xg.X ⟶ X) (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ)
    (f : X' ⟶ X) :
    (toPreRelation_pullback G Xg φ hφ f).hom.left ≫
        ((ofAction G Xg).toPreRelation.baseChange hφ f).t =
      (ofAction G
        (GroupAlgebraicSpace.Action.pullback G Xg φ hφ f)).toPreRelation.t := by
  unfold AlgebraicSpace.PreRelation.t
  rw [← Category.assoc, toPreRelation_pullback_hom]
  simp [toPreRelation, ofAction, AlgebraicSpace.PreRelation.ofHom]
  exact Limits.prod.lift_fst _ _

/-- The action comparison identifies source projections of the two pre-relations. -/
theorem toPreRelation_pullback_s {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) (Xg : GroupAlgebraicSpace.Action G) {X X' : Over B}
    (φ : Xg.X ⟶ X) (hφ : (ofAction G Xg).toPreRelation.IsInvariantHom φ)
    (f : X' ⟶ X) :
    (toPreRelation_pullback G Xg φ hφ f).hom.left ≫
        ((ofAction G Xg).toPreRelation.baseChange hφ f).s =
      (ofAction G
        (GroupAlgebraicSpace.Action.pullback G Xg φ hφ f)).toPreRelation.s := by
  unfold AlgebraicSpace.PreRelation.s
  rw [← Category.assoc, toPreRelation_pullback_hom]
  simp [toPreRelation, ofAction, AlgebraicSpace.PreRelation.ofHom]
  exact Limits.prod.lift_snd _ _

end AlgebraicGeometry.GroupoidAlgebraicSpace
