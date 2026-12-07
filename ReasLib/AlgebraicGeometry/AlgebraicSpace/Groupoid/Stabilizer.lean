module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CartesianMonoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.PreRelation
/-!
# Stabilizer groups of groupoids in algebraic spaces

This module equips the diagonal pullback stabilizer of a groupoid in algebraic
spaces with its canonical group-object structure.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The morphism `j = (t, s)` from arrows to the fibre product of objects. -/
def j {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    G.R ⟶ G.U ⨯ G.U :=
  prod.lift G.t G.s

/-- The morphism `j` is the product lift of the target and source maps. -/
theorem j_eq_prod_lift {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.j = prod.lift G.t G.s := by
  rfl

end AlgebraicGeometry.GroupoidAlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

/-- The stabilizer of a pre-relation is its pullback along the diagonal. -/
def stabilizer {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) : Over U :=
  (Over.pullback (diag U)).obj P

/-- The carrier of the stabilizer is the pullback of the relation map along the diagonal. -/
theorem stabilizer_left {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) :
    P.stabilizer.left = Limits.pullback P.hom (diag U) := by
  rfl

/-- The structure map of the stabilizer is the second pullback projection. -/
theorem stabilizer_hom {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) :
    P.stabilizer.hom = Limits.pullback.snd P.hom (diag U) := by
  rfl

/-- The canonical map from the stabilizer to the arrow object of the pre-relation. -/
def stabilizerToArrows {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) : P.stabilizer.left ⟶ P.left :=
  Limits.pullback.fst P.hom (diag U)

/-- The maps from the stabilizer to the arrows and to `U` form its defining pullback square. -/
theorem stabilizerToArrows_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U : Over B} (P : PreRelation U) :
    P.stabilizerToArrows ≫ P.hom = P.stabilizer.hom ≫ diag U := by
  change Limits.pullback.fst P.hom (diag U) ≫ P.hom =
    Limits.pullback.snd P.hom (diag U) ≫ diag U
  exact Limits.pullback.condition

/-- The stabilizer square is a pullback of the relation map along the diagonal. -/
theorem stabilizer_isPullback {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}
    (P : PreRelation U) :
    IsPullback P.stabilizerToArrows P.stabilizer.hom P.hom (diag U) := by
  change IsPullback (Limits.pullback.fst P.hom (diag U))
    (Limits.pullback.snd P.hom (diag U)) P.hom (diag U)
  exact IsPullback.of_hasPullback P.hom (diag U)

end AlgebraicGeometry.AlgebraicSpace.PreRelation
namespace AlgebraicGeometry.GroupoidAlgebraicSpace

open CartesianMonoidalCategory MonoidalCategory MonObj

private theorem toPreRelation_t_def {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toPreRelation.t = G.t := by
  change (prod.lift G.t G.s) ≫ prod.fst = G.t
  exact prod.lift_fst _ _

private theorem toPreRelation_s_def {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toPreRelation.s = G.s := by
  change (prod.lift G.t G.s) ≫ prod.snd = G.s
  exact prod.lift_snd _ _

/-- The two arrows underlying a pair of stabilizer elements are composable. -/
theorem stabilizerComposablePair_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ((fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
          G.toPreRelation.stabilizerToArrows) ≫ G.s =
      ((snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
          G.toPreRelation.stabilizerToArrows) ≫ G.t := by
  have hsource : G.toPreRelation.stabilizerToArrows ≫ G.s =
      G.toPreRelation.stabilizer.hom := by
    calc
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.s := by
        simpa only [Category.assoc] using congrArg
          (fun k => G.toPreRelation.stabilizerToArrows ≫ k) (toPreRelation_s_def G).symm
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.hom ≫ prod.snd := by
        rfl
      _ = G.toPreRelation.stabilizer.hom ≫ Limits.diag G.U ≫ prod.snd := by
        simpa only [Category.assoc] using congrArg (fun k => k ≫ prod.snd)
          G.toPreRelation.stabilizerToArrows_condition
      _ = _ := by
        simp only [Limits.diag, prod.lift_snd, Category.assoc, Category.comp_id]
  have htarget : G.toPreRelation.stabilizerToArrows ≫ G.t =
      G.toPreRelation.stabilizer.hom := by
    calc
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.t := by
        simpa only [Category.assoc] using congrArg
          (fun k => G.toPreRelation.stabilizerToArrows ≫ k) (toPreRelation_t_def G).symm
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.hom ≫ prod.fst := by
        rfl
      _ = G.toPreRelation.stabilizer.hom ≫ Limits.diag G.U ≫ prod.fst := by
        simpa only [Category.assoc] using congrArg (fun k => k ≫ prod.fst)
          G.toPreRelation.stabilizerToArrows_condition
      _ = _ := by
        simp only [Limits.diag, prod.lift_fst, Category.assoc, Category.comp_id]
  calc
    _ = (fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
        G.toPreRelation.stabilizer.hom := by rw [Category.assoc, hsource]
    _ = (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).hom :=
      (fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).w
    _ = (snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
        G.toPreRelation.stabilizer.hom :=
      (snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).w.symm
    _ = _ := by rw [Category.assoc, htarget]

/-- The composable pair of arrows underlying two stabilizer elements. -/
def stabilizerComposablePair {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).left ⟶ pullback G.s G.t :=
  pullback.lift
    ((fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
      G.toPreRelation.stabilizerToArrows)
    ((snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
      G.toPreRelation.stabilizerToArrows)
    (stabilizerComposablePair_condition G)

/-- The first projection of `stabilizerComposablePair G` is the first stabilizer arrow. -/
theorem stabilizerComposablePair_fst {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    stabilizerComposablePair G ≫ pullback.fst G.s G.t =
      (fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
        G.toPreRelation.stabilizerToArrows := by
  exact Limits.pullback.lift_fst _ _ _

/-- The second projection of `stabilizerComposablePair G` is the second stabilizer arrow. -/
theorem stabilizerComposablePair_snd {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    stabilizerComposablePair G ≫ pullback.snd G.s G.t =
      (snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
        G.toPreRelation.stabilizerToArrows := by
  exact Limits.pullback.lift_snd _ _ _

/-- Groupoid composition and the common base point define stabilizer multiplication. -/
theorem stabilizerMul_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (stabilizerComposablePair G ≫ G.c) ≫ G.toPreRelation.hom =
      (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).hom ≫
        Limits.diag G.U := by
  have hsource : G.toPreRelation.stabilizerToArrows ≫ G.s =
      G.toPreRelation.stabilizer.hom := by
    calc
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.s := by
        simpa only [Category.assoc] using congrArg
          (fun k => G.toPreRelation.stabilizerToArrows ≫ k) (toPreRelation_s_def G).symm
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.hom ≫ prod.snd := by
        rfl
      _ = G.toPreRelation.stabilizer.hom ≫ Limits.diag G.U ≫ prod.snd := by
        simpa only [Category.assoc] using congrArg (fun k => k ≫ prod.snd)
          G.toPreRelation.stabilizerToArrows_condition
      _ = _ := by
        simp only [Limits.diag, prod.lift_snd, Category.assoc, Category.comp_id]
  have htarget : G.toPreRelation.stabilizerToArrows ≫ G.t =
      G.toPreRelation.stabilizer.hom := by
    calc
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.t := by
        simpa only [Category.assoc] using congrArg
          (fun k => G.toPreRelation.stabilizerToArrows ≫ k) (toPreRelation_t_def G).symm
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.hom ≫ prod.fst := by
        rfl
      _ = G.toPreRelation.stabilizer.hom ≫ Limits.diag G.U ≫ prod.fst := by
        simpa only [Category.assoc] using congrArg (fun k => k ≫ prod.fst)
          G.toPreRelation.stabilizerToArrows_condition
      _ = _ := by
        simp only [Limits.diag, prod.lift_fst, Category.assoc, Category.comp_id]
  apply prod.hom_ext
  · calc
      stabilizerComposablePair G ≫ G.c ≫ G.toPreRelation.hom ≫ prod.fst =
          stabilizerComposablePair G ≫ G.c ≫ G.toPreRelation.t := by
        rfl
      _ = stabilizerComposablePair G ≫ G.c ≫ G.t := by
        rw [toPreRelation_t_def G]
      _ = stabilizerComposablePair G ≫ pullback.fst G.s G.t ≫ G.t := by
        simpa only [Category.assoc] using
          congrArg (fun k => stabilizerComposablePair G ≫ k) G.comp_target
      _ = (fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
          G.toPreRelation.stabilizerToArrows ≫ G.t := by
        rw [← Category.assoc, stabilizerComposablePair_fst]
        exact Category.assoc _ _ _
      _ = (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).hom := by
        rw [htarget]
        exact (fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).w
      _ = (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).hom ≫
          Limits.diag G.U ≫ prod.fst := by
        simp only [Limits.diag, prod.lift_fst, Category.assoc, Category.comp_id]
  · calc
      stabilizerComposablePair G ≫ G.c ≫ G.toPreRelation.hom ≫ prod.snd =
          stabilizerComposablePair G ≫ G.c ≫ G.toPreRelation.s := by
        rfl
      _ = stabilizerComposablePair G ≫ G.c ≫ G.s := by
        rw [toPreRelation_s_def G]
      _ = stabilizerComposablePair G ≫ pullback.snd G.s G.t ≫ G.s := by
        simpa only [Category.assoc] using
          congrArg (fun k => stabilizerComposablePair G ≫ k) G.comp_source
      _ = (snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
          G.toPreRelation.stabilizerToArrows ≫ G.s := by
        rw [← Category.assoc, stabilizerComposablePair_snd]
        exact Category.assoc _ _ _
      _ = (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).hom := by
        rw [hsource]
        exact (snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).w
      _ = (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).hom ≫
          Limits.diag G.U ≫ prod.snd := by
        simp only [Limits.diag, prod.lift_snd, Category.assoc, Category.comp_id]

/-- The underlying pullback lift defining multiplication on the stabilizer. -/
def stabilizerMulLift {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).left ⟶
      G.toPreRelation.stabilizer.left :=
  pullback.lift (stabilizerComposablePair G ≫ G.c)
    (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).hom
    (stabilizerMul_condition G)

/-- The stabilizer multiplication lift lies over the object space. -/
theorem stabilizerMulLift_over {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    stabilizerMulLift G ≫ G.toPreRelation.stabilizer.hom =
      (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).hom := by
  exact Limits.pullback.lift_snd _ _ _

/-- Multiplication on the stabilizer induced by groupoid composition. -/
def stabilizerMul {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer ⟶
      G.toPreRelation.stabilizer :=
  Over.homMk (stabilizerMulLift G) (stabilizerMulLift_over G)

/-- Stabilizer multiplication followed by the map to arrows is groupoid composition. -/
theorem stabilizerMul_toArrows {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (stabilizerMul G).left ≫ G.toPreRelation.stabilizerToArrows =
      stabilizerComposablePair G ≫ G.c := by
  exact Limits.pullback.lift_fst _ _ _

/-- The groupoid identity and the identity base map define a stabilizer element. -/
theorem stabilizerOne_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.e ≫ G.toPreRelation.hom = 𝟙 G.U ≫ Limits.diag G.U := by
  change G.e ≫ prod.lift G.t G.s = 𝟙 G.U ≫ Limits.diag G.U
  apply prod.hom_ext <;>
    simp [Category.assoc, G.identity_source, G.identity_target]

/-- The underlying pullback lift defining the unit of the stabilizer. -/
def stabilizerOneLift {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.U ⟶ G.toPreRelation.stabilizer.left :=
  pullback.lift G.e (𝟙 G.U) (stabilizerOne_condition G)

/-- The stabilizer unit lift lies over the object space. -/
theorem stabilizerOneLift_over {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    stabilizerOneLift G ≫ G.toPreRelation.stabilizer.hom =
      (𝟙_ (Over G.U)).hom := by
  exact Limits.pullback.lift_snd _ _ _

/-- The unit of the stabilizer induced by the groupoid identity. -/
def stabilizerOne {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    𝟙_ (Over G.U) ⟶ G.toPreRelation.stabilizer :=
  Over.homMk (stabilizerOneLift G) (stabilizerOneLift_over G)

/-- The stabilizer unit followed by the map to arrows is the groupoid identity. -/
theorem stabilizerOne_toArrows {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (stabilizerOne G).left ≫ G.toPreRelation.stabilizerToArrows = G.e := by
  exact Limits.pullback.lift_fst _ _ _

/-- Groupoid inversion and the stabilizer base map define a stabilizer element. -/
theorem stabilizerInv_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (G.toPreRelation.stabilizerToArrows ≫ G.i) ≫ G.toPreRelation.hom =
      G.toPreRelation.stabilizer.hom ≫ Limits.diag G.U := by
  have hsource : G.toPreRelation.stabilizerToArrows ≫ G.s =
      G.toPreRelation.stabilizer.hom := by
    calc
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.s := by
        simpa only [Category.assoc] using congrArg
          (fun k => G.toPreRelation.stabilizerToArrows ≫ k) (toPreRelation_s_def G).symm
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.hom ≫ prod.snd := by
        rfl
      _ = G.toPreRelation.stabilizer.hom ≫ Limits.diag G.U ≫ prod.snd := by
        simpa only [Category.assoc] using congrArg (fun k => k ≫ prod.snd)
          G.toPreRelation.stabilizerToArrows_condition
      _ = _ := by
        simp only [Limits.diag, prod.lift_snd, Category.assoc, Category.comp_id]
  have htarget : G.toPreRelation.stabilizerToArrows ≫ G.t =
      G.toPreRelation.stabilizer.hom := by
    calc
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.t := by
        simpa only [Category.assoc] using congrArg
          (fun k => G.toPreRelation.stabilizerToArrows ≫ k) (toPreRelation_t_def G).symm
      _ = G.toPreRelation.stabilizerToArrows ≫ G.toPreRelation.hom ≫ prod.fst := by
        rfl
      _ = G.toPreRelation.stabilizer.hom ≫ Limits.diag G.U ≫ prod.fst := by
        simpa only [Category.assoc] using congrArg (fun k => k ≫ prod.fst)
          G.toPreRelation.stabilizerToArrows_condition
      _ = _ := by
        simp only [Limits.diag, prod.lift_fst, Category.assoc, Category.comp_id]
  apply prod.hom_ext
  · calc
      G.toPreRelation.stabilizerToArrows ≫ G.i ≫ G.toPreRelation.hom ≫ prod.fst =
          G.toPreRelation.stabilizerToArrows ≫ G.i ≫ G.toPreRelation.t := by
        rfl
      _ = G.toPreRelation.stabilizerToArrows ≫ G.i ≫ G.t := by
        rw [toPreRelation_t_def G]
      _ = G.toPreRelation.stabilizerToArrows ≫ G.s := by
        exact congrArg (fun k => G.toPreRelation.stabilizerToArrows ≫ k) G.inverse_target
      _ = G.toPreRelation.stabilizer.hom := hsource
      _ = G.toPreRelation.stabilizer.hom ≫ Limits.diag G.U ≫ prod.fst := by
        simp only [Limits.diag, prod.lift_fst, Category.assoc, Category.comp_id]
  · calc
      G.toPreRelation.stabilizerToArrows ≫ G.i ≫ G.toPreRelation.hom ≫ prod.snd =
          G.toPreRelation.stabilizerToArrows ≫ G.i ≫ G.toPreRelation.s := by
        rfl
      _ = G.toPreRelation.stabilizerToArrows ≫ G.i ≫ G.s := by
        rw [toPreRelation_s_def G]
      _ = G.toPreRelation.stabilizerToArrows ≫ G.t := by
        exact congrArg (fun k => G.toPreRelation.stabilizerToArrows ≫ k) G.inverse_source
      _ = G.toPreRelation.stabilizer.hom := htarget
      _ = G.toPreRelation.stabilizer.hom ≫ Limits.diag G.U ≫ prod.snd := by
        simp only [Limits.diag, prod.lift_snd, Category.assoc, Category.comp_id]

/-- The underlying pullback lift defining inversion on the stabilizer. -/
def stabilizerInvLift {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toPreRelation.stabilizer.left ⟶ G.toPreRelation.stabilizer.left :=
  pullback.lift (G.toPreRelation.stabilizerToArrows ≫ G.i)
    G.toPreRelation.stabilizer.hom (stabilizerInv_condition G)

/-- The stabilizer inversion lift lies over the object space. -/
theorem stabilizerInvLift_over {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    stabilizerInvLift G ≫ G.toPreRelation.stabilizer.hom =
      G.toPreRelation.stabilizer.hom := by
  exact Limits.pullback.lift_snd _ _ _

/-- Inversion on the stabilizer induced by groupoid inversion. -/
def stabilizerInv {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toPreRelation.stabilizer ⟶ G.toPreRelation.stabilizer :=
  Over.homMk (stabilizerInvLift G) (stabilizerInvLift_over G)

/-- Stabilizer inversion followed by the map to arrows is groupoid inversion. -/
theorem stabilizerInv_toArrows {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (stabilizerInv G).left ≫ G.toPreRelation.stabilizerToArrows =
      G.toPreRelation.stabilizerToArrows ≫ G.i := by
  exact Limits.pullback.lift_fst _ _ _

section

set_option backward.isDefEq.respectTransparency false

-- We check the group laws on arrows, using the defining pullback of the stabilizer.
private theorem stabilizerToArrows_source {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toPreRelation.stabilizerToArrows ≫ G.s = G.toPreRelation.stabilizer.hom := by
  have h := congrArg (fun k => k ≫ prod.snd)
    G.toPreRelation.stabilizerToArrows_condition
  simpa only [Category.assoc, AlgebraicSpace.PreRelation.stabilizerToArrows,
    toPreRelation, AlgebraicSpace.PreRelation.ofHom, Over.mk_hom, prod.lift_snd,
    Limits.diag, Category.comp_id] using h

private theorem stabilizerToArrows_target {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toPreRelation.stabilizerToArrows ≫ G.t = G.toPreRelation.stabilizer.hom := by
  have h := congrArg (fun k => k ≫ prod.fst)
    G.toPreRelation.stabilizerToArrows_condition
  simpa only [Category.assoc, AlgebraicSpace.PreRelation.stabilizerToArrows,
    toPreRelation, AlgebraicSpace.PreRelation.ofHom, Over.mk_hom, prod.lift_fst,
    Limits.diag, Category.comp_id] using h

private theorem stabilizer_hom_ext {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over G.U}
    {f g : T ⟶ G.toPreRelation.stabilizer}
    (h : f.left ≫ G.toPreRelation.stabilizerToArrows =
      g.left ≫ G.toPreRelation.stabilizerToArrows) : f = g := by
  apply Over.OverMorphism.ext
  exact pullback.hom_ext h (f.w.trans g.w.symm)

private theorem stabilizer_arrows_composable {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over G.U}
    (f g : T ⟶ G.toPreRelation.stabilizer) :
    (f.left ≫ G.toPreRelation.stabilizerToArrows) ≫ G.s =
      (g.left ≫ G.toPreRelation.stabilizerToArrows) ≫ G.t := by
  simp only [Category.assoc, stabilizerToArrows_source, stabilizerToArrows_target]
  exact f.w.trans g.w.symm

private theorem stabilizerMul_lift_toArrows {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over G.U}
    (f g : T ⟶ G.toPreRelation.stabilizer) :
    (lift f g ≫ stabilizerMul G).left ≫ G.toPreRelation.stabilizerToArrows =
      pullback.lift (f.left ≫ G.toPreRelation.stabilizerToArrows)
        (g.left ≫ G.toPreRelation.stabilizerToArrows)
        (stabilizer_arrows_composable G f g) ≫ G.c := by
  simp only [Over.comp_left, Category.assoc, stabilizerMul_toArrows]
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, stabilizerComposablePair_fst, pullback.lift_fst,
      ← Over.comp_left_assoc, ← Over.comp_left, lift_fst]
  · simp only [Category.assoc, stabilizerComposablePair_snd, pullback.lift_snd,
      ← Over.comp_left_assoc, ← Over.comp_left, lift_snd]

private theorem stabilizerOne_comp_toArrows {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over G.U} (f : T ⟶ 𝟙_ (Over G.U)) :
    (f ≫ stabilizerOne G).left ≫ G.toPreRelation.stabilizerToArrows =
      T.hom ≫ G.e := by
  have hf : f.left = T.hom := by
    calc
      f.left = f.left ≫ 𝟙 G.U := (Category.comp_id _).symm
      _ = T.hom := f.w
  simp only [Over.comp_left, Category.assoc, stabilizerOne_toArrows, hf]

/-- The induced unit is a left unit for stabilizer multiplication. -/
theorem stabilizerOneMul {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    stabilizerOne G ▷ G.toPreRelation.stabilizer ≫ stabilizerMul G =
      (λ_ G.toPreRelation.stabilizer).hom := by
  have hp : stabilizerOne G ▷ G.toPreRelation.stabilizer =
      lift (fst _ _ ≫ stabilizerOne G) (snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply stabilizer_hom_ext G
  rw [hp, stabilizerMul_lift_toArrows]
  simp only [stabilizerOne_comp_toArrows]
  let a := (snd (𝟙_ (Over G.U)) G.toPreRelation.stabilizer).left ≫
    G.toPreRelation.stabilizerToArrows
  have ha : a ≫ G.t = (𝟙_ (Over G.U) ⊗ G.toPreRelation.stabilizer).hom := by
    dsimp only [a]
    rw [Category.assoc, stabilizerToArrows_target]
    exact (snd (𝟙_ (Over G.U)) G.toPreRelation.stabilizer).w
  simpa only [leftUnitor_hom, ha] using
    G.left_identity a (by simp [Category.assoc, G.identity_source])

/-- The induced unit is a right unit for stabilizer multiplication. -/
theorem stabilizerMulOne {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toPreRelation.stabilizer ◁ stabilizerOne G ≫ stabilizerMul G =
      (ρ_ G.toPreRelation.stabilizer).hom := by
  have hp : G.toPreRelation.stabilizer ◁ stabilizerOne G =
      lift (fst _ _) (snd _ _ ≫ stabilizerOne G) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  apply stabilizer_hom_ext G
  rw [hp, stabilizerMul_lift_toArrows]
  simp only [stabilizerOne_comp_toArrows]
  let a := (fst G.toPreRelation.stabilizer (𝟙_ (Over G.U))).left ≫
    G.toPreRelation.stabilizerToArrows
  have ha : a ≫ G.s = (G.toPreRelation.stabilizer ⊗ 𝟙_ (Over G.U)).hom := by
    dsimp only [a]
    rw [Category.assoc, stabilizerToArrows_source]
    exact (fst G.toPreRelation.stabilizer (𝟙_ (Over G.U))).w
  simpa only [rightUnitor_hom, ha] using
    G.right_identity a (by simp [Category.assoc, G.identity_target])

/-- Stabilizer multiplication is associative. -/
theorem stabilizerMulAssoc {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (stabilizerMul G ▷ G.toPreRelation.stabilizer) ≫ stabilizerMul G =
      (α_ G.toPreRelation.stabilizer G.toPreRelation.stabilizer
          G.toPreRelation.stabilizer).hom ≫
        (G.toPreRelation.stabilizer ◁ stabilizerMul G) ≫ stabilizerMul G := by
  let X := G.toPreRelation.stabilizer
  let a : (X ⊗ X) ⊗ X ⟶ X := fst (X ⊗ X) X ≫ fst X X
  let b : (X ⊗ X) ⊗ X ⟶ X := fst (X ⊗ X) X ≫ snd X X
  let d : (X ⊗ X) ⊗ X ⟶ X := snd (X ⊗ X) X
  have hl : stabilizerMul G ▷ X =
      lift (lift a b ≫ stabilizerMul G) d := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [a, b, d, X, ← comp_lift]
  have hr : (α_ X X X).hom ≫ (X ◁ stabilizerMul G) =
      lift a (lift b d ≫ stabilizerMul G) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [a]
    · rw [lift_snd, Category.assoc, whiskerLeft_snd, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp [b, d]
  apply stabilizer_hom_ext G
  rw [hl, ← Category.assoc, hr]
  simp only [stabilizerMul_lift_toArrows]
  apply G.associativity

/-- The induced inverse satisfies the left inverse law. -/
theorem stabilizerLeftInv {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    lift (stabilizerInv G) (𝟙 G.toPreRelation.stabilizer) ≫ stabilizerMul G =
      toUnit G.toPreRelation.stabilizer ≫ stabilizerOne G := by
  apply stabilizer_hom_ext G
  rw [stabilizerMul_lift_toArrows, stabilizerOne_comp_toArrows]
  simp only [Over.id_left, Category.id_comp, Category.assoc, stabilizerInv_toArrows]
  simpa only [stabilizerToArrows_source] using
    G.comp_inverse G.toPreRelation.stabilizerToArrows
      (by simp [Category.assoc, G.inverse_source])

/-- The induced inverse satisfies the right inverse law. -/
theorem stabilizerRightInv {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    lift (𝟙 G.toPreRelation.stabilizer) (stabilizerInv G) ≫ stabilizerMul G =
      toUnit G.toPreRelation.stabilizer ≫ stabilizerOne G := by
  apply stabilizer_hom_ext G
  rw [stabilizerMul_lift_toArrows, stabilizerOne_comp_toArrows]
  simp only [Over.id_left, Category.id_comp, Category.assoc, stabilizerInv_toArrows]
  simpa only [stabilizerToArrows_target] using
    G.inverse_comp G.toPreRelation.stabilizerToArrows
      (by simp [Category.assoc, G.inverse_target])

end

/-- The explicit group-object structure carried by the stabilizer of a groupoid in
algebraic spaces. -/
@[reducible]
def stabilizerGroupObject {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : GrpObj G.toPreRelation.stabilizer where
  one := stabilizerOne G
  mul := stabilizerMul G
  one_mul := stabilizerOneMul G
  mul_one := stabilizerMulOne G
  mul_assoc := stabilizerMulAssoc G
  inv := stabilizerInv G
  left_inv := stabilizerLeftInv G
  right_inv := stabilizerRightInv G

/-- The stabilizer of a groupoid in algebraic spaces as a bundled group object over its
object space. -/
def stabilizer {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : Grp (Over G.U) :=
  { X := G.toPreRelation.stabilizer
    grp := stabilizerGroupObject G }

/-- The carrier of the stabilizer group is the diagonal pullback. -/
theorem stabilizer_X {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.stabilizer.X = G.toPreRelation.stabilizer := by
  rfl

/-- Stabilizer multiplication is induced by groupoid composition. -/
theorem stabilizer_mul {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.stabilizer.grp.mul = stabilizerMul G := by
  rfl

/-- The stabilizer unit is induced by the groupoid identity. -/
theorem stabilizer_one {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.stabilizer.grp.one = stabilizerOne G := by
  rfl

/-- Stabilizer inversion is induced by groupoid inversion. -/
theorem stabilizer_inv {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.stabilizer.grp.inv = stabilizerInv G := by
  rfl

end AlgebraicGeometry.GroupoidAlgebraicSpace
