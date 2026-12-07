module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.Over.CartesianMonoidal
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Stabilizer

/-!
# Stabilizer groups of groupoid schemes

This module equips the diagonal pullback stabilizer of a groupoid scheme with its canonical
group-object structure.
-/

@[expose] public section

open CategoryTheory Limits
open CartesianMonoidalCategory MonoidalCategory MonObj

noncomputable section

-- The slice carriers and their pullback presentations are definitionally equal.
set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The source of a stabilizer arrow is its base point. -/
theorem stabilizerToArrows_source {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.toPreRelation.stabilizerToArrows ≫ G.s = G.toPreRelation.stabilizer.hom := by
  have h := congrArg (fun f => f ≫ prod.snd) 
    (pullback.condition (f := G.toPreRelation.hom) (g := diag G.U))
  change pullback.fst G.toPreRelation.hom (diag G.U) ≫ G.s =
    pullback.snd G.toPreRelation.hom (diag G.U)
  simpa only [Category.assoc, show G.toPreRelation.hom ≫ prod.snd = G.s from
    prod.lift_snd _ _, prod.lift_snd, Category.comp_id] using h

/-- The target of a stabilizer arrow is its base point. -/
theorem stabilizerToArrows_target {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.toPreRelation.stabilizerToArrows ≫ G.t = G.toPreRelation.stabilizer.hom := by
  have h := congrArg (fun f => f ≫ prod.fst)
    (pullback.condition (f := G.toPreRelation.hom) (g := diag G.U))
  change pullback.fst G.toPreRelation.hom (diag G.U) ≫ G.t =
    pullback.snd G.toPreRelation.hom (diag G.U)
  simpa only [Category.assoc, show G.toPreRelation.hom ≫ prod.fst = G.t from
    prod.lift_fst _ _, prod.lift_fst, Category.comp_id] using h

/-- The two arrows underlying a pair of stabilizer elements are composable. -/
theorem stabilizerComposablePair_condition {S : Scheme.{u}} (G : GroupoidScheme S) :
    ((fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
          G.toPreRelation.stabilizerToArrows) ≫ G.s =
      ((snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
          G.toPreRelation.stabilizerToArrows) ≫ G.t := by
  simp only [Category.assoc, stabilizerToArrows_source, stabilizerToArrows_target]
  exact (fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).w.trans
    (snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).w.symm

/-- The composable pair of arrows underlying two stabilizer elements. -/
def stabilizerComposablePair {S : Scheme.{u}} (G : GroupoidScheme S) :
    (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).left ⟶
      pullback G.s G.t :=
  pullback.lift
    ((fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
      G.toPreRelation.stabilizerToArrows)
    ((snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
      G.toPreRelation.stabilizerToArrows)
    (stabilizerComposablePair_condition G)

/-- The first projection of `stabilizerComposablePair G` is the first stabilizer arrow. -/
theorem stabilizerComposablePair_fst {S : Scheme.{u}} (G : GroupoidScheme S) :
    stabilizerComposablePair G ≫ pullback.fst G.s G.t =
      (fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
        G.toPreRelation.stabilizerToArrows := by
  exact pullback.lift_fst _ _ _

/-- The second projection of `stabilizerComposablePair G` is the second stabilizer arrow. -/
theorem stabilizerComposablePair_snd {S : Scheme.{u}} (G : GroupoidScheme S) :
    stabilizerComposablePair G ≫ pullback.snd G.s G.t =
      (snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).left ≫
        G.toPreRelation.stabilizerToArrows := by
  exact pullback.lift_snd _ _ _

/-- Groupoid composition and the common base point define stabilizer multiplication. -/
theorem stabilizerMul_condition {S : Scheme.{u}} (G : GroupoidScheme S) :
    (stabilizerComposablePair G ≫ G.c) ≫ G.toPreRelation.hom =
      (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).hom ≫ diag G.U := by
  apply prod.hom_ext
  · change ((stabilizerComposablePair G ≫ G.c) ≫ prod.lift G.t G.s) ≫ prod.fst = _
    simp only [Category.assoc, prod.lift_fst, Category.comp_id, G.comp_target]
    rw [← Category.assoc, stabilizerComposablePair_fst, Category.assoc,
      stabilizerToArrows_target]
    exact (fst G.toPreRelation.stabilizer G.toPreRelation.stabilizer).w
  · change ((stabilizerComposablePair G ≫ G.c) ≫ prod.lift G.t G.s) ≫ prod.snd = _
    simp only [Category.assoc, prod.lift_snd, Category.comp_id, G.comp_source]
    rw [← Category.assoc, stabilizerComposablePair_snd, Category.assoc,
      stabilizerToArrows_source]
    exact (snd G.toPreRelation.stabilizer G.toPreRelation.stabilizer).w

/-- The underlying pullback lift defining multiplication on the stabilizer. -/
def stabilizerMulLift {S : Scheme.{u}} (G : GroupoidScheme S) :
    (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).left ⟶
      G.toPreRelation.stabilizer.left :=
  pullback.lift (stabilizerComposablePair G ≫ G.c)
    (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).hom
    (stabilizerMul_condition G)

/-- The stabilizer multiplication lift lies over the object scheme. -/
theorem stabilizerMulLift_over {S : Scheme.{u}} (G : GroupoidScheme S) :
    stabilizerMulLift G ≫ G.toPreRelation.stabilizer.hom =
      (G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer).hom := by
  exact pullback.lift_snd _ _ _

/-- Multiplication on the stabilizer induced by groupoid composition. -/
def stabilizerMul {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.toPreRelation.stabilizer ⊗ G.toPreRelation.stabilizer ⟶
      G.toPreRelation.stabilizer :=
  Over.homMk (stabilizerMulLift G) (stabilizerMulLift_over G)

/-- Stabilizer multiplication followed by the map to arrows is groupoid composition. -/
theorem stabilizerMul_toArrows {S : Scheme.{u}} (G : GroupoidScheme S) :
    (stabilizerMul G).left ≫ G.toPreRelation.stabilizerToArrows =
      stabilizerComposablePair G ≫ G.c := by
  exact pullback.lift_fst _ _ _

/-- The groupoid identity and the identity base map define a stabilizer element. -/
theorem stabilizerOne_condition {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.e ≫ G.toPreRelation.hom = 𝟙 G.U ≫ diag G.U := by
  apply prod.hom_ext <;>
    simp [toPreRelation, Scheme.PreRelation.ofHom, Category.assoc,
      G.identity_source, G.identity_target]

/-- The underlying pullback lift defining the unit of the stabilizer. -/
def stabilizerOneLift {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.U ⟶ G.toPreRelation.stabilizer.left :=
  pullback.lift G.e (𝟙 G.U) (stabilizerOne_condition G)

/-- The stabilizer unit lift lies over the object scheme. -/
theorem stabilizerOneLift_over {S : Scheme.{u}} (G : GroupoidScheme S) :
    stabilizerOneLift G ≫ G.toPreRelation.stabilizer.hom =
      (𝟙_ (Over G.U)).hom := by
  exact pullback.lift_snd _ _ _

/-- The unit of the stabilizer induced by the groupoid identity. -/
def stabilizerOne {S : Scheme.{u}} (G : GroupoidScheme S) :
    𝟙_ (Over G.U) ⟶ G.toPreRelation.stabilizer :=
  Over.homMk (stabilizerOneLift G) (stabilizerOneLift_over G)

/-- The stabilizer unit followed by the map to arrows is the groupoid identity. -/
theorem stabilizerOne_toArrows {S : Scheme.{u}} (G : GroupoidScheme S) :
    (stabilizerOne G).left ≫ G.toPreRelation.stabilizerToArrows = G.e := by
  exact pullback.lift_fst _ _ _

/-- Groupoid inversion and the stabilizer base map define a stabilizer element. -/
theorem stabilizerInv_condition {S : Scheme.{u}} (G : GroupoidScheme S) :
    (G.toPreRelation.stabilizerToArrows ≫ G.i) ≫ G.toPreRelation.hom =
      G.toPreRelation.stabilizer.hom ≫ diag G.U := by
  apply prod.hom_ext
  · change ((G.toPreRelation.stabilizerToArrows ≫ G.i) ≫ prod.lift G.t G.s) ≫
      prod.fst = _
    simp only [Category.assoc, prod.lift_fst, Category.comp_id, G.inverse_target,
      stabilizerToArrows_source]
  · change ((G.toPreRelation.stabilizerToArrows ≫ G.i) ≫ prod.lift G.t G.s) ≫
      prod.snd = _
    simp only [Category.assoc, prod.lift_snd, Category.comp_id, G.inverse_source,
      stabilizerToArrows_target]

/-- The underlying pullback lift defining inversion on the stabilizer. -/
def stabilizerInvLift {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.toPreRelation.stabilizer.left ⟶ G.toPreRelation.stabilizer.left :=
  pullback.lift (G.toPreRelation.stabilizerToArrows ≫ G.i)
    G.toPreRelation.stabilizer.hom (stabilizerInv_condition G)

/-- The stabilizer inversion lift lies over the object scheme. -/
theorem stabilizerInvLift_over {S : Scheme.{u}} (G : GroupoidScheme S) :
    stabilizerInvLift G ≫ G.toPreRelation.stabilizer.hom =
      G.toPreRelation.stabilizer.hom := by
  exact pullback.lift_snd _ _ _

/-- Inversion on the stabilizer induced by groupoid inversion. -/
def stabilizerInv {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.toPreRelation.stabilizer ⟶ G.toPreRelation.stabilizer :=
  Over.homMk (stabilizerInvLift G) (stabilizerInvLift_over G)

/-- Stabilizer inversion followed by the map to arrows is groupoid inversion. -/
theorem stabilizerInv_toArrows {S : Scheme.{u}} (G : GroupoidScheme S) :
    (stabilizerInv G).left ≫ G.toPreRelation.stabilizerToArrows =
      G.toPreRelation.stabilizerToArrows ≫ G.i := by
  exact pullback.lift_fst _ _ _

/-- Maps to the stabilizer over the same base are determined by their arrows. -/
theorem stabilizer_hom_ext {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.U} {f g : T ⟶ G.toPreRelation.stabilizer}
    (h : f.left ≫ G.toPreRelation.stabilizerToArrows =
      g.left ≫ G.toPreRelation.stabilizerToArrows) : f = g := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact h
  · exact f.w.trans g.w.symm

/-- The induced unit is a left unit for stabilizer multiplication. -/
theorem stabilizerOneMul {S : Scheme.{u}} (G : GroupoidScheme S) :
    stabilizerOne G ▷ G.toPreRelation.stabilizer ≫ stabilizerMul G =
      (λ_ G.toPreRelation.stabilizer).hom := by
  apply stabilizer_hom_ext G
  let r := (snd (𝟙_ (Over G.U)) G.toPreRelation.stabilizer).left ≫
    G.toPreRelation.stabilizerToArrows
  have hbase : (fst (𝟙_ (Over G.U)) G.toPreRelation.stabilizer).left = r ≫ G.t := by
    dsimp only [r]
    rw [Category.assoc, stabilizerToArrows_target]
    change pullback.fst (𝟙 G.U) G.toPreRelation.stabilizer.hom =
      pullback.snd (𝟙 G.U) G.toPreRelation.stabilizer.hom ≫ G.toPreRelation.stabilizer.hom
    simpa only [Category.comp_id] using
      (pullback.condition (f := 𝟙 G.U) (g := G.toPreRelation.stabilizer.hom))
  have h : ((r ≫ G.t) ≫ G.e) ≫ G.s = r ≫ G.t := by
    simp only [Category.assoc, G.identity_source, Category.comp_id]
  have hp : (stabilizerOne G ▷ G.toPreRelation.stabilizer).left ≫
      stabilizerComposablePair G = pullback.lift ((r ≫ G.t) ≫ G.e) r h := by
    apply pullback.hom_ext
    · calc
        _ = (fst (𝟙_ (Over G.U)) G.toPreRelation.stabilizer).left ≫
            (stabilizerOne G).left ≫ G.toPreRelation.stabilizerToArrows := by
              simp [Category.assoc, stabilizerComposablePair]
        _ = _ := by rw [stabilizerOne_toArrows, hbase, pullback.lift_fst]
    · simp [Category.assoc, stabilizerComposablePair, r]
  change ((stabilizerOne G ▷ G.toPreRelation.stabilizer).left ≫
    (stabilizerMul G).left) ≫ G.toPreRelation.stabilizerToArrows = _
  rw [Category.assoc, stabilizerMul_toArrows, ← Category.assoc, hp]
  exact (G.left_identity r h).trans (by rfl)

/-- The induced unit is a right unit for stabilizer multiplication. -/
theorem stabilizerMulOne {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.toPreRelation.stabilizer ◁ stabilizerOne G ≫ stabilizerMul G =
      (ρ_ G.toPreRelation.stabilizer).hom := by
  apply stabilizer_hom_ext G
  let r := (fst G.toPreRelation.stabilizer (𝟙_ (Over G.U))).left ≫
    G.toPreRelation.stabilizerToArrows
  have hbase : (snd G.toPreRelation.stabilizer (𝟙_ (Over G.U))).left = r ≫ G.s := by
    dsimp only [r]
    rw [Category.assoc, stabilizerToArrows_source]
    change pullback.snd G.toPreRelation.stabilizer.hom (𝟙 G.U) =
      pullback.fst G.toPreRelation.stabilizer.hom (𝟙 G.U) ≫ G.toPreRelation.stabilizer.hom
    simpa only [Category.comp_id] using
      (pullback.condition (f := G.toPreRelation.stabilizer.hom) (g := 𝟙 G.U)).symm
  have h : r ≫ G.s = ((r ≫ G.s) ≫ G.e) ≫ G.t := by
    simp only [Category.assoc, G.identity_target, Category.comp_id]
  have hp : (G.toPreRelation.stabilizer ◁ stabilizerOne G).left ≫
      stabilizerComposablePair G = pullback.lift r ((r ≫ G.s) ≫ G.e) h := by
    apply pullback.hom_ext
    · simp [Category.assoc, stabilizerComposablePair, r]
    · calc
        _ = (snd G.toPreRelation.stabilizer (𝟙_ (Over G.U))).left ≫
            (stabilizerOne G).left ≫ G.toPreRelation.stabilizerToArrows := by
              simp [Category.assoc, stabilizerComposablePair]
        _ = _ := by rw [stabilizerOne_toArrows, hbase, pullback.lift_snd]
  change ((G.toPreRelation.stabilizer ◁ stabilizerOne G).left ≫
    (stabilizerMul G).left) ≫ G.toPreRelation.stabilizerToArrows = _
  rw [Category.assoc, stabilizerMul_toArrows, ← Category.assoc, hp]
  exact (G.right_identity r h).trans (by rfl)

/-- Stabilizer multiplication is associative. -/
theorem stabilizerMulAssoc {S : Scheme.{u}} (G : GroupoidScheme S) :
    (stabilizerMul G ▷ G.toPreRelation.stabilizer) ≫ stabilizerMul G =
      (α_ G.toPreRelation.stabilizer G.toPreRelation.stabilizer
          G.toPreRelation.stabilizer).hom ≫
        (G.toPreRelation.stabilizer ◁ stabilizerMul G) ≫ stabilizerMul G := by
  apply stabilizer_hom_ext G
  let A := G.toPreRelation.stabilizer
  let p := (fst (A ⊗ A) A).left
  let a := p ≫ (fst A A).left ≫ G.toPreRelation.stabilizerToArrows
  let b := p ≫ (snd A A).left ≫ G.toPreRelation.stabilizerToArrows
  let d := (snd (A ⊗ A) A).left ≫ G.toPreRelation.stabilizerToArrows
  have hab : a ≫ G.s = b ≫ G.t := by
    dsimp only [a, b, A]
    simp only [Category.assoc, stabilizerToArrows_source, stabilizerToArrows_target, Over.w]
  have hbd : b ≫ G.s = d ≫ G.t := by
    dsimp only [b, d, p, A]
    simp only [Category.assoc, stabilizerToArrows_source, stabilizerToArrows_target, Over.w]
  have hab_d : (pullback.lift a b hab ≫ G.c) ≫ G.s = d ≫ G.t := by
    simpa only [Category.assoc, G.comp_source, pullback.lift_snd_assoc] using hbd
  have ha_bd : a ≫ G.s = (pullback.lift b d hbd ≫ G.c) ≫ G.t := by
    simpa only [Category.assoc, G.comp_target, pullback.lift_fst_assoc] using hab
  have hp : p ≫ stabilizerComposablePair G = pullback.lift a b hab := by
    apply pullback.hom_ext <;> simp [Category.assoc, stabilizerComposablePair, a, b, A]
  have hl : (stabilizerMul G ▷ A).left ≫ stabilizerComposablePair G =
      pullback.lift (pullback.lift a b hab ≫ G.c) d hab_d := by
    apply pullback.hom_ext
    · calc
        _ = p ≫ (stabilizerMul G).left ≫ G.toPreRelation.stabilizerToArrows := by
          simp [Category.assoc, stabilizerComposablePair, p, A]
        _ = p ≫ stabilizerComposablePair G ≫ G.c := by rw [stabilizerMul_toArrows]
        _ = _ := by rw [← Category.assoc, hp, pullback.lift_fst]
    · simp [Category.assoc, stabilizerComposablePair, d, A]
  have hinner : (α_ A A A).hom.left ≫ (snd A (A ⊗ A)).left ≫
      stabilizerComposablePair G = pullback.lift b d hbd := by
    apply pullback.hom_ext <;>
      simp [Category.assoc, stabilizerComposablePair, b, d, p, A]
  have hr : ((α_ A A A).hom ≫ (A ◁ stabilizerMul G)).left ≫
      stabilizerComposablePair G =
        pullback.lift a (pullback.lift b d hbd ≫ G.c) ha_bd := by
    apply pullback.hom_ext
    · simp [Category.assoc, stabilizerComposablePair, a, p, A]
    · calc
        _ = ((α_ A A A).hom.left ≫ (snd A (A ⊗ A)).left ≫
            stabilizerComposablePair G) ≫ G.c := by
          simp [Category.assoc, stabilizerComposablePair, A, stabilizerMul_toArrows]
        _ = pullback.lift b d hbd ≫ G.c := by rw [hinner]
        _ = _ := (pullback.lift_snd _ _ _).symm
  change ((stabilizerMul G ▷ A).left ≫ (stabilizerMul G).left) ≫
      G.toPreRelation.stabilizerToArrows =
    ((α_ A A A).hom.left ≫ (A ◁ stabilizerMul G).left ≫
      (stabilizerMul G).left) ≫ G.toPreRelation.stabilizerToArrows
  simp only [Category.assoc, stabilizerMul_toArrows]
  calc
    _ = pullback.lift (pullback.lift a b hab ≫ G.c) d hab_d ≫ G.c := by
      rw [← Category.assoc, hl]
    _ = pullback.lift a (pullback.lift b d hbd ≫ G.c) ha_bd ≫ G.c :=
      G.associativity a b d hab hbd hab_d ha_bd
    _ = _ := by
      simpa only [Over.comp_left, Category.assoc] using
        congrArg (fun k => k ≫ G.c) hr.symm

/-- The induced inverse satisfies the left inverse law. -/
theorem stabilizerLeftInv {S : Scheme.{u}} (G : GroupoidScheme S) :
    lift (stabilizerInv G) (𝟙 G.toPreRelation.stabilizer) ≫ stabilizerMul G =
      toUnit G.toPreRelation.stabilizer ≫ stabilizerOne G := by
  apply stabilizer_hom_ext G
  let a := G.toPreRelation.stabilizerToArrows
  have h : (a ≫ G.i) ≫ G.s = a ≫ G.t := by
    simp only [Category.assoc, G.inverse_source]
  have hp : (lift (stabilizerInv G) (𝟙 G.toPreRelation.stabilizer)).left ≫
      stabilizerComposablePair G = pullback.lift (a ≫ G.i) a h := by
    apply pullback.hom_ext <;>
      simp [Category.assoc, stabilizerComposablePair, Over.lift_left,
        stabilizerInv_toArrows, a]
    exact Category.id_comp _
  change ((lift (stabilizerInv G) (𝟙 G.toPreRelation.stabilizer)).left ≫
      (stabilizerMul G).left) ≫ G.toPreRelation.stabilizerToArrows =
    ((toUnit G.toPreRelation.stabilizer).left ≫ (stabilizerOne G).left) ≫
      G.toPreRelation.stabilizerToArrows
  rw [Category.assoc, stabilizerMul_toArrows, ← Category.assoc, hp,
    G.comp_inverse a h]
  simp only [Category.assoc, stabilizerOne_toArrows]
  simpa only [a, Category.assoc, Over.toUnit_left] using
    congrArg (fun f => f ≫ G.e) (stabilizerToArrows_source G)

/-- The induced inverse satisfies the right inverse law. -/
theorem stabilizerRightInv {S : Scheme.{u}} (G : GroupoidScheme S) :
    lift (𝟙 G.toPreRelation.stabilizer) (stabilizerInv G) ≫ stabilizerMul G =
      toUnit G.toPreRelation.stabilizer ≫ stabilizerOne G := by
  apply stabilizer_hom_ext G
  let a := G.toPreRelation.stabilizerToArrows
  have h : a ≫ G.s = (a ≫ G.i) ≫ G.t := by
    simp only [Category.assoc, G.inverse_target]
  have hp : (lift (𝟙 G.toPreRelation.stabilizer) (stabilizerInv G)).left ≫
      stabilizerComposablePair G = pullback.lift a (a ≫ G.i) h := by
    apply pullback.hom_ext <;>
      simp [Category.assoc, stabilizerComposablePair, Over.lift_left,
        stabilizerInv_toArrows, a]
    exact Category.id_comp _
  change ((lift (𝟙 G.toPreRelation.stabilizer) (stabilizerInv G)).left ≫
      (stabilizerMul G).left) ≫ G.toPreRelation.stabilizerToArrows =
    ((toUnit G.toPreRelation.stabilizer).left ≫ (stabilizerOne G).left) ≫
      G.toPreRelation.stabilizerToArrows
  rw [Category.assoc, stabilizerMul_toArrows, ← Category.assoc, hp,
    G.inverse_comp a h]
  simp only [Category.assoc, stabilizerOne_toArrows]
  simpa only [a, Category.assoc, Over.toUnit_left] using
    congrArg (fun f => f ≫ G.e) (stabilizerToArrows_target G)

/-- The explicit group-object structure carried by the stabilizer of a groupoid scheme. -/
@[reducible]
def stabilizerGroupObject {S : Scheme.{u}} (G : GroupoidScheme S) :
    GrpObj G.toPreRelation.stabilizer where
  one := stabilizerOne G
  mul := stabilizerMul G
  one_mul := stabilizerOneMul G
  mul_one := stabilizerMulOne G
  mul_assoc := stabilizerMulAssoc G
  inv := stabilizerInv G
  left_inv := stabilizerLeftInv G
  right_inv := stabilizerRightInv G

/-- The stabilizer of a groupoid scheme as a bundled group object over its object scheme. -/
def stabilizer {S : Scheme.{u}} (G : GroupoidScheme S) : Grp (Over G.U) :=
  { X := G.toPreRelation.stabilizer
    grp := stabilizerGroupObject G }

/-- The carrier of the stabilizer group is the diagonal pullback. -/
theorem stabilizer_X {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.stabilizer.X = G.toPreRelation.stabilizer := rfl

/-- Stabilizer multiplication is induced by groupoid composition. -/
theorem stabilizer_mul {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.stabilizer.grp.mul = stabilizerMul G := rfl

/-- The stabilizer unit is induced by the groupoid identity. -/
theorem stabilizer_one {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.stabilizer.grp.one = stabilizerOne G := rfl

/-- Stabilizer inversion is induced by groupoid inversion. -/
theorem stabilizer_inv {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.stabilizer.grp.inv = stabilizerInv G := rfl

end AlgebraicGeometry.GroupoidScheme
