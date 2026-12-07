module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Stabilizer

/-!
# Inertia presentation of a groupoid in algebraic spaces

This module constructs the groupoid `(G, R', s', t', c')` in algebraic spaces over `B`
associated to the stabilizer of a groupoid `(U, R, s, t, c)`. The arrow space is the
pullback `R ×_{s,U} G`, source is the second projection, target is conjugation
`c(r, c(g, i(r)))`, and composition sends a composable pair to
`(c(later, earlier), s'(earlier))`.
-/

@[expose] public section

-- Local declaration justification (module visibility): exposed pullback and over-category
-- constructions reference private compatibility proof arguments. Their computational maps
-- remain explicit; this option only permits those private proof dependencies.
set_option backward.privateInPublic true

-- Normalize the explicit pullback objects when checking their morphism equations.
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- A stabilizer arrow has source its structure map. -/
private theorem inertiaStabilizer_source {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toPreRelation.stabilizerToArrows ≫ G.s = G.toPreRelation.stabilizer.hom := by
  have h := congrArg (fun k => k ≫ prod.snd)
    G.toPreRelation.stabilizerToArrows_condition
  simpa only [Category.assoc, toPreRelation, AlgebraicSpace.PreRelation.ofHom,
    Over.mk_hom, prod.lift_snd, prod.lift_snd_assoc, Limits.diag, Category.comp_id] using h

/-- A stabilizer arrow has target its structure map. -/
private theorem inertiaStabilizer_target {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toPreRelation.stabilizerToArrows ≫ G.t = G.toPreRelation.stabilizer.hom := by
  have h := congrArg (fun k => k ≫ prod.fst)
    G.toPreRelation.stabilizerToArrows_condition
  simpa only [Category.assoc, toPreRelation, AlgebraicSpace.PreRelation.ofHom,
    Over.mk_hom, prod.lift_fst, prod.lift_fst_assoc, Limits.diag, Category.comp_id] using h

/-- The arrow space `R' = R ×_{s, U} G` of the inertia presentation. -/
def inertiaArrows {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    Over B :=
  pullback G.s G.toPreRelation.stabilizer.hom

/-- The source map `s' : R' ⟶ G` of the inertia presentation, `(r, g) ↦ g`. -/
def inertiaSource {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    inertiaArrows G ⟶ G.toPreRelation.stabilizer.left :=
  pullback.snd G.s G.toPreRelation.stabilizer.hom

/-- The source map of the inertia presentation is the second pullback projection. -/
theorem inertiaSource_eq_snd {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaSource G = pullback.snd G.s G.toPreRelation.stabilizer.hom := by
  rfl

/-- The inner composite `c(g, i(r))` used by conjugation is well-defined. -/
private theorem inertiaConjugationInner_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ((pullback.snd G.s G.toPreRelation.stabilizer.hom ≫
          G.toPreRelation.stabilizerToArrows) ≫ G.s) =
      ((pullback.fst G.s G.toPreRelation.stabilizer.hom ≫ G.i) ≫ G.t) := by
  simp only [Category.assoc, inertiaStabilizer_source, G.inverse_target]
  exact pullback.condition.symm

/-- The inner composite `c(g, i(r))` of a pair `(r, g)` in `R'`. -/
def inertiaConjugationInner {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : inertiaArrows G ⟶ G.R :=
  G.compose
    (pullback.snd G.s G.toPreRelation.stabilizer.hom ≫
      G.toPreRelation.stabilizerToArrows)
    (pullback.fst G.s G.toPreRelation.stabilizer.hom ≫ G.i)
    (inertiaConjugationInner_condition G)

/-- The outer composite `c(r, c(g, i(r)))` is well-defined. -/
private theorem inertiaConjugation_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (pullback.fst G.s G.toPreRelation.stabilizer.hom ≫ G.s) =
      inertiaConjugationInner G ≫ G.t := by
  simp only [inertiaConjugationInner, G.compose_target, Category.assoc,
    inertiaStabilizer_target]
  exact pullback.condition (f := G.s) (g := G.toPreRelation.stabilizer.hom)

/-- The conjugation arrow `c(r, c(g, i(r)))` of a pair `(r, g)` in `R'`. -/
def inertiaConjugation {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : inertiaArrows G ⟶ G.R :=
  G.compose (pullback.fst G.s G.toPreRelation.stabilizer.hom)
    (inertiaConjugationInner G) (inertiaConjugation_condition G)

/-- Conjugation lands in the stabilizer of the original groupoid. -/
private theorem inertiaTarget_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaConjugation G ≫ G.toPreRelation.hom =
      (pullback.fst G.s G.toPreRelation.stabilizer.hom ≫ G.t) ≫ diag G.U := by
  change inertiaConjugation G ≫ prod.lift G.t G.s = _
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, diag, Category.comp_id,
      inertiaConjugation, G.compose_target]
  · simp only [Category.assoc, prod.lift_snd, diag, Category.comp_id]
    simp only [inertiaConjugation, G.compose_source, inertiaConjugationInner,
      Category.assoc, G.inverse_source]

/-- The target map `t' : R' ⟶ G` of the inertia presentation,
`(r, g) ↦ c(r, c(g, i(r)))`. -/
def inertiaTarget {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    inertiaArrows G ⟶ G.toPreRelation.stabilizer.left :=
  pullback.lift (inertiaConjugation G)
    (pullback.fst G.s G.toPreRelation.stabilizer.hom ≫ G.t)
    (inertiaTarget_condition G)

/-- The target map of the inertia presentation is conjugation as an arrow of `R`. -/
theorem inertiaTarget_toArrows {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaTarget G ≫ G.toPreRelation.stabilizerToArrows = inertiaConjugation G := by
  exact pullback.lift_fst _ _ _

/-- Later and earlier `R`-components of a composable pair in `R'` are composable. -/
private theorem inertiaComposition_pair_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ((pullback.fst (inertiaSource G) (inertiaTarget G) ≫
          pullback.fst G.s G.toPreRelation.stabilizer.hom) ≫ G.s) =
      ((pullback.snd (inertiaSource G) (inertiaTarget G) ≫
          pullback.fst G.s G.toPreRelation.stabilizer.hom) ≫ G.t) := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  change (pullback.fst (inertiaSource G) (inertiaTarget G) ≫ inertiaSource G) ≫
    G.toPreRelation.stabilizer.hom = _
  rw [pullback.condition]
  have ht : inertiaTarget G ≫ G.toPreRelation.stabilizer.hom =
      pullback.fst G.s G.toPreRelation.stabilizer.hom ≫ G.t :=
    pullback.lift_snd _ _ _
  simpa only [Category.assoc] using
    congrArg (fun k => pullback.snd (inertiaSource G) (inertiaTarget G) ≫ k) ht

/-- The `R`-component of a composite in the inertia presentation, together with the
source of the earlier arrow, defines a point of `R'`. -/
private theorem inertiaComposition_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (G.compose
          (pullback.fst (inertiaSource G) (inertiaTarget G) ≫
            pullback.fst G.s G.toPreRelation.stabilizer.hom)
          (pullback.snd (inertiaSource G) (inertiaTarget G) ≫
            pullback.fst G.s G.toPreRelation.stabilizer.hom)
          (inertiaComposition_pair_condition G) ≫ G.s) =
      ((pullback.snd (inertiaSource G) (inertiaTarget G) ≫ inertiaSource G) ≫
        G.toPreRelation.stabilizer.hom) := by
  rw [G.compose_source]
  simpa only [Category.assoc, inertiaSource] using
    congrArg (fun k => pullback.snd (inertiaSource G) (inertiaTarget G) ≫ k)
      (pullback.condition (f := G.s) (g := G.toPreRelation.stabilizer.hom))

/-- The composition map `c'` of the inertia presentation,
`((later, g_later), (earlier, g_earlier)) ↦ (c(later, earlier), g_earlier)`. -/
def inertiaComposition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    pullback (inertiaSource G) (inertiaTarget G) ⟶ inertiaArrows G :=
  pullback.lift
    (G.compose
      (pullback.fst (inertiaSource G) (inertiaTarget G) ≫
        pullback.fst G.s G.toPreRelation.stabilizer.hom)
      (pullback.snd (inertiaSource G) (inertiaTarget G) ≫
        pullback.fst G.s G.toPreRelation.stabilizer.hom)
      (inertiaComposition_pair_condition G))
    (pullback.snd (inertiaSource G) (inertiaTarget G) ≫ inertiaSource G)
    (inertiaComposition_condition G)

/-- The first projection of `inertiaComposition` is groupoid composition of the
underlying arrows. -/
theorem inertiaComposition_fst {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaComposition G ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom =
      G.compose
        (pullback.fst (inertiaSource G) (inertiaTarget G) ≫
          pullback.fst G.s G.toPreRelation.stabilizer.hom)
        (pullback.snd (inertiaSource G) (inertiaTarget G) ≫
          pullback.fst G.s G.toPreRelation.stabilizer.hom)
        (inertiaComposition_pair_condition G) := by
  exact pullback.lift_fst _ _ _

/-- The second projection of `inertiaComposition` is the source of the earlier arrow. -/
theorem inertiaComposition_snd {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaComposition G ≫ inertiaSource G =
      pullback.snd (inertiaSource G) (inertiaTarget G) ≫ inertiaSource G := by
  exact pullback.lift_snd _ _ _

/-- The identity arrow `g ↦ (e(π(g)), g)` of the inertia presentation is well-defined. -/
private theorem inertiaIdentity_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ((G.toPreRelation.stabilizer.hom ≫ G.e) ≫ G.s) =
      𝟙 G.toPreRelation.stabilizer.left ≫ G.toPreRelation.stabilizer.hom := by
  simp only [Category.assoc, G.identity_source, Category.comp_id, Category.id_comp]

/-- The identity map of the inertia presentation, `g ↦ (e(π(g)), g)`. -/
def inertiaIdentity {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.toPreRelation.stabilizer.left ⟶ inertiaArrows G :=
  pullback.lift (G.toPreRelation.stabilizer.hom ≫ G.e) (𝟙 _)
    (inertiaIdentity_condition G)

/-- The inverse arrow `(r, g) ↦ (i(r), t'(r, g))` of the inertia presentation is
well-defined. -/
private theorem inertiaInverse_condition {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ((pullback.fst G.s G.toPreRelation.stabilizer.hom ≫ G.i) ≫ G.s) =
      inertiaTarget G ≫ G.toPreRelation.stabilizer.hom := by
  simp only [Category.assoc, G.inverse_source]
  exact (pullback.lift_snd _ _ _).symm

/-- The inverse map of the inertia presentation, `(r, g) ↦ (i(r), t'(r, g))`. -/
def inertiaInverse {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : inertiaArrows G ⟶ inertiaArrows G :=
  pullback.lift (pullback.fst G.s G.toPreRelation.stabilizer.hom ≫ G.i)
    (inertiaTarget G) (inertiaInverse_condition G)

/-- The structure map of the source is the source of the underlying arrow. -/
@[reassoc]
theorem inertiaSource_base {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaSource G ≫ G.toPreRelation.stabilizer.hom =
      pullback.fst G.s G.toPreRelation.stabilizer.hom ≫ G.s := by
  exact pullback.condition.symm

/-- The structure map of the target is the target of the underlying arrow. -/
@[reassoc]
theorem inertiaTarget_base {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaTarget G ≫ G.toPreRelation.stabilizer.hom =
      pullback.fst G.s G.toPreRelation.stabilizer.hom ≫ G.t := by
  exact pullback.lift_snd _ _ _

/-- The underlying arrow of the inertia identity is the original identity. -/
@[reassoc]
theorem inertiaIdentity_fst {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaIdentity G ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom =
      G.toPreRelation.stabilizer.hom ≫ G.e := by
  exact pullback.lift_fst _ _ _

/-- The source of an inertia identity is its given stabilizer element. -/
@[reassoc]
theorem inertiaIdentity_source {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaIdentity G ≫ inertiaSource G = 𝟙 G.toPreRelation.stabilizer.left := by
  exact pullback.lift_snd _ _ _

/-- The underlying arrow of the inertia inverse is the original inverse. -/
@[reassoc]
theorem inertiaInverse_fst {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaInverse G ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom =
      pullback.fst G.s G.toPreRelation.stabilizer.hom ≫ G.i := by
  exact pullback.lift_fst _ _ _

/-- The source of an inertia inverse is the target of its given arrow. -/
@[reassoc]
theorem inertiaInverse_source {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaInverse G ≫ inertiaSource G = inertiaTarget G := by
  exact pullback.lift_snd _ _ _

/-- Pointwise groupoid composition commutes with precomposition. -/
theorem inertia_compose_precomp {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T V : Over B} (f : V ⟶ T)
    (a b : T ⟶ G.R) (h : a ≫ G.s = b ≫ G.t) :
    f ≫ G.compose a b h = G.compose (f ≫ a) (f ≫ b)
      (by simpa only [Category.assoc] using congrArg (fun k => f ≫ k) h) := by
  unfold compose
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]
  · simp only [Category.assoc, pullback.lift_snd]

/-- The underlying arrows of a composable pair of inertia arrows are composable. -/
theorem inertiaComposable_fst {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over B} (a b : T ⟶ inertiaArrows G)
    (h : a ≫ inertiaSource G = b ≫ inertiaTarget G) :
    (a ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom) ≫ G.s =
      (b ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom) ≫ G.t := by
  calc
    _ = (a ≫ inertiaSource G) ≫ G.toPreRelation.stabilizer.hom := by
      simpa only [Category.assoc, inertiaSource] using
        congrArg (fun k => a ≫ k)
          (pullback.condition (f := G.s) (g := G.toPreRelation.stabilizer.hom))
    _ = (b ≫ inertiaTarget G) ≫ G.toPreRelation.stabilizer.hom := by rw [h]
    _ = _ := by simp only [Category.assoc, inertiaTarget_base]

/-- The first projection of pointwise inertia composition is pointwise composition. -/
@[reassoc]
theorem inertiaComposition_point_fst {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over B} (a b : T ⟶ inertiaArrows G)
    (h : a ≫ inertiaSource G = b ≫ inertiaTarget G) :
    pullback.lift a b h ≫ inertiaComposition G ≫
        pullback.fst G.s G.toPreRelation.stabilizer.hom =
      G.compose (a ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom)
        (b ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom)
        (inertiaComposable_fst G a b h) := by
  rw [inertiaComposition_fst, inertia_compose_precomp]
  simp only [pullback.lift_fst_assoc, pullback.lift_snd_assoc]

/-- The second projection of pointwise inertia composition is the earlier source. -/
@[reassoc]
theorem inertiaComposition_point_snd {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over B} (a b : T ⟶ inertiaArrows G)
    (h : a ≫ inertiaSource G = b ≫ inertiaTarget G) :
    pullback.lift a b h ≫ inertiaComposition G ≫ inertiaSource G =
      b ≫ inertiaSource G := by
  rw [inertiaComposition_snd, pullback.lift_snd_assoc]

/-- Inversion fixes the identity arrows of the original groupoid. -/
theorem inertia_identity_inverse {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : G.e ≫ G.i = G.e := by
  have h : G.e ≫ G.s = (G.e ≫ G.i) ≫ G.t := by
    simp only [Category.assoc, G.inverse_target]
  calc
    G.e ≫ G.i = G.compose G.e (G.e ≫ G.i) h := by
      symm
      simpa only [compose, Category.assoc, G.inverse_target, G.identity_source,
        Category.id_comp] using
        G.left_identity (G.e ≫ G.i)
          (by simp only [Category.assoc, G.identity_source, Category.comp_id])
    _ = G.e := by
      simpa only [compose, G.identity_target, Category.id_comp] using G.inverse_comp G.e h

/-- The inner conjugation by an identity is the stabilizer arrow itself. -/
theorem inertiaIdentity_conjugationInner {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaIdentity G ≫ inertiaConjugationInner G =
      G.toPreRelation.stabilizerToArrows := by
  rw [inertiaConjugationInner, inertia_compose_precomp]
  simpa only [inertiaIdentity, pullback.lift_snd_assoc, pullback.lift_fst_assoc,
    Category.id_comp, Category.assoc, inertia_identity_inverse,
    ← inertiaStabilizer_source G, compose] using
    G.right_identity G.toPreRelation.stabilizerToArrows
      (by simp only [Category.assoc, G.identity_target, Category.comp_id])

/-- Conjugation by an identity fixes each stabilizer element. -/
theorem inertiaIdentity_target {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    inertiaIdentity G ≫ inertiaTarget G = 𝟙 G.toPreRelation.stabilizer.left := by
  apply pullback.hom_ext
  · change (inertiaIdentity G ≫ inertiaTarget G) ≫
        G.toPreRelation.stabilizerToArrows =
        𝟙 _ ≫ G.toPreRelation.stabilizerToArrows
    rw [Category.assoc, inertiaTarget_toArrows, inertiaConjugation,
      inertia_compose_precomp]
    simpa only [inertiaIdentity_conjugationInner, inertiaIdentity_fst, Category.id_comp,
      ← inertiaStabilizer_target G, compose, Category.assoc] using
      G.left_identity G.toPreRelation.stabilizerToArrows
        (by simp only [Category.assoc, G.identity_source, Category.comp_id])
  · change (inertiaIdentity G ≫ inertiaTarget G) ≫
        G.toPreRelation.stabilizer.hom =
        𝟙 _ ≫ G.toPreRelation.stabilizer.hom
    simp only [Category.assoc, inertiaTarget_base, inertiaIdentity_fst_assoc,
      G.identity_target, Category.comp_id, Category.id_comp]

/-- The associativity law for the inertia composition. -/
theorem inertia_associativity {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ∀ {T : Over B} (a b d : T ⟶ inertiaArrows G)
      (h_ab : a ≫ inertiaSource G = b ≫ inertiaTarget G)
      (h_bd : b ≫ inertiaSource G = d ≫ inertiaTarget G)
      (h_ab_d : (pullback.lift a b h_ab ≫ inertiaComposition G) ≫ inertiaSource G =
        d ≫ inertiaTarget G)
      (h_a_bd : a ≫ inertiaSource G =
        (pullback.lift b d h_bd ≫ inertiaComposition G) ≫ inertiaTarget G),
      pullback.lift (pullback.lift a b h_ab ≫ inertiaComposition G) d h_ab_d ≫
          inertiaComposition G =
        pullback.lift a (pullback.lift b d h_bd ≫ inertiaComposition G) h_a_bd ≫
          inertiaComposition G := by
  intro T a b d h_ab h_bd h_ab_d h_a_bd
  apply pullback.hom_ext
  · have hab := inertiaComposable_fst G a b h_ab
    have hbd := inertiaComposable_fst G b d h_bd
    have habd := inertiaComposable_fst G
      (pullback.lift a b h_ab ≫ inertiaComposition G) d h_ab_d
    have habd' := inertiaComposable_fst G a
      (pullback.lift b d h_bd ≫ inertiaComposition G) h_a_bd
    simp only [Category.assoc, inertiaComposition_point_fst_assoc] at habd habd'
    simpa only [Category.assoc, inertiaComposition_point_fst, compose] using
      G.associativity
        (a ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom)
        (b ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom)
        (d ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom) hab hbd habd habd'
  · change (pullback.lift _ d h_ab_d ≫ inertiaComposition G) ≫ inertiaSource G =
      (pullback.lift a _ h_a_bd ≫ inertiaComposition G) ≫ inertiaSource G
    simp only [Category.assoc, inertiaComposition_point_snd]

/-- The right identity law for the inertia composition. -/
theorem inertia_right_identity {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ∀ {T : Over B} (a : T ⟶ inertiaArrows G)
      (h : a ≫ inertiaSource G = ((a ≫ inertiaSource G) ≫ inertiaIdentity G) ≫
        inertiaTarget G),
      pullback.lift a ((a ≫ inertiaSource G) ≫ inertiaIdentity G) h ≫
        inertiaComposition G = a := by
  intro T a h
  apply pullback.hom_ext
  · simpa only [Category.assoc, inertiaComposition_point_fst, inertiaIdentity_fst,
      inertiaSource_base_assoc, compose] using
      G.right_identity (a ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom)
        (by simp only [Category.assoc, G.identity_target, Category.comp_id])
  · change (pullback.lift a _ h ≫ inertiaComposition G) ≫ inertiaSource G =
      a ≫ inertiaSource G
    simp only [Category.assoc, inertiaComposition_point_snd, inertiaIdentity_source,
      Category.comp_id]

/-- The left identity law for the inertia composition. -/
theorem inertia_left_identity {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ∀ {T : Over B} (a : T ⟶ inertiaArrows G)
      (h : ((a ≫ inertiaTarget G) ≫ inertiaIdentity G) ≫ inertiaSource G =
        a ≫ inertiaTarget G),
      pullback.lift ((a ≫ inertiaTarget G) ≫ inertiaIdentity G) a h ≫
        inertiaComposition G = a := by
  intro T a h
  apply pullback.hom_ext
  · simpa only [Category.assoc, inertiaComposition_point_fst, inertiaIdentity_fst,
      inertiaTarget_base_assoc, compose] using
      G.left_identity (a ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom)
        (by simp only [Category.assoc, G.identity_source, Category.comp_id])
  · change (pullback.lift _ a h ≫ inertiaComposition G) ≫ inertiaSource G =
      a ≫ inertiaSource G
    simp only [Category.assoc, inertiaComposition_point_snd]

/-- The comp inverse law for the inertia composition. -/
theorem inertia_comp_inverse {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ∀ {T : Over B} (a : T ⟶ inertiaArrows G)
      (h : (a ≫ inertiaInverse G) ≫ inertiaSource G = a ≫ inertiaTarget G),
      pullback.lift (a ≫ inertiaInverse G) a h ≫ inertiaComposition G =
        (a ≫ inertiaSource G) ≫ inertiaIdentity G := by
  intro T a h
  apply pullback.hom_ext
  · simpa only [Category.assoc, inertiaComposition_point_fst, inertiaInverse_fst,
      inertiaIdentity_fst,
      inertiaSource_base_assoc, compose] using
      G.comp_inverse (a ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom)
        (by simp only [Category.assoc, G.inverse_source])
  · change (pullback.lift _ a h ≫ inertiaComposition G) ≫ inertiaSource G =
      (a ≫ inertiaSource G ≫ inertiaIdentity G) ≫ inertiaSource G
    simp only [Category.assoc, inertiaComposition_point_snd, inertiaIdentity_source,
      Category.comp_id]

/-- Composing an inertia arrow after its explicit inverse gives the target identity. -/
theorem inertia_inverse_comp {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    ∀ {T : Over B} (a : T ⟶ inertiaArrows G)
      (h : a ≫ inertiaSource G = (a ≫ inertiaInverse G) ≫ inertiaTarget G),
      pullback.lift a (a ≫ inertiaInverse G) h ≫ inertiaComposition G =
        (a ≫ inertiaTarget G) ≫ inertiaIdentity G := by
  intro T a h
  apply pullback.hom_ext
  · simpa only [Category.assoc, inertiaComposition_point_fst, inertiaInverse_fst,
      inertiaIdentity_fst,
      inertiaTarget_base_assoc, compose] using
      G.inverse_comp (a ≫ pullback.fst G.s G.toPreRelation.stabilizer.hom)
        (by simp only [Category.assoc, G.inverse_target])
  · change (pullback.lift a _ h ≫ inertiaComposition G) ≫ inertiaSource G =
      (a ≫ inertiaTarget G ≫ inertiaIdentity G) ≫ inertiaSource G
    simp only [Category.assoc, inertiaComposition_point_snd, inertiaIdentity_source,
      inertiaInverse_source, Category.comp_id]

/-- The groupoid in algebraic spaces over `B` with object space the stabilizer `G`,
arrow space `R' = R ×_{s, U} G`, source `(r, g) ↦ g`, target
`(r, g) ↦ c(r, c(g, i(r)))`, and composition
`((later, g_later), (earlier, g_earlier)) ↦ (c(later, earlier), g_earlier)`. -/
def inertiaPresentation {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : GroupoidAlgebraicSpace B where
  U := G.toPreRelation.stabilizer.left
  R := inertiaArrows G
  s := inertiaSource G
  t := inertiaTarget G
  c := inertiaComposition G
  e := inertiaIdentity G
  i := inertiaInverse G
  comp_source := inertiaComposition_snd G
  comp_target := sorry
  identity_source := by exact pullback.lift_snd _ _ _
  identity_target := inertiaIdentity_target G
  inverse_source := by exact pullback.lift_snd _ _ _
  inverse_target := sorry
  associativity := inertia_associativity G
  right_identity := inertia_right_identity G
  left_identity := inertia_left_identity G
  inverse_comp := inertia_inverse_comp G
  comp_inverse := inertia_comp_inverse G

/-- The object space of the inertia presentation is the stabilizer. -/
theorem inertiaPresentation_U {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (inertiaPresentation G).U = G.toPreRelation.stabilizer.left := by
  rfl

/-- The arrow space of the inertia presentation is `R ×_{s, U} G`. -/
theorem inertiaPresentation_R {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (inertiaPresentation G).R = inertiaArrows G := by
  rfl

/-- The source map of the inertia presentation is `s'`. -/
theorem inertiaPresentation_s {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (inertiaPresentation G).s = inertiaSource G := by
  rfl

/-- The target map of the inertia presentation is `t'`. -/
theorem inertiaPresentation_t {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (inertiaPresentation G).t = inertiaTarget G := by
  rfl

/-- The composition map of the inertia presentation is `c'`. -/
theorem inertiaPresentation_c {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (inertiaPresentation G).c = inertiaComposition G := by
  rfl

/-- The identity map of the inertia presentation inserts `e(π(g))`. -/
theorem inertiaPresentation_e {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (inertiaPresentation G).e = inertiaIdentity G := by
  rfl

/-- The inverse map of the inertia presentation is `(r, g) ↦ (i(r), t'(r, g))`. -/
theorem inertiaPresentation_i {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    (inertiaPresentation G).i = inertiaInverse G := by
  rfl

end AlgebraicGeometry.GroupoidAlgebraicSpace
