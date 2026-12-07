module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.BaseChange

/-!
# Invariant base change of groupoids in algebraic spaces

An invariant morphism from the object space to an algebraic space gives a groupoid
over that space. Its base change, regarded over the original base, has a
pre-relation canonically isomorphic to the invariant base-changed pre-relation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

open AlgebraicSpace

private theorem over_preRelation_t {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : G.toPreRelation.t = G.t :=
  prod.lift_fst _ _

private theorem over_preRelation_s {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : G.toPreRelation.s = G.s :=
  prod.lift_snd _ _

/-- Triangle witnessing that the source map of `G` lies over `X` via `φ`. -/
private theorem overS_w {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    G.s.left ≫ φ.left = G.toPreRelation.t.left ≫ φ.left := by
  have h : G.t ≫ φ = G.s ≫ φ := by
    simpa only [PreRelation.IsInvariantHom, over_preRelation_t, over_preRelation_s] using hφ
  rw [over_preRelation_t]
  exact congrArg (fun k => k.left) h.symm

/-- Triangle witnessing that the target map of `G` lies over `X` via `φ`. -/
private theorem overT_w {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    G.t.left ≫ φ.left = G.toPreRelation.t.left ≫ φ.left := by
  rw [over_preRelation_t]

/-- Triangle witnessing that identity arrows of `G` lie over `X` via `φ`. -/
private theorem overE_w {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    G.e.left ≫ G.toPreRelation.t.left ≫ φ.left = φ.left := by
  rw [over_preRelation_t, ← Category.assoc]
  have h : G.e.left ≫ G.t.left = 𝟙 G.U.left :=
    congrArg (fun k => k.left) G.identity_target
  rw [h, Category.id_comp]

/-- Triangle witnessing that inversion of `G` lies over `X` via `φ`. -/
private theorem overI_w {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    G.i.left ≫ G.toPreRelation.t.left ≫ φ.left =
      G.toPreRelation.t.left ≫ φ.left := by
  rw [over_preRelation_t, ← Category.assoc]
  have h : G.i.left ≫ G.t.left = G.s.left :=
    congrArg (fun k => k.left) G.inverse_target
  rw [h]
  simpa only [over_preRelation_t] using overS_w G φ hφ

/-- The object space of `G`, regarded over `X` along an invariant morphism `φ`. -/
def overU {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) : Over X.left :=
  Over.mk φ.left

/-- The arrow space of `G`, regarded over `X` along an invariant morphism `φ`. -/
def overR {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) : Over X.left :=
  Over.mk (G.toPreRelation.t.left ≫ φ.left)

/-- The source map of `G`, as a morphism over `X`. -/
def overS {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    overR G φ ⟶ overU G φ :=
  Over.homMk G.s.left (by exact overS_w G φ hφ)

/-- The target map of `G`, as a morphism over `X`. -/
def overT {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    overR G φ ⟶ overU G φ :=
  Over.homMk G.t.left (by exact overT_w G φ hφ)

/-- The identity-arrow map of `G`, as a morphism over `X`. -/
def overE {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    overU G φ ⟶ overR G φ :=
  Over.homMk G.e.left (by exact overE_w G φ hφ)

/-- The inverse-arrow map of `G`, as a morphism over `X`. -/
def overI {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    overR G φ ⟶ overR G φ :=
  Over.homMk G.i.left (by exact overI_w G φ hφ)

set_option backward.isDefEq.respectTransparency false in
private theorem overComposable_fst_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) :
    ((PreservesPullback.iso (Over.forget X.left) (overS G φ hφ) (overT G φ hφ)).hom ≫
        (PreservesPullback.iso (Over.forget B) G.s G.t).inv) ≫
        (pullback.fst G.s G.t).left =
      (pullback.fst (overS G φ hφ) (overT G φ hφ)).left := by
  change _ ≫ (Over.forget B).map (pullback.fst G.s G.t) = _
  erw [Category.assoc, PreservesPullback.iso_inv_fst,
    PreservesPullback.iso_hom_fst (Over.forget X.left) (overS G φ hφ) (overT G φ hφ)]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem overComposable_snd_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) :
    ((PreservesPullback.iso (Over.forget X.left) (overS G φ hφ) (overT G φ hφ)).hom ≫
        (PreservesPullback.iso (Over.forget B) G.s G.t).inv) ≫
        (pullback.snd G.s G.t).left =
      (pullback.snd (overS G φ hφ) (overT G φ hφ)).left := by
  change _ ≫ (Over.forget B).map (pullback.snd G.s G.t) = _
  erw [Category.assoc, PreservesPullback.iso_inv_snd,
    PreservesPullback.iso_hom_snd (Over.forget X.left) (overS G φ hφ) (overT G φ hφ)]
  rfl

/-- Triangle witnessing that composition of `G` lies over `X` via `φ`. -/
private theorem overComposable_w {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) :
    ((PreservesPullback.iso (Over.forget X.left) (overS G φ hφ) (overT G φ hφ)).hom ≫
          (PreservesPullback.iso (Over.forget B) G.s G.t).inv ≫ G.c.left) ≫
        (overR G φ).hom =
      (pullback (overS G φ hφ) (overT G φ hφ)).hom := by
  have hc : G.c.left ≫ G.t.left = (pullback.fst G.s G.t).left ≫ G.t.left :=
    congrArg (fun k => k.left) G.comp_target
  change _ ≫ (G.toPreRelation.t.left ≫ φ.left) = _
  rw [over_preRelation_t]
  calc
    _ = (((PreservesPullback.iso (Over.forget X.left)
          (overS G φ hφ) (overT G φ hφ)).hom ≫
        (PreservesPullback.iso (Over.forget B) G.s G.t).inv) ≫
        (pullback.fst G.s G.t).left) ≫ G.t.left ≫ φ.left := by
      simp only [Category.assoc]
      rw [← Category.assoc G.c.left G.t.left φ.left, hc]
      simp only [Category.assoc]
    _ = (pullback.fst (overS G φ hφ) (overT G φ hφ)).left ≫
        G.t.left ≫ φ.left := by rw [overComposable_fst_left]
    _ = _ := by
      simpa only [overR, Over.mk_hom, over_preRelation_t] using
        (Over.w (pullback.fst (overS G φ hφ) (overT G φ hφ)))

/-- Composition of composable arrows of `G`, as a morphism over `X`. -/
def overComposable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    pullback (overS G φ hφ) (overT G φ hφ) ⟶ overR G φ :=
  Over.homMk
    ((PreservesPullback.iso (Over.forget X.left) (overS G φ hφ) (overT G φ hφ)).hom ≫
      (PreservesPullback.iso (Over.forget B) G.s G.t).inv ≫ G.c.left)
    (by exact overComposable_w G φ hφ)

private theorem overComposition_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) {T : Over X.left}
    (g : T.left ⟶ B) (a b : T ⟶ overR G φ) (a' b' : Over.mk g ⟶ G.R)
    (h : a ≫ overS G φ hφ = b ≫ overT G φ hφ)
    (h' : a' ≫ G.s = b' ≫ G.t) (ha : a.left = a'.left) (hb : b.left = b'.left) :
    (pullback.lift a b h ≫ overComposable G φ hφ).left =
      (pullback.lift a' b' h' ≫ G.c).left := by
  suffices hw :
      (pullback.lift a b h).left ≫
          ((PreservesPullback.iso (Over.forget X.left)
            (overS G φ hφ) (overT G φ hφ)).hom ≫
            (PreservesPullback.iso (Over.forget B) G.s G.t).inv) =
        (pullback.lift a' b' h').left by
    simpa only [overComposable, Over.homMk_left, Over.comp_left, Category.assoc] using
      congrArg (fun k => k ≫ G.c.left) hw
  apply PullbackCone.IsLimit.hom_ext
    (isLimitOfHasPullbackOfPreservesLimit (Over.forget B) G.s G.t)
  · change _ ≫ (pullback.fst G.s G.t).left =
      (pullback.lift a' b' h' ≫ pullback.fst G.s G.t).left
    rw [Category.assoc, overComposable_fst_left]
    change (pullback.lift a b h ≫
      pullback.fst (overS G φ hφ) (overT G φ hφ)).left = _
    rw [pullback.lift_fst, pullback.lift_fst, ha]
  · change _ ≫ (pullback.snd G.s G.t).left =
      (pullback.lift a' b' h' ≫ pullback.snd G.s G.t).left
    rw [Category.assoc, overComposable_snd_left]
    change (pullback.lift a b h ≫
      pullback.snd (overS G φ hφ) (overT G φ hφ)).left = _
    rw [pullback.lift_snd, pullback.lift_snd, hb]

private theorem overPoint_base {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) {T : Over X.left}
    (a b : T ⟶ overR G φ)
    (h : a ≫ overS G φ hφ = b ≫ overT G φ hφ) :
    b.left ≫ G.R.hom = a.left ≫ G.R.hom := by
  calc
    b.left ≫ G.R.hom = (b.left ≫ G.t.left) ≫ G.U.hom := by simp
    _ = (a.left ≫ G.s.left) ≫ G.U.hom := by
      rw [show a.left ≫ G.s.left = b.left ≫ G.t.left from
        congrArg (fun k => k.left) h]
    _ = a.left ≫ G.R.hom := by simp

/-- Regard a groupoid in algebraic spaces over `B` as a groupoid over `X` along an
invariant morphism `φ : U ⟶ X`. -/
def over {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    GroupoidAlgebraicSpace X.left where
  U := overU G φ
  R := overR G φ
  s := overS G φ hφ
  t := overT G φ hφ
  c := overComposable G φ hφ
  e := overE G φ hφ
  i := overI G φ hφ
  comp_source := by
    apply Over.OverMorphism.ext
    have hc : G.c.left ≫ G.s.left = (pullback.snd G.s G.t).left ≫ G.s.left :=
      congrArg (fun k => k.left) G.comp_source
    change _ ≫ G.s.left = (pullback.snd (overS G φ hφ) (overT G φ hφ)).left ≫ G.s.left
    simpa only [overComposable, Over.homMk_left, Category.assoc, hc] using
      congrArg (fun k => k ≫ G.s.left) (overComposable_snd_left G φ hφ)
  comp_target := by
    apply Over.OverMorphism.ext
    have hc : G.c.left ≫ G.t.left = (pullback.fst G.s G.t).left ≫ G.t.left :=
      congrArg (fun k => k.left) G.comp_target
    change _ ≫ G.t.left = (pullback.fst (overS G φ hφ) (overT G φ hφ)).left ≫ G.t.left
    simpa only [overComposable, Over.homMk_left, Category.assoc, hc] using
      congrArg (fun k => k ≫ G.t.left) (overComposable_fst_left G φ hφ)
  identity_source := by
    apply Over.OverMorphism.ext
    exact congrArg (fun k => k.left) G.identity_source
  identity_target := by
    apply Over.OverMorphism.ext
    exact congrArg (fun k => k.left) G.identity_target
  inverse_source := by
    apply Over.OverMorphism.ext
    exact congrArg (fun k => k.left) G.inverse_source
  inverse_target := by
    apply Over.OverMorphism.ext
    exact congrArg (fun k => k.left) G.inverse_target
  associativity := by
    intro T a b d h_ab h_bd h_ab_d h_a_bd
    let g := a.left ≫ G.R.hom
    let a' : Over.mk g ⟶ G.R := Over.homMk a.left rfl
    let b' : Over.mk g ⟶ G.R := Over.homMk b.left (overPoint_base G φ hφ a b h_ab)
    let d' : Over.mk g ⟶ G.R := Over.homMk d.left
      ((overPoint_base G φ hφ b d h_bd).trans (overPoint_base G φ hφ a b h_ab))
    have h_ab' : a' ≫ G.s = b' ≫ G.t := by
      ext1
      exact congrArg (fun k => k.left) h_ab
    have h_bd' : b' ≫ G.s = d' ≫ G.t := by
      ext1
      exact congrArg (fun k => k.left) h_bd
    have h_ab_d' : (pullback.lift a' b' h_ab' ≫ G.c) ≫ G.s = d' ≫ G.t := by
      simpa only [Category.assoc, G.comp_source, pullback.lift_snd_assoc] using h_bd'
    have h_a_bd' : a' ≫ G.s = (pullback.lift b' d' h_bd' ≫ G.c) ≫ G.t := by
      simpa only [Category.assoc, G.comp_target, pullback.lift_fst_assoc] using h_ab'
    have hc_ab := overComposition_left G φ hφ g a b a' b' h_ab h_ab' rfl rfl
    have hc_bd := overComposition_left G φ hφ g b d b' d' h_bd h_bd' rfl rfl
    ext1
    exact (overComposition_left G φ hφ g _ _ _ _ h_ab_d h_ab_d' hc_ab rfl).trans
      ((congrArg (fun k => k.left)
        (G.associativity a' b' d' h_ab' h_bd' h_ab_d' h_a_bd')).trans
        (overComposition_left G φ hφ g a (pullback.lift b d h_bd ≫ overComposable G φ hφ)
          a' (pullback.lift b' d' h_bd' ≫ G.c) h_a_bd h_a_bd' rfl hc_bd).symm)
  right_identity := by
    intro T a h
    let a' : Over.mk (a.left ≫ G.R.hom) ⟶ G.R := Over.homMk a.left rfl
    have h' : a' ≫ G.s = ((a' ≫ G.s) ≫ G.e) ≫ G.t := by
      simp [Category.assoc, G.identity_target]
    ext1
    rw [overComposition_left G φ hφ (a.left ≫ G.R.hom)
      a ((a ≫ overS G φ hφ) ≫ overE G φ hφ) a' ((a' ≫ G.s) ≫ G.e) h h' rfl rfl]
    exact congrArg (fun k => k.left) (G.right_identity a' h')
  left_identity := by
    intro T a h
    let a' : Over.mk (a.left ≫ G.R.hom) ⟶ G.R := Over.homMk a.left rfl
    have h' : ((a' ≫ G.t) ≫ G.e) ≫ G.s = a' ≫ G.t := by
      simp [Category.assoc, G.identity_source]
    ext1
    rw [overComposition_left G φ hφ (a.left ≫ G.R.hom)
      ((a ≫ overT G φ hφ) ≫ overE G φ hφ) a ((a' ≫ G.t) ≫ G.e) a' h h' rfl rfl]
    exact congrArg (fun k => k.left) (G.left_identity a' h')
  inverse_comp := by
    intro T a h
    let a' : Over.mk (a.left ≫ G.R.hom) ⟶ G.R := Over.homMk a.left rfl
    have h' : a' ≫ G.s = (a' ≫ G.i) ≫ G.t := by
      simp [Category.assoc, G.inverse_target]
    ext1
    rw [overComposition_left G φ hφ (a.left ≫ G.R.hom)
      a (a ≫ overI G φ hφ) a' (a' ≫ G.i) h h' rfl rfl]
    exact congrArg (fun k => k.left) (G.inverse_comp a' h')
  comp_inverse := by
    intro T a h
    let a' : Over.mk (a.left ≫ G.R.hom) ⟶ G.R := Over.homMk a.left rfl
    have h' : (a' ≫ G.i) ≫ G.s = a' ≫ G.t := by
      simp [Category.assoc, G.inverse_source]
    ext1
    rw [overComposition_left G φ hφ (a.left ≫ G.R.hom)
      (a ≫ overI G φ hφ) a (a' ≫ G.i) a' h h' rfl rfl]
    exact congrArg (fun k => k.left) (G.comp_inverse a' h')

/-- The object space of `G.over φ hφ` is `U` with structure map `φ`. -/
theorem over_U {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    (over G φ hφ).U = Over.mk φ.left := rfl

/-- The arrow space of `G.over φ hφ` is `R` with structure map `t ≫ φ`. -/
theorem over_R {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    (over G φ hφ).R = Over.mk (G.toPreRelation.t.left ≫ φ.left) := rfl

/-- The source map of `G.over φ hφ` has left component `G.s`. -/
theorem over_s {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    (over G φ hφ).s = overS G φ hφ := rfl

/-- The target map of `G.over φ hφ` has left component `G.t`. -/
theorem over_t {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    (over G φ hφ).t = overT G φ hφ := rfl

/-- The composition map of `G.over φ hφ` is the comparison of composable arrows over `X`
followed by `G.c`. -/
theorem over_c {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    (over G φ hφ).c = overComposable G φ hφ := rfl

/-- The identity map of `G.over φ hφ` has left component `G.e`. -/
theorem over_e {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    (over G φ hφ).e = overE G φ hφ := rfl

/-- The inverse map of `G.over φ hφ` has left component `G.i`. -/
theorem over_i {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    {X : Over B} (φ : G.U ⟶ X) (hφ : G.toPreRelation.IsInvariantHom φ) :
    (over G φ hφ).i = overI G φ hφ := rfl

/-- Triangle witnessing that the object space of the transported base-changed
groupoid has the same structure morphism as `U' = pullback φ f`. -/
private theorem changeBase_over_UIso_w {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X X' : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    (PreservesPullback.iso (Over.forget B) φ f).inv ≫ (pullback φ f).hom =
      (changeBase X'.hom (baseChange f.left (over G φ hφ))).U.hom := by
  change (PreservesPullback.iso (Over.forget B) φ f).inv ≫ (pullback φ f).hom =
    pullback.snd φ.left f.left ≫ X'.hom
  rw [← Over.w (pullback.snd φ f)]
  exact PreservesPullback.iso_inv_snd_assoc (Over.forget B) φ f X'.hom

/-- Canonical identification of the object space of
`changeBase X'.hom (baseChange f.left (over G φ hφ))` with `U' = pullback φ f`. -/
def changeBase_over_UIso {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X X' : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    (changeBase X'.hom (baseChange f.left (over G φ hφ))).U ≅ pullback φ f :=
  Over.isoMk (PreservesPullback.iso (Over.forget B) φ f).symm
    (by exact changeBase_over_UIso_w G φ hφ f)

/-- Triangle witnessing that the arrow space of the transported base-changed
groupoid has the same structure morphism as `R' = pullback (t ≫ φ) f`. -/
private theorem changeBase_over_RIso_w {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X X' : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    (PreservesPullback.iso (Over.forget B) (G.toPreRelation.t ≫ φ) f).inv ≫
        (G.toPreRelation.baseChange hφ f).left.hom =
      (changeBase X'.hom (baseChange f.left (over G φ hφ))).R.hom := by
  change (PreservesPullback.iso (Over.forget B) (G.toPreRelation.t ≫ φ) f).inv ≫
      (pullback (G.toPreRelation.t ≫ φ) f).hom =
    pullback.snd (G.toPreRelation.t ≫ φ).left f.left ≫ X'.hom
  rw [← Over.w (pullback.snd (G.toPreRelation.t ≫ φ) f)]
  exact PreservesPullback.iso_inv_snd_assoc (Over.forget B) (G.toPreRelation.t ≫ φ) f X'.hom

/-- Canonical identification of the arrow space of
`changeBase X'.hom (baseChange f.left (over G φ hφ))` with the source of the
invariant base change. -/
def changeBase_over_RIso {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X X' : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    (changeBase X'.hom (baseChange f.left (over G φ hφ))).R ≅
      (G.toPreRelation.baseChange hφ f).left :=
  Over.isoMk
    (PreservesPullback.iso (Over.forget B) (G.toPreRelation.t ≫ φ) f).symm
    (by exact changeBase_over_RIso_w G φ hφ f)

private theorem changeBase_over_projection {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X X' : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) (f : X' ⟶ X)
    (a : G.R ⟶ G.U) (aX : overR G φ ⟶ overU G φ) (ha : aX.left = a.left)
    (a' : (G.toPreRelation.baseChange hφ f).left ⟶ pullback φ f)
    (hf : a' ≫ pullback.fst φ f = pullback.fst (G.toPreRelation.t ≫ φ) f ≫ a)
    (hs : a' ≫ pullback.snd φ f = pullback.snd (G.toPreRelation.t ≫ φ) f) :
    (changeBase_over_RIso G φ hφ f).hom ≫ a' =
      (Over.map X'.hom).map ((Over.pullback f.left).map aX) ≫
        (changeBase_over_UIso G φ hφ f).hom := by
  have hw :
      (pullback.fst (G.toPreRelation.t.left ≫ φ.left) f.left ≫ aX.left) ≫ φ.left =
        pullback.snd (G.toPreRelation.t.left ≫ φ.left) f.left ≫ f.left := by
    rw [Category.assoc, show aX.left ≫ φ.left = G.toPreRelation.t.left ≫ φ.left from
      Over.w aX]
    exact pullback.condition
  apply pullback.hom_ext
  · simp only [Category.assoc, hf]
    apply Over.OverMorphism.ext
    change (PreservesPullback.iso (Over.forget B) (G.toPreRelation.t ≫ φ) f).inv ≫
        (pullback.fst (G.toPreRelation.t ≫ φ) f).left ≫ a.left =
      ((Over.pullback f.left).map aX).left ≫
        (PreservesPullback.iso (Over.forget B) φ f).inv ≫ (pullback.fst φ f).left
    erw [PreservesPullback.iso_inv_fst_assoc, PreservesPullback.iso_inv_fst]
    change pullback.fst (G.toPreRelation.t.left ≫ φ.left) f.left ≫ a.left =
      pullback.lift _ _ hw ≫ pullback.fst φ.left f.left
    rw [pullback.lift_fst, ha]
  · simp only [Category.assoc, hs]
    apply Over.OverMorphism.ext
    change (PreservesPullback.iso (Over.forget B) (G.toPreRelation.t ≫ φ) f).inv ≫
        (pullback.snd (G.toPreRelation.t ≫ φ) f).left =
      ((Over.pullback f.left).map aX).left ≫
        (PreservesPullback.iso (Over.forget B) φ f).inv ≫ (pullback.snd φ f).left
    erw [PreservesPullback.iso_inv_snd, PreservesPullback.iso_inv_snd]
    change pullback.snd (G.toPreRelation.t.left ≫ φ.left) f.left =
      pullback.lift _ _ hw ≫ pullback.snd φ.left f.left
    rw [pullback.lift_snd]

/-- Triangle witnessing that `changeBase_over_RIso` identifies the transported
groupoid pre-relation with the invariant base change. -/
private theorem toPreRelation_over_baseChange_w {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X X' : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    (changeBase_over_RIso G φ hφ f).hom ≫
        (G.toPreRelation.baseChange hφ f).hom =
      ((Over.map
        (prod.map (changeBase_over_UIso G φ hφ f).hom
          (changeBase_over_UIso G φ hφ f).hom)).obj
      (changeBase X'.hom (baseChange f.left (over G φ hφ))).toPreRelation).hom := by
  change (changeBase_over_RIso G φ hφ f).hom ≫
      (G.toPreRelation.baseChange hφ f).hom =
    prod.lift (changeBase X'.hom (baseChange f.left (over G φ hφ))).t
        (changeBase X'.hom (baseChange f.left (over G φ hφ))).s ≫
      prod.map (changeBase_over_UIso G φ hφ f).hom (changeBase_over_UIso G φ hφ f).hom
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst, prod.lift_fst_assoc]
    change (changeBase_over_RIso G φ hφ f).hom ≫
        (G.toPreRelation.baseChange hφ f).t = _
    apply changeBase_over_projection G φ hφ f G.t (overT G φ hφ) rfl
    · rw [← over_preRelation_t G, PreRelation.baseChange_t]
      exact pullback.lift_fst _ _ _
    · rw [PreRelation.baseChange_t]
      simp only [Cofork.baseChangeLeft, PreRelation.cofork, Cofork.π_ofπ,
        pullback.map, pullback.lift_snd, Category.comp_id]
  · simp only [Category.assoc, prod.map_snd, prod.lift_snd_assoc]
    change (changeBase_over_RIso G φ hφ f).hom ≫
        (G.toPreRelation.baseChange hφ f).s = _
    apply changeBase_over_projection G φ hφ f G.s (overS G φ hφ) rfl
    · rw [← over_preRelation_s G, PreRelation.baseChange_s]
      exact pullback.lift_fst _ _ _
    · rw [PreRelation.baseChange_s]
      simp only [Cofork.baseChangeRight, PreRelation.cofork, Cofork.π_ofπ,
        pullback.map, pullback.lift_snd, Category.comp_id]

/-- The underlying pre-relation of the base change of `G.over` along
`X' ⟶ X`, after transport to `Over B` by `Over.map X'.hom`, is canonically
isomorphic in `Over ((pullback φ f) ⨯ (pullback φ f))` to the invariant base
change of `G.toPreRelation`. -/
def toPreRelation_over_baseChange {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X X' : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    (Over.map
        (prod.map (changeBase_over_UIso G φ hφ f).hom
          (changeBase_over_UIso G φ hφ f).hom)).obj
      (changeBase X'.hom (baseChange f.left (over G φ hφ))).toPreRelation ≅
      G.toPreRelation.baseChange hφ f :=
  Over.isoMk (changeBase_over_RIso G φ hφ f)
    (by exact toPreRelation_over_baseChange_w G φ hφ f)

/-- The comparison iso identifies defining maps of the two pre-relations. -/
theorem toPreRelation_over_baseChange_hom {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X X' : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    (toPreRelation_over_baseChange G φ hφ f).hom.left ≫
        (G.toPreRelation.baseChange hφ f).hom =
      ((Over.map
        (prod.map (changeBase_over_UIso G φ hφ f).hom
          (changeBase_over_UIso G φ hφ f).hom)).obj
      (changeBase X'.hom (baseChange f.left (over G φ hφ))).toPreRelation).hom := by
  exact Over.w (toPreRelation_over_baseChange G φ hφ f).hom

/-- The comparison iso identifies target projections of the two pre-relations. -/
theorem toPreRelation_over_baseChange_t {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X X' : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    (toPreRelation_over_baseChange G φ hφ f).hom.left ≫
        (G.toPreRelation.baseChange hφ f).t =
      AlgebraicSpace.PreRelation.t ((Over.map
        (prod.map (changeBase_over_UIso G φ hφ f).hom
          (changeBase_over_UIso G φ hφ f).hom)).obj
      (changeBase X'.hom (baseChange f.left (over G φ hφ))).toPreRelation) := by
  simpa only [PreRelation.t, Category.assoc] using
    congrArg (fun k => k ≫ prod.fst) (toPreRelation_over_baseChange_hom G φ hφ f)

/-- The comparison iso identifies source projections of the two pre-relations. -/
theorem toPreRelation_over_baseChange_s {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {X X' : Over B} (φ : G.U ⟶ X)
    (hφ : G.toPreRelation.IsInvariantHom φ) (f : X' ⟶ X) :
    (toPreRelation_over_baseChange G φ hφ f).hom.left ≫
        (G.toPreRelation.baseChange hφ f).s =
      AlgebraicSpace.PreRelation.s ((Over.map
        (prod.map (changeBase_over_UIso G φ hφ f).hom
          (changeBase_over_UIso G φ hφ f).hom)).obj
      (changeBase X'.hom (baseChange f.left (over G φ hφ))).toPreRelation) := by
  simpa only [PreRelation.s, Category.assoc] using
    congrArg (fun k => k ≫ prod.snd) (toPreRelation_over_baseChange_hom G φ hφ f)

end AlgebraicGeometry.GroupoidAlgebraicSpace
