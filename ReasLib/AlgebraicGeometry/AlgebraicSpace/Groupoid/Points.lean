module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid

/-!
# Scheme-valued points of a groupoid in algebraic spaces

This module constructs the contravariant groupoid-valued functor of scheme-valued
points of a groupoid in algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite AlgebraicSpace

noncomputable section

universe u

set_option maxHeartbeats 1000000 in
section

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- A morphism between two scheme-valued points of a groupoid in algebraic spaces. -/
structure SpacePointHom {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T : Over S} (x y : ofOver T ⟶ G.U.left) where
  /-- The underlying scheme-valued arrow. -/
  arrow : ofOver T ⟶ G.R.left
  /-- The arrow has source `x`. -/
  source : arrow ≫ G.s.left = x
  /-- The arrow has target `y`. -/
  target : arrow ≫ G.t.left = y

namespace SpacePointHom

/-- Construct a morphism of scheme-valued points from an arrow with specified endpoints. -/
def ofArrow {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y : ofOver T ⟶ G.U.left} (arrow : ofOver T ⟶ G.R.left)
    (source : arrow ≫ G.s.left = x) (target : arrow ≫ G.t.left = y) :
    G.SpacePointHom x y :=
  ⟨arrow, source, target⟩

/-- The underlying arrow of `ofArrow` is the supplied arrow. -/
theorem ofArrow_arrow {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T : Over S} {x y : ofOver T ⟶ G.U.left}
    (arrow : ofOver T ⟶ G.R.left) (source : arrow ≫ G.s.left = x)
    (target : arrow ≫ G.t.left = y) :
    (ofArrow arrow source target).arrow = arrow := by
  rfl

/-- The endpoint equations of a morphism constructed by `ofArrow`. -/
theorem ofArrow_spec {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T : Over S} {x y : ofOver T ⟶ G.U.left}
    (arrow : ofOver T ⟶ G.R.left) (source : arrow ≫ G.s.left = x)
    (target : arrow ≫ G.t.left = y) :
    (ofArrow arrow source target).arrow ≫ G.s.left = x ∧
      (ofArrow arrow source target).arrow ≫ G.t.left = y := by
  exact ⟨source, target⟩

/-- Morphisms of scheme-valued points with the same underlying arrow are equal. -/
theorem ext {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y : ofOver T ⟶ G.U.left} {f g : G.SpacePointHom x y}
    (h : f.arrow = g.arrow) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Equality of endpoints and underlying arrows gives heterogeneous equality. -/
private theorem hext {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)]
    {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B} {T : Over S}
    {x y x' y' : ofOver T ⟶ G.U.left}
    (f : G.SpacePointHom x y) (g : G.SpacePointHom x' y')
    (hx : x = x') (hy : y = y') (h : f.arrow = g.arrow) : HEq f g := by
  cases hx
  cases hy
  exact heq_of_eq (ext h)

/-- The endpoint equations for the identity morphism of a scheme-valued point. -/
theorem id_endpoints {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T : Over S} (x : ofOver T ⟶ G.U.left) :
    (x ≫ G.e.left) ≫ G.s.left = x ∧ (x ≫ G.e.left) ≫ G.t.left = x := by
  have hs := congrArg (fun k : G.U ⟶ G.U => k.left) G.identity_source
  have ht := congrArg (fun k : G.U ⟶ G.U => k.left) G.identity_target
  constructor
  · simpa only [Category.assoc, Over.comp_left, Over.id_left, Category.comp_id] using
      congrArg (fun k => x ≫ k) hs
  · simpa only [Category.assoc, Over.comp_left, Over.id_left, Category.comp_id] using
      congrArg (fun k => x ≫ k) ht

/-- The two lifted arrows used to define a composite have the same base map. -/
theorem compArrow_over {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T : Over S}
    {x y z : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y)
    (g : G.SpacePointHom y z) : g.arrow ≫ G.R.hom = f.arrow ≫ G.R.hom := by
  calc
    g.arrow ≫ G.R.hom = (g.arrow ≫ G.s.left) ≫ G.U.hom := by
      simp only [Category.assoc, G.s.w]
    _ = y ≫ G.U.hom := by rw [g.source]
    _ = (f.arrow ≫ G.t.left) ≫ G.U.hom := by rw [f.target]
    _ = f.arrow ≫ G.R.hom := by simp only [Category.assoc, G.t.w]

/-- The lifted arrows used to define a composite are composable in the groupoid over `B`. -/
theorem compArrow_compatible {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T : Over S}
    {x y z : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y)
    (g : G.SpacePointHom y z) :
    (Over.homMk g.arrow (compArrow_over f g) :
      Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R) ≫ G.s =
      (Over.homMk f.arrow rfl : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R) ≫ G.t := by
  apply Over.OverMorphism.ext
  change g.arrow ≫ G.s.left = f.arrow ≫ G.t.left
  exact g.source.trans f.target.symm

/-- The composite arrow of two composable scheme-valued morphisms. -/
def compArrow {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y z : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y)
    (g : G.SpacePointHom y z) : ofOver T ⟶ G.R.left :=
  let later : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R :=
    Over.homMk g.arrow (compArrow_over f g)
  let earlier : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R := Over.homMk f.arrow rfl
  (G.compose later earlier (compArrow_compatible f g)).left

/-- Compute the composite using any lifts of its arrows to the same base map. -/
private theorem compArrow_eq_compose {S : Scheme.{u}}
    [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T : Over S}
    {x y z : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y)
    (g : G.SpacePointHom y z) {k : ofOver T ⟶ B}
    (a b : Over.mk k ⟶ G.R) (hab : a ≫ G.s = b ≫ G.t)
    (ha : a.left = g.arrow) (hb : b.left = f.arrow) :
    compArrow f g = (G.compose a b hab).left := by
  have hf : f.arrow ≫ G.R.hom = k := by
    rw [← hb]
    exact b.w
  cases hf
  have ha' : a = Over.homMk g.arrow (compArrow_over f g) := by
    apply Over.OverMorphism.ext
    exact ha
  have hb' : b = Over.homMk f.arrow rfl := by
    apply Over.OverMorphism.ext
    exact hb
  subst a
  subst b
  rfl

/-- The endpoint equations for the composite of two scheme-valued morphisms. -/
theorem comp_endpoints {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T : Over S}
    {x y z : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y)
    (g : G.SpacePointHom y z) :
    compArrow f g ≫ G.s.left = x ∧ compArrow f g ≫ G.t.left = z := by
  let later : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R :=
    Over.homMk g.arrow (compArrow_over f g)
  let earlier : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R := Over.homMk f.arrow rfl
  have hs := G.compose_source later earlier (compArrow_compatible f g)
  have ht := G.compose_target later earlier (compArrow_compatible f g)
  constructor
  · calc
      compArrow f g ≫ G.s.left = f.arrow ≫ G.s.left := by
        convert congrArg (fun k : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.U => k.left) hs using 1 <;>
          simp [compArrow, later, earlier] <;> rfl
      _ = x := f.source
  · calc
      compArrow f g ≫ G.t.left = g.arrow ≫ G.t.left := by
        convert congrArg (fun k : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.U => k.left) ht using 1 <;>
          simp [compArrow, later, earlier] <;> rfl
      _ = z := g.target

/-- The identity morphism of a scheme-valued point is induced by the identity-arrow map. -/
def id {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} (x : ofOver T ⟶ G.U.left) : G.SpacePointHom x x where
  arrow := x ≫ G.e.left
  source := (id_endpoints (G := G) x).1
  target := (id_endpoints (G := G) x).2

/-- The composite of two morphisms of scheme-valued points. -/
def comp {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y z : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y)
    (g : G.SpacePointHom y z) : G.SpacePointHom x z where
  arrow := compArrow f g
  source := (comp_endpoints f g).1
  target := (comp_endpoints f g).2

/-- The endpoint equations for the inverse of a scheme-valued morphism. -/
theorem inv_endpoints {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T : Over S}
    {x y : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y) :
    (f.arrow ≫ G.i.left) ≫ G.s.left = y ∧
      (f.arrow ≫ G.i.left) ≫ G.t.left = x := by
  have hs : G.i.left ≫ G.s.left = G.t.left := by
    simpa only [Over.comp_left] using
      congrArg (fun k : G.R ⟶ G.U => k.left) G.inverse_source
  have ht : G.i.left ≫ G.t.left = G.s.left := by
    simpa only [Over.comp_left] using
      congrArg (fun k : G.R ⟶ G.U => k.left) G.inverse_target
  constructor
  · calc
      (f.arrow ≫ G.i.left) ≫ G.s.left = f.arrow ≫ (G.i.left ≫ G.s.left) := by
        simp only [Category.assoc]
      _ = f.arrow ≫ G.t.left := by rw [hs]
      _ = y := f.target
  · calc
      (f.arrow ≫ G.i.left) ≫ G.t.left = f.arrow ≫ (G.i.left ≫ G.t.left) := by
        simp only [Category.assoc]
      _ = f.arrow ≫ G.s.left := by rw [ht]
      _ = x := f.source

/-- The inverse of a morphism of scheme-valued points is induced by the inverse-arrow map. -/
def inv {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y) :
    G.SpacePointHom y x where
  arrow := f.arrow ≫ G.i.left
  source := (inv_endpoints f).1
  target := (inv_endpoints f).2

/-- The identity law for composition of scheme-valued morphisms. -/
theorem id_comp {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y) :
    comp (id x) f = f := by
  apply ext
  change compArrow (id x) f = f.arrow
  let later : Over.mk ((id x).arrow ≫ G.R.hom) ⟶ G.R :=
    Over.homMk f.arrow (compArrow_over (id x) f)
  let earlier : Over.mk ((id x).arrow ≫ G.R.hom) ⟶ G.R :=
    Over.homMk (id x).arrow rfl
  have he_t : G.e.left ≫ G.t.left = 𝟙 G.U.left := by
    simpa only [Over.comp_left, Over.id_left] using
      congrArg (fun k : G.U ⟶ G.U => k.left) G.identity_target
  have h_id : later ≫ G.s = ((later ≫ G.s) ≫ G.e) ≫ G.t := by
    apply Over.OverMorphism.ext
    change later.left ≫ G.s.left = ((later.left ≫ G.s.left) ≫ G.e.left) ≫ G.t.left
    simp [Category.assoc, he_t]
  have h_earlier : ((later ≫ G.s) ≫ G.e) = earlier := by
    apply Over.OverMorphism.ext
    have hsource_e := congrArg (fun k => k ≫ G.e.left) f.source
    convert hsource_e using 1 <;> simp [later, earlier, id, Category.assoc] <;> rfl
  have hright := G.right_identity later h_id
  have hcomp : compArrow (id x) f =
      (G.compose later earlier (compArrow_compatible (id x) f)).left := rfl
  have hright' : (G.compose later earlier (compArrow_compatible (id x) f)).left = f.arrow := by
    convert congrArg (fun k : Over.mk ((id x).arrow ≫ G.R.hom) ⟶ G.R => k.left) hright using 1 <;>
      simp [GroupoidAlgebraicSpace.compose, h_earlier, later, earlier]
  exact hcomp.trans hright'

/-- The right identity law for composition of scheme-valued morphisms. -/
theorem comp_id {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y) :
    comp f (id y) = f := by
  apply ext
  change compArrow f (id y) = f.arrow
  let later : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R :=
    Over.homMk (id y).arrow (compArrow_over f (id y))
  let earlier : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R := Over.homMk f.arrow rfl
  have he_s : G.e.left ≫ G.s.left = 𝟙 G.U.left := by
    simpa only [Over.comp_left, Over.id_left] using
      congrArg (fun k : G.U ⟶ G.U => k.left) G.identity_source
  have h_id : ((earlier ≫ G.t) ≫ G.e) ≫ G.s = earlier ≫ G.t := by
    apply Over.OverMorphism.ext
    change (((earlier.left ≫ G.t.left) ≫ G.e.left) ≫ G.s.left) =
      earlier.left ≫ G.t.left
    simp [Category.assoc, he_s]
  have h_later : ((earlier ≫ G.t) ≫ G.e) = later := by
    apply Over.OverMorphism.ext
    have htarget_e := congrArg (fun k => k ≫ G.e.left) f.target
    convert htarget_e using 1 <;> simp [later, earlier, id, Category.assoc] <;> rfl
  have hleft := G.left_identity earlier h_id
  have hcomp : compArrow f (id y) =
      (G.compose later earlier (compArrow_compatible f (id y))).left := rfl
  have hleft' : (G.compose later earlier (compArrow_compatible f (id y))).left = f.arrow := by
    convert congrArg (fun k : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R => k.left) hleft using 1 <;>
      simp [GroupoidAlgebraicSpace.compose, h_later, later, earlier]
  exact hcomp.trans hleft'

/-- Associativity of composition of scheme-valued morphisms. -/
theorem assoc {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y z w : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y)
    (g : G.SpacePointHom y z) (h : G.SpacePointHom z w) :
    comp (comp f g) h = comp f (comp g h) := by
  apply ext
  change compArrow (comp f g) h = compArrow f (comp g h)
  let d : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R := Over.homMk f.arrow rfl
  let b : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R :=
    Over.homMk g.arrow (compArrow_over f g)
  let a : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R :=
    Over.homMk h.arrow ((compArrow_over g h).trans (compArrow_over f g))
  have hbd : b ≫ G.s = d ≫ G.t := compArrow_compatible f g
  have hab : a ≫ G.s = b ≫ G.t := by
    apply Over.OverMorphism.ext
    exact h.source.trans g.target.symm
  have hab_d : G.compose a b hab ≫ G.s = d ≫ G.t := by
    rw [G.compose_source]
    exact hbd
  have ha_bd : a ≫ G.s = G.compose b d hbd ≫ G.t := by
    rw [G.compose_target]
    exact hab
  have hbd_left : (G.compose b d hbd).left = (comp f g).arrow :=
    (compArrow_eq_compose f g b d hbd rfl rfl).symm
  have hab_left : (G.compose a b hab).left = (comp g h).arrow :=
    (compArrow_eq_compose g h a b hab rfl rfl).symm
  have hassoc := congrArg
    (fun k : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R => k.left)
    (G.associativity a b d hab hbd hab_d ha_bd).symm
  exact (compArrow_eq_compose (comp f g) h a (G.compose b d hbd) ha_bd rfl hbd_left).trans
    (hassoc.trans
      (compArrow_eq_compose f (comp g h) (G.compose a b hab) d hab_d hab_left rfl).symm)

/-- Composition with an inverse on the left yields the identity. -/
theorem inv_comp {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y) :
    comp (inv f) f = id y := by
  apply ext
  change compArrow (inv f) f = (id y).arrow
  let later : Over.mk ((inv f).arrow ≫ G.R.hom) ⟶ G.R :=
    Over.homMk f.arrow (compArrow_over (inv f) f)
  let earlier : Over.mk ((inv f).arrow ≫ G.R.hom) ⟶ G.R :=
    Over.homMk (inv f).arrow rfl
  have hi_t : G.i.left ≫ G.t.left = G.s.left := by
    simpa only [Over.comp_left] using
      congrArg (fun k : G.R ⟶ G.U => k.left) G.inverse_target
  have hcompat : later ≫ G.s = (later ≫ G.i) ≫ G.t := by
    apply Over.OverMorphism.ext
    change later.left ≫ G.s.left = (later.left ≫ G.i.left) ≫ G.t.left
    simp [Category.assoc, hi_t]
  have h_earlier : later ≫ G.i = earlier := by
    apply Over.OverMorphism.ext
    rfl
  have hinv := G.inverse_comp later hcompat
  have hcomp : compArrow (inv f) f =
      (G.compose later earlier (compArrow_compatible (inv f) f)).left := rfl
  have hcomp' : (G.compose later earlier (compArrow_compatible (inv f) f)).left =
      (G.compose later (later ≫ G.i) hcompat).left := by
    cases h_earlier
    rfl
  have hinv' : (G.compose later (later ≫ G.i) hcompat).left =
      (id y).arrow := by
    have hleft := congrArg (fun k : Over.mk ((inv f).arrow ≫ G.R.hom) ⟶ G.R => k.left) hinv
    convert hleft using 1
    · simp [GroupoidAlgebraicSpace.compose, id, later, earlier, Category.assoc]
    · convert (congrArg (fun k => k ≫ G.e.left) f.target).symm using 1 <;>
        simp [later, id, Category.assoc] <;> rfl
  exact hcomp.trans (hcomp'.trans hinv')

/-- Composition with an inverse on the right yields the identity. -/
theorem comp_inv {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T : Over S} {x y : ofOver T ⟶ G.U.left} (f : G.SpacePointHom x y) :
    comp f (inv f) = id x := by
  apply ext
  change compArrow f (inv f) = (id x).arrow
  let later : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R :=
    Over.homMk (inv f).arrow (compArrow_over f (inv f))
  let earlier : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R := Over.homMk f.arrow rfl
  have hi_s : G.i.left ≫ G.s.left = G.t.left := by
    simpa only [Over.comp_left] using
      congrArg (fun k : G.R ⟶ G.U => k.left) G.inverse_source
  have hcompat : ((earlier ≫ G.i) ≫ G.s) = earlier ≫ G.t := by
    apply Over.OverMorphism.ext
    change ((earlier.left ≫ G.i.left) ≫ G.s.left) = earlier.left ≫ G.t.left
    simp [Category.assoc, hi_s]
  have h_later : (earlier ≫ G.i) = later := by
    apply Over.OverMorphism.ext
    rfl
  have hinv := G.comp_inverse earlier hcompat
  have hcomp : compArrow f (inv f) =
      (G.compose later earlier (compArrow_compatible f (inv f))).left := rfl
  have hcomp' : (G.compose later earlier (compArrow_compatible f (inv f))).left =
      (G.compose (earlier ≫ G.i) earlier hcompat).left := by
    cases h_later
    rfl
  have hinv' : (G.compose (earlier ≫ G.i) earlier hcompat).left =
      (id x).arrow := by
    have hleft := congrArg (fun k : Over.mk (f.arrow ≫ G.R.hom) ⟶ G.R => k.left) hinv
    convert hleft using 1
    · simp [GroupoidAlgebraicSpace.compose, id, later, earlier, Category.assoc]
    · convert (congrArg (fun k => k ≫ G.e.left) f.source).symm using 1 <;>
        simp [earlier, id, Category.assoc] <;> rfl
  exact hcomp.trans (hcomp'.trans hinv')

/-- The endpoint equations for restriction of a pointwise morphism. -/
theorem restrict_endpoints {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T T' : Over S}
    {x y : ofOver T' ⟶ G.U.left} (f : T ⟶ T') (p : G.SpacePointHom x y) :
    (yoneda.map f ≫ p.arrow) ≫ G.s.left = yoneda.map f ≫ x ∧
      (yoneda.map f ≫ p.arrow) ≫ G.t.left = yoneda.map f ≫ y := by
  constructor
  · calc
      (yoneda.map f ≫ p.arrow) ≫ G.s.left = yoneda.map f ≫ (p.arrow ≫ G.s.left) := by
        simp only [Category.assoc]
      _ = yoneda.map f ≫ x := congrArg (fun k => yoneda.map f ≫ k) p.source
  · calc
      (yoneda.map f ≫ p.arrow) ≫ G.t.left = yoneda.map f ≫ (p.arrow ≫ G.t.left) := by
        simp only [Category.assoc]
      _ = yoneda.map f ≫ y := congrArg (fun k => yoneda.map f ≫ k) p.target

/-- Restriction of a pointwise morphism along a morphism of schemes over `S`. -/
def restrict {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {T T' : Over S} {x y : ofOver T' ⟶ G.U.left} (f : T ⟶ T')
    (p : G.SpacePointHom x y) :
    G.SpacePointHom (yoneda.map f ≫ x) (yoneda.map f ≫ y) where
  arrow := yoneda.map f ≫ p.arrow
  source := (restrict_endpoints f p).1
  target := (restrict_endpoints f p).2

/-- Restriction of a pointwise identity is the identity of the restricted point. -/
theorem restrict_id {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T T' : Over S} (f : T ⟶ T')
    (x : ofOver T' ⟶ G.U.left) : restrict f (id x) = id (yoneda.map f ≫ x) := by
  apply ext
  simp [restrict, id, Category.assoc]

/-- Restriction of a pointwise composite is the composite of the restrictions. -/
theorem restrict_comp {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T T' : Over S} (f : T ⟶ T')
    {x y z : ofOver T' ⟶ G.U.left} (p : G.SpacePointHom x y)
    (q : G.SpacePointHom y z) :
    restrict f (comp p q) = comp (restrict f p) (restrict f q) := by
  apply ext
  let j : ofOver T ⟶ ofOver T' := yoneda.map f
  change j ≫ compArrow p q = compArrow (restrict f p) (restrict f q)
  let a : Over.mk (p.arrow ≫ G.R.hom) ⟶ G.R :=
    Over.homMk q.arrow (compArrow_over p q)
  let b : Over.mk (p.arrow ≫ G.R.hom) ⟶ G.R := Over.homMk p.arrow rfl
  let v : Over.mk ((j ≫ p.arrow) ≫ G.R.hom) ⟶
      Over.mk (p.arrow ≫ G.R.hom) :=
    Over.homMk j (Category.assoc j p.arrow G.R.hom).symm
  have hab : a ≫ G.s = b ≫ G.t := compArrow_compatible p q
  have hv : (v ≫ a) ≫ G.s = (v ≫ b) ≫ G.t := by
    simpa only [Category.assoc] using congrArg (fun k => v ≫ k) hab
  have hcomp : v ≫ G.compose a b hab = G.compose (v ≫ a) (v ≫ b) hv := by
    unfold GroupoidAlgebraicSpace.compose
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
    · simp only [Category.assoc, pullback.lift_snd]
  rw [compArrow_eq_compose p q a b hab rfl rfl,
    compArrow_eq_compose (restrict f p) (restrict f q) (v ≫ a) (v ≫ b) hv rfl rfl]
  exact congrArg
    (fun k : Over.mk ((j ≫ p.arrow) ≫ G.R.hom) ⟶ G.R => k.left) hcomp

end SpacePointHom

/-- The explicit groupoid structure on the scheme-valued points of a groupoid in algebraic spaces. -/
@[reducible]
def spacePointGroupoid {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (T : Over S) :
    CategoryTheory.Groupoid.{u + 1, u + 1} (ofOver T ⟶ G.U.left) where
  Hom := fun x y ↦ G.SpacePointHom x y
  id := fun x ↦ SpacePointHom.id x
  comp := fun f g ↦ SpacePointHom.comp f g
  id_comp := fun f ↦ SpacePointHom.id_comp f
  comp_id := fun f ↦ SpacePointHom.comp_id f
  assoc := fun f g h ↦ SpacePointHom.assoc f g h
  inv := fun f ↦ SpacePointHom.inv f
  inv_comp := fun f ↦ SpacePointHom.inv_comp f
  comp_inv := fun f ↦ SpacePointHom.comp_inv f

/-- The bundled groupoid of scheme-valued points. -/
def spacePoints {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (T : Over S) : Grpd.{u + 1, u + 1} :=
  ⟨ofOver T ⟶ G.U.left, G.spacePointGroupoid T⟩

/-- The objects of `spacePoints G T` are the morphisms `ofOver T ⟶ G.U.left`. -/
theorem spacePoints_obj {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (T : Over S) :
    (G.spacePoints T : Type (u + 1)) = (ofOver T ⟶ G.U.left) := by
  rfl

/-- Restriction of scheme-valued point groupoids along a morphism over `S`. -/
def spacePointsMap {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T T' : Over S} (f : T ⟶ T') :
    G.spacePoints T' ⟶ G.spacePoints T where
  obj x := yoneda.map f ≫ x
  map p := SpacePointHom.restrict f p
  map_id x := SpacePointHom.restrict_id f x
  map_comp p q := SpacePointHom.restrict_comp f p q

/-- Restriction of point groupoids along an identity is the identity morphism. -/
theorem spacePointsMap_id {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T : Over S} :
    spacePointsMap G (𝟙 T) = 𝟙 (G.spacePoints T) := by
  apply Functor.hext
  · intro x
    change yoneda.map (𝟙 T) ≫ x = x
    simp
  · intro x y p
    apply SpacePointHom.hext
    · change yoneda.map (𝟙 T) ≫ x = x
      simp
    · change yoneda.map (𝟙 T) ≫ y = y
      simp
    · change yoneda.map (𝟙 T) ≫ p.arrow = p.arrow
      simp

/-- Restriction of point groupoids respects composition of morphisms over `S`. -/
theorem spacePointsMap_comp {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {T T' T'' : Over S} (f : T ⟶ T') (g : T' ⟶ T'') :
    spacePointsMap G (f ≫ g) = spacePointsMap G g ≫ spacePointsMap G f := by
  apply Functor.hext
  · intro x
    change yoneda.map (f ≫ g) ≫ x = yoneda.map f ≫ (yoneda.map g ≫ x)
    simp
  · intro x y p
    apply SpacePointHom.hext
    · change yoneda.map (f ≫ g) ≫ x = yoneda.map f ≫ (yoneda.map g ≫ x)
      simp
    · change yoneda.map (f ≫ g) ≫ y = yoneda.map f ≫ (yoneda.map g ≫ y)
      simp
    · change yoneda.map (f ≫ g) ≫ p.arrow = yoneda.map f ≫ (yoneda.map g ≫ p.arrow)
      simp

/-- Scheme-valued points form a contravariant functor to bundled groupoids. -/
def points {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    (Over S)ᵒᵖ ⥤ Grpd.{u + 1, u + 1} where
  obj T := G.spacePoints T.unop
  map f := spacePointsMap G f.unop
  map_id T := spacePointsMap_id (G := G) (T := T.unop)
  map_comp f g := spacePointsMap_comp g.unop f.unop

/-- The objects of the point groupoid over `T` are the morphisms `ofOver T ⟶ G.U.left`. -/
theorem points_obj {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (T : Over S) :
    (G.points.obj (op T) : Type (u + 1)) = (ofOver T ⟶ G.U.left) := by
  rfl

/-- Pullback of points along a morphism is given by precomposition with its Yoneda image. -/
theorem points_map_obj {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T T' : (Over S)ᵒᵖ} (f : T ⟶ T')
    (x : ofOver T.unop ⟶ G.U.left) :
    (G.points.map f).obj x = yoneda.map f.unop ≫ x := by
  rfl

/-- Pullback of a pointwise arrow along a base morphism is given by precomposition with its
Yoneda image. -/
theorem points_map_arrow {S : Scheme.{u}} [HasPullbacks (AlgebraicSpace S)] {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {T T' : (Over S)ᵒᵖ} (f : T ⟶ T')
    {x y : ofOver T.unop ⟶ G.U.left} (p : G.SpacePointHom x y) :
    ((G.points.map f).map p).arrow = yoneda.map f.unop ≫ p.arrow := by
  rfl

end AlgebraicGeometry.GroupoidAlgebraicSpace

end
