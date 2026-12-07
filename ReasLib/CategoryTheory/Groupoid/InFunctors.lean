module

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Groupoids in functors

This module bundles the object and arrow functors of a groupoid in functors on a
category, together with their structure maps and groupoid laws.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v w

namespace CategoryTheory

/-- A groupoid in functors on `C` consists of object and arrow functors, structure maps,
and groupoid laws. In `pullback s t`, the first projection is the later arrow and the
second projection is the earlier arrow. -/
structure GroupoidInFunctors (C : Type u) [Category.{v} C] where
  /-- The functor of objects. -/
  U : C ⥤ Type w
  /-- The functor of arrows. -/
  R : C ⥤ Type w
  /-- The source map. -/
  s : R ⟶ U
  /-- The target map. -/
  t : R ⟶ U
  /-- Composition of composable arrows. -/
  c : pullback s t ⟶ R
  /-- The identity-arrow map. -/
  e : U ⟶ R
  /-- The inverse-arrow map. -/
  i : R ⟶ R
  /-- The source of a composite is the source of its earlier arrow. -/
  comp_source : c ≫ s = pullback.snd s t ≫ s
  /-- The target of a composite is the target of its later arrow. -/
  comp_target : c ≫ t = pullback.fst s t ≫ t
  /-- Identity arrows have the specified source. -/
  identity_source : e ≫ s = 𝟙 U
  /-- Identity arrows have the specified target. -/
  identity_target : e ≫ t = 𝟙 U
  /-- Inversion exchanges source with target. -/
  inverse_source : i ≫ s = t
  /-- Inversion exchanges target with source. -/
  inverse_target : i ≫ t = s
  /-- Composition is associative on generalized arrows. -/
  associativity :
    ∀ {W : C ⥤ Type w} (a b d : W ⟶ R)
      (h_ab : a ≫ s = b ≫ t) (h_bd : b ≫ s = d ≫ t)
      (h_ab_d : (pullback.lift a b h_ab ≫ c) ≫ s = d ≫ t)
      (h_a_bd : a ≫ s = (pullback.lift b d h_bd ≫ c) ≫ t),
      pullback.lift (pullback.lift a b h_ab ≫ c) d h_ab_d ≫ c =
        pullback.lift a (pullback.lift b d h_bd ≫ c) h_a_bd ≫ c
  /-- Composing an arrow with the identity at its source does not change it. -/
  right_identity :
    ∀ {W : C ⥤ Type w} (a : W ⟶ R)
      (h : a ≫ s = ((a ≫ s) ≫ e) ≫ t),
      pullback.lift a ((a ≫ s) ≫ e) h ≫ c = a
  /-- Composing the identity at the target of an arrow with that arrow does not change it. -/
  left_identity :
    ∀ {W : C ⥤ Type w} (a : W ⟶ R)
      (h : ((a ≫ t) ≫ e) ≫ s = a ≫ t),
      pullback.lift ((a ≫ t) ≫ e) a h ≫ c = a
  /-- Composing an arrow after its inverse gives the identity at its target. -/
  inverse_comp :
    ∀ {W : C ⥤ Type w} (a : W ⟶ R)
      (h : a ≫ s = (a ≫ i) ≫ t),
      pullback.lift a (a ≫ i) h ≫ c = (a ≫ t) ≫ e
  /-- Composing the inverse of an arrow after it gives the identity at its source. -/
  comp_inverse :
    ∀ {W : C ⥤ Type w} (a : W ⟶ R)
      (h : (a ≫ i) ≫ s = a ≫ t),
      pullback.lift (a ≫ i) a h ≫ c = (a ≫ s) ≫ e

namespace GroupoidInFunctors

variable {C : Type u} [Category.{v} C]

/-- The first projection of the identity pullback has the source of the second projection. -/
private theorem discrete_comp_source (U : C ⥤ Type w) :
    pullback.fst (𝟙 U) (𝟙 U) ≫ 𝟙 U = pullback.snd (𝟙 U) (𝟙 U) ≫ 𝟙 U := by
  exact pullback.condition

/-- The first projection of the identity pullback preserves its target. -/
private theorem discrete_comp_target (U : C ⥤ Type w) :
    pullback.fst (𝟙 U) (𝟙 U) ≫ 𝟙 U = pullback.fst (𝟙 U) (𝟙 U) ≫ 𝟙 U := by
  rfl

/-- The identity natural transformation preserves the source of a discrete arrow. -/
private theorem discrete_identity_source (U : C ⥤ Type w) : 𝟙 U ≫ 𝟙 U = 𝟙 U := by
  simp

/-- The identity natural transformation preserves the target of a discrete arrow. -/
private theorem discrete_identity_target (U : C ⥤ Type w) : 𝟙 U ≫ 𝟙 U = 𝟙 U := by
  simp

/-- Inversion in a discrete groupoid exchanges source and target. -/
private theorem discrete_inverse_source (U : C ⥤ Type w) : 𝟙 U ≫ 𝟙 U = 𝟙 U := by
  simp

/-- Inversion in a discrete groupoid exchanges target and source. -/
private theorem discrete_inverse_target (U : C ⥤ Type w) : 𝟙 U ≫ 𝟙 U = 𝟙 U := by
  simp

/-- Composition through the first projection of the identity pullback is associative. -/
private theorem discrete_associativity (U : C ⥤ Type w) {W : C ⥤ Type w}
    (a b d : W ⟶ U) (h_ab : a ≫ 𝟙 U = b ≫ 𝟙 U) (h_bd : b ≫ 𝟙 U = d ≫ 𝟙 U)
    (h_ab_d : (pullback.lift a b h_ab ≫ pullback.fst (𝟙 U) (𝟙 U)) ≫ 𝟙 U = d ≫ 𝟙 U)
    (h_a_bd : a ≫ 𝟙 U = (pullback.lift b d h_bd ≫ pullback.fst (𝟙 U) (𝟙 U)) ≫ 𝟙 U) :
    pullback.lift (pullback.lift a b h_ab ≫ pullback.fst (𝟙 U) (𝟙 U)) d h_ab_d ≫
        pullback.fst (𝟙 U) (𝟙 U) =
      pullback.lift a (pullback.lift b d h_bd ≫ pullback.fst (𝟙 U) (𝟙 U)) h_a_bd ≫
        pullback.fst (𝟙 U) (𝟙 U) := by
  simp [pullback.lift_fst]

/-- Discrete arrows are unchanged by composition with their source identity. -/
private theorem discrete_right_identity (U : C ⥤ Type w) {W : C ⥤ Type w} (a : W ⟶ U)
    (h : a ≫ 𝟙 U = ((a ≫ 𝟙 U) ≫ 𝟙 U) ≫ 𝟙 U) :
    pullback.lift a ((a ≫ 𝟙 U) ≫ 𝟙 U) h ≫ pullback.fst (𝟙 U) (𝟙 U) = a := by
  simp [pullback.lift_fst]

/-- Discrete arrows are unchanged by composition with their target identity. -/
private theorem discrete_left_identity (U : C ⥤ Type w) {W : C ⥤ Type w} (a : W ⟶ U)
    (h : ((a ≫ 𝟙 U) ≫ 𝟙 U) ≫ 𝟙 U = a ≫ 𝟙 U) :
    pullback.lift ((a ≫ 𝟙 U) ≫ 𝟙 U) a h ≫ pullback.fst (𝟙 U) (𝟙 U) = a := by
  simp [pullback.lift_fst]

/-- A discrete arrow composed after its inverse is its target identity. -/
private theorem discrete_inverse_comp (U : C ⥤ Type w) {W : C ⥤ Type w} (a : W ⟶ U)
    (h : a ≫ 𝟙 U = (a ≫ 𝟙 U) ≫ 𝟙 U) :
    pullback.lift a (a ≫ 𝟙 U) h ≫ pullback.fst (𝟙 U) (𝟙 U) = (a ≫ 𝟙 U) ≫ 𝟙 U := by
  simp [pullback.lift_fst]

/-- The inverse of a discrete arrow composed after it is its source identity. -/
private theorem discrete_comp_inverse (U : C ⥤ Type w) {W : C ⥤ Type w} (a : W ⟶ U)
    (h : (a ≫ 𝟙 U) ≫ 𝟙 U = a ≫ 𝟙 U) :
    pullback.lift (a ≫ 𝟙 U) a h ≫ pullback.fst (𝟙 U) (𝟙 U) = (a ≫ 𝟙 U) ≫ 𝟙 U := by
  simp [pullback.lift_fst]

/-- The discrete groupoid in functors on a functor `U`. -/
def discrete (U : C ⥤ Type w) : GroupoidInFunctors.{u, v, w} C where
  U := U
  R := U
  s := 𝟙 U
  t := 𝟙 U
  c := pullback.fst (𝟙 U) (𝟙 U)
  e := 𝟙 U
  i := 𝟙 U
  comp_source := private discrete_comp_source U
  comp_target := private discrete_comp_target U
  identity_source := private discrete_identity_source U
  identity_target := private discrete_identity_target U
  inverse_source := private discrete_inverse_source U
  inverse_target := private discrete_inverse_target U
  associativity := private discrete_associativity U
  right_identity := private discrete_right_identity U
  left_identity := private discrete_left_identity U
  inverse_comp := private discrete_inverse_comp U
  comp_inverse := private discrete_comp_inverse U

/-- The object functor of the discrete groupoid is `U`. -/
theorem discrete_U (U : C ⥤ Type w) : (discrete U).U = U := by
  rfl

/-- The arrow functor of the discrete groupoid is `U`. -/
theorem discrete_R (U : C ⥤ Type w) : (discrete U).R = U := by
  rfl

/-- The source map of the discrete groupoid is the identity. -/
theorem discrete_s (U : C ⥤ Type w) : (discrete U).s = 𝟙 U := by
  rfl

/-- The target map of the discrete groupoid is the identity. -/
theorem discrete_t (U : C ⥤ Type w) : (discrete U).t = 𝟙 U := by
  rfl

/-- The composition map of the discrete groupoid is the first pullback projection. -/
theorem discrete_c (U : C ⥤ Type w) :
    (discrete U).c = pullback.fst (𝟙 U) (𝟙 U) := by
  rfl

/-- The identity map of the discrete groupoid is the identity. -/
theorem discrete_e (U : C ⥤ Type w) : (discrete U).e = 𝟙 U := by
  rfl

/-- The inverse map of the discrete groupoid is the identity. -/
theorem discrete_i (U : C ⥤ Type w) : (discrete U).i = 𝟙 U := by
  rfl

/-- Compose two generalized arrows whose source and target agree. -/
def compose (G : GroupoidInFunctors.{u, v, w} C) {W : C ⥤ Type w} (a b : W ⟶ G.R)
    (h : a ≫ G.s = b ≫ G.t) : W ⟶ G.R :=
  pullback.lift a b h ≫ G.c

/-- The source of a pointwise composite is the source of its earlier arrow. -/
theorem compose_source (G : GroupoidInFunctors.{u, v, w} C) {W : C ⥤ Type w} (a b : W ⟶ G.R)
    (h : a ≫ G.s = b ≫ G.t) : G.compose a b h ≫ G.s = b ≫ G.s := by
  simp [compose, Category.assoc, G.comp_source, pullback.lift_snd_assoc]

/-- The target of a pointwise composite is the target of its later arrow. -/
theorem compose_target (G : GroupoidInFunctors.{u, v, w} C) {W : C ⥤ Type w} (a b : W ⟶ G.R)
    (h : a ≫ G.s = b ≫ G.t) : G.compose a b h ≫ G.t = a ≫ G.t := by
  simp [compose, Category.assoc, G.comp_target, pullback.lift_fst_assoc]

/-- Compose two arrows in the evaluation at an object `T`. -/
def composePoints (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    (later earlier : G.R.obj T)
    (h : G.s.app T later = G.t.app T earlier) : G.R.obj T :=
  G.c.app T <|
    (pullbackObjIso G.s G.t T :
        (pullback G.s G.t).obj T ≅ pullback (G.s.app T) (G.t.app T)).inv <|
      (CategoryTheory.Limits.Types.pullbackIsoPullback (G.s.app T) (G.t.app T)).inv
        (⟨(later, earlier), h⟩ : Types.PullbackObj (G.s.app T) (G.t.app T))

private theorem exists_pullbackPoint {F H K : C ⥤ Type w} (f : F ⟶ K) (g : H ⟶ K)
    (T : C) (a : F.obj T) (b : H.obj T) (h : f.app T a = g.app T b) :
    ∃ p : (pullback f g).obj T,
      (pullback.fst f g).app T p = a ∧ (pullback.snd f g).app T p = b := by
  refine ⟨(pullbackObjIso f g T).inv ((Types.pullbackIsoPullback (f.app T) (g.app T)).inv
    (⟨(a, b), h⟩ : Types.PullbackObj (f.app T) (g.app T))), ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, pullbackObjIso_inv_comp_fst,
      ← ConcreteCategory.comp_apply, Types.pullbackIsoPullback_inv_fst]
    rfl
  · rw [← ConcreteCategory.comp_apply, pullbackObjIso_inv_comp_snd,
      ← ConcreteCategory.comp_apply, Types.pullbackIsoPullback_inv_snd]
    rfl

private theorem composePoints_eq_of_projections (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    (later earlier : G.R.obj T) (h : G.s.app T later = G.t.app T earlier)
    (p : (pullback G.s G.t).obj T)
    (hp : (pullback.fst G.s G.t).app T p = later)
    (hq : (pullback.snd G.s G.t).app T p = earlier) :
    G.composePoints T later earlier h = G.c.app T p := by
  have hx : (pullbackObjIso G.s G.t T).hom p =
      (Types.pullbackIsoPullback (G.s.app T) (G.t.app T)).inv
        (⟨(later, earlier), h⟩ : Types.PullbackObj (G.s.app T) (G.t.app T)) := by
    apply (Types.pullbackIsoPullback (G.s.app T) (G.t.app T)).toEquiv.injective
    change (Types.pullbackIsoPullback (G.s.app T) (G.t.app T)).hom
      ((pullbackObjIso G.s G.t T).hom p) =
      (Types.pullbackIsoPullback (G.s.app T) (G.t.app T)).hom
        ((Types.pullbackIsoPullback (G.s.app T) (G.t.app T)).inv
          (⟨(later, earlier), h⟩ : Types.PullbackObj (G.s.app T) (G.t.app T)))
    rw [Iso.inv_hom_id_apply]
    apply Subtype.ext
    apply Prod.ext
    · rw [Types.pullbackIsoPullback_hom_fst, ← ConcreteCategory.comp_apply,
        pullbackObjIso_hom_comp_fst]
      exact hp
    · rw [Types.pullbackIsoPullback_hom_snd, ← ConcreteCategory.comp_apply,
        pullbackObjIso_hom_comp_snd]
      exact hq
  unfold composePoints
  rw [← hx, Iso.hom_inv_id_apply]

private theorem composePoints_app (G : GroupoidInFunctors.{u, v, w} C) {W : C ⥤ Type w}
    (a b : W ⟶ G.R) (h : a ≫ G.s = b ≫ G.t) (T : C) (x : W.obj T) :
    G.composePoints T (a.app T x) (b.app T x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h T) x) = (G.compose a b h).app T x := by
  apply composePoints_eq_of_projections G T _ _ _ ((pullback.lift a b h).app T x)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst a b h) T) x
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd a b h) T) x

private theorem composePoints_naturality (G : GroupoidInFunctors.{u, v, w} C) {T T' : C}
    (transition : T ⟶ T') (later earlier : G.R.obj T)
    (h : G.s.app T later = G.t.app T earlier)
    (h' : G.s.app T' (G.R.map transition later) = G.t.app T' (G.R.map transition earlier)) :
    G.R.map transition (G.composePoints T later earlier h) =
      G.composePoints T' (G.R.map transition later) (G.R.map transition earlier) h' := by
  obtain ⟨p, hp, hq⟩ := exists_pullbackPoint G.s G.t T later earlier h
  have hp' : (pullback.fst G.s G.t).app T' ((pullback G.s G.t).map transition p) =
      G.R.map transition later :=
    (ConcreteCategory.congr_hom ((pullback.fst G.s G.t).naturality transition) p).trans
      (congrArg (G.R.map transition) hp)
  have hq' : (pullback.snd G.s G.t).app T' ((pullback G.s G.t).map transition p) =
      G.R.map transition earlier :=
    (ConcreteCategory.congr_hom ((pullback.snd G.s G.t).naturality transition) p).trans
      (congrArg (G.R.map transition) hq)
  rw [composePoints_eq_of_projections G T later earlier h p hp hq,
    composePoints_eq_of_projections G T' _ _ h' ((pullback G.s G.t).map transition p) hp' hq']
  exact (ConcreteCategory.congr_hom (G.c.naturality transition) p).symm

/-- The source of an evaluated composite is the source of its earlier arrow. -/
theorem composePoints_source (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    (later earlier : G.R.obj T) (h : G.s.app T later = G.t.app T earlier) :
    G.s.app T (G.composePoints T later earlier h) = G.s.app T earlier := by
  obtain ⟨p, hp, hq⟩ := exists_pullbackPoint G.s G.t T later earlier h
  rw [composePoints_eq_of_projections G T later earlier h p hp hq]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app G.comp_source T) p).trans
    (congrArg (G.s.app T) hq)

/-- The target of an evaluated composite is the target of its later arrow. -/
theorem composePoints_target (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    (later earlier : G.R.obj T) (h : G.s.app T later = G.t.app T earlier) :
    G.t.app T (G.composePoints T later earlier h) = G.t.app T later := by
  obtain ⟨p, hp, hq⟩ := exists_pullbackPoint G.s G.t T later earlier h
  rw [composePoints_eq_of_projections G T later earlier h p hp hq]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app G.comp_target T) p).trans
    (congrArg (G.t.app T) hp)

/-- A morphism between two objects of the evaluation of a groupoid in functors. -/
structure PointHom (G : GroupoidInFunctors.{u, v, w} C) (T : C) (x y : G.U.obj T) where
  /-- The underlying arrow at `T`. -/
  arrow : G.R.obj T
  /-- The arrow has source `x`. -/
  source : G.s.app T arrow = x
  /-- The arrow has target `y`. -/
  target : G.t.app T arrow = y

namespace PointHom

/-- Construct a pointwise morphism from an arrow with specified endpoints. -/
def ofArrow {G : GroupoidInFunctors.{u, v, w} C} {T : C} {x y : G.U.obj T} (arrow : G.R.obj T)
    (source : G.s.app T arrow = x) (target : G.t.app T arrow = y) :
    G.PointHom T x y :=
  ⟨arrow, source, target⟩

/-- The underlying arrow of `ofArrow` is the supplied arrow. -/
theorem ofArrow_arrow {G : GroupoidInFunctors.{u, v, w} C} {T : C} {x y : G.U.obj T}
    (arrow : G.R.obj T) (source : G.s.app T arrow = x)
    (target : G.t.app T arrow = y) :
    (ofArrow arrow source target).arrow = arrow := by
  rfl

/-- Pointwise morphisms with the same underlying arrow are equal. -/
theorem ext {G : GroupoidInFunctors.{u, v, w} C} {T : C} {x y : G.U.obj T}
    {f g : G.PointHom T x y} (h : f.arrow = g.arrow) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- Source and target of a pointwise arrow are the components of `s` and `t`. -/
theorem spec {G : GroupoidInFunctors.{u, v, w} C} {T : C} {x y : G.U.obj T}
    (p : G.PointHom T x y) :
    G.s.app T p.arrow = x ∧ G.t.app T p.arrow = y := by
  exact ⟨p.source, p.target⟩

end PointHom

/-- The identity arrow at an evaluated object has that object as its source. -/
private theorem pointIdentity_source (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    (x : G.U.obj T) : G.s.app T (G.e.app T x) = x := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app G.identity_source T) x

/-- The identity arrow at an evaluated object has that object as its target. -/
private theorem pointIdentity_target (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    (x : G.U.obj T) : G.t.app T (G.e.app T x) = x := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app G.identity_target T) x

/-- The source of an evaluated inverse arrow is the target of the original arrow. -/
private theorem pointInverse_source (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    {x y : G.U.obj T} (p : G.PointHom T x y) : G.s.app T (G.i.app T p.arrow) = y := by
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app G.inverse_source T) p.arrow).trans p.target

/-- The target of an evaluated inverse arrow is the source of the original arrow. -/
private theorem pointInverse_target (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    {x y : G.U.obj T} (p : G.PointHom T x y) : G.t.app T (G.i.app T p.arrow) = x := by
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app G.inverse_target T) p.arrow).trans p.source

namespace PointHom

/-- The identity pointwise morphism has the arrow supplied by the identity natural transformation. -/
def id (G : GroupoidInFunctors.{u, v, w} C) (T : C) (x : G.U.obj T) : G.PointHom T x x where
  arrow := G.e.app T x
  source := private pointIdentity_source G T x
  target := private pointIdentity_target G T x

/-- Composition of pointwise morphisms uses the evaluated pullback composition. -/
def comp {G : GroupoidInFunctors.{u, v, w} C} {T : C} {x y z : G.U.obj T}
    (earlier : G.PointHom T x y) (later : G.PointHom T y z) : G.PointHom T x z :=
  ofArrow (G.composePoints T later.arrow earlier.arrow (later.source.trans earlier.target.symm))
    ((G.composePoints_source T later.arrow earlier.arrow
      (later.source.trans earlier.target.symm)).trans earlier.source)
    ((G.composePoints_target T later.arrow earlier.arrow
      (later.source.trans earlier.target.symm)).trans later.target)

/-- Inversion of a pointwise morphism uses the inverse natural transformation. -/
def inv {G : GroupoidInFunctors.{u, v, w} C} {T : C} {x y : G.U.obj T}
    (p : G.PointHom T x y) : G.PointHom T y x where
  arrow := G.i.app T p.arrow
  source := private pointInverse_source G T p
  target := private pointInverse_target G T p

/-- Identity pointwise morphisms are left identities for composition. -/
private theorem id_comp {G : GroupoidInFunctors.{u, v, w} C} {T : C} {x y : G.U.obj T}
    (p : G.PointHom T x y) : comp (id G T x) p = p := by
  apply PointHom.ext
  change G.composePoints T p.arrow (G.e.app T x) _ = p.arrow
  have h : (𝟙 G.R) ≫ G.s = (((𝟙 G.R) ≫ G.s) ≫ G.e) ≫ G.t := by
    simp [Category.assoc, G.identity_target]
  have H := (composePoints_app G (𝟙 G.R) (((𝟙 G.R) ≫ G.s) ≫ G.e) h T p.arrow).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (G.right_identity (𝟙 G.R) h) T) p.arrow)
  simpa only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
    types_id_apply, p.source] using H

/-- Identity pointwise morphisms are right identities for composition. -/
private theorem comp_id {G : GroupoidInFunctors.{u, v, w} C} {T : C} {x y : G.U.obj T}
    (p : G.PointHom T x y) : comp p (id G T y) = p := by
  apply PointHom.ext
  change G.composePoints T (G.e.app T y) p.arrow _ = p.arrow
  have h : (((𝟙 G.R) ≫ G.t) ≫ G.e) ≫ G.s = (𝟙 G.R) ≫ G.t := by
    simp [Category.assoc, G.identity_source]
  have H := (composePoints_app G (((𝟙 G.R) ≫ G.t) ≫ G.e) (𝟙 G.R) h T p.arrow).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (G.left_identity (𝟙 G.R) h) T) p.arrow)
  simpa only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
    types_id_apply, p.target] using H

/-- Composition of pointwise morphisms is associative. -/
private theorem assoc {G : GroupoidInFunctors.{u, v, w} C} {T : C}
    {x y z target : G.U.obj T} (first : G.PointHom T x y) (second : G.PointHom T y z)
    (third : G.PointHom T z target) : comp (comp first second) third = comp first (comp second third) := by
  let a : pullback (pullback.snd G.s G.t ≫ G.s) G.t ⟶ G.R :=
    pullback.fst _ _ ≫ pullback.fst G.s G.t
  let b : pullback (pullback.snd G.s G.t ≫ G.s) G.t ⟶ G.R :=
    pullback.fst _ _ ≫ pullback.snd G.s G.t
  let d : pullback (pullback.snd G.s G.t ≫ G.s) G.t ⟶ G.R := pullback.snd _ _
  have hab : a ≫ G.s = b ≫ G.t := by
    dsimp [a, b]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hbd : b ≫ G.s = d ≫ G.t := by
    dsimp [b, d]
    rw [Category.assoc]
    exact pullback.condition
  have habd : G.compose a b hab ≫ G.s = d ≫ G.t :=
    (G.compose_source a b hab).trans hbd
  have habd' : a ≫ G.s = G.compose b d hbd ≫ G.t :=
    hab.trans (G.compose_target b d hbd).symm
  obtain ⟨p, hp, hq⟩ := exists_pullbackPoint G.s G.t T third.arrow second.arrow
    (third.source.trans second.target.symm)
  have h : (pullback.snd G.s G.t ≫ G.s).app T p = G.t.app T first.arrow := by
    change G.s.app T ((pullback.snd G.s G.t).app T p) = _
    rw [hq]
    exact second.source.trans first.target.symm
  obtain ⟨q, hq₁, hq₂⟩ := exists_pullbackPoint (pullback.snd G.s G.t ≫ G.s) G.t
    T p first.arrow h
  have ha : a.app T q = third.arrow := by
    change (pullback.fst G.s G.t).app T ((pullback.fst (pullback.snd G.s G.t ≫ G.s) G.t).app T q) = _
    rw [hq₁, hp]
  have hb : b.app T q = second.arrow := by
    change (pullback.snd G.s G.t).app T ((pullback.fst (pullback.snd G.s G.t ≫ G.s) G.t).app T q) = _
    rw [hq₁, hq]
  have hd : d.app T q = first.arrow := hq₂
  have H := ConcreteCategory.congr_hom (NatTrans.congr_app (G.associativity a b d hab hbd habd habd') T) q
  change (G.compose (G.compose a b hab) d habd).app T q =
    (G.compose a (G.compose b d hbd) habd').app T q at H
  have H' := ((composePoints_app G (G.compose a b hab) d habd T q).trans H).trans
    (composePoints_app G a (G.compose b d hbd) habd' T q).symm
  simp only [← composePoints_app, ha, hb, hd] at H'
  exact PointHom.ext H'.symm

/-- Composing a pointwise inverse before its original morphism gives a target identity. -/
private theorem inv_comp {G : GroupoidInFunctors.{u, v, w} C} {T : C} {x y : G.U.obj T}
    (p : G.PointHom T x y) : comp (inv p) p = id G T y := by
  apply PointHom.ext
  change G.composePoints T p.arrow (G.i.app T p.arrow) _ = G.e.app T y
  have h : (𝟙 G.R) ≫ G.s = ((𝟙 G.R) ≫ G.i) ≫ G.t := by
    simp [Category.assoc, G.inverse_target]
  have H := (composePoints_app G (𝟙 G.R) ((𝟙 G.R) ≫ G.i) h T p.arrow).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (G.inverse_comp (𝟙 G.R) h) T) p.arrow)
  simpa only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
    types_id_apply, p.target] using H

/-- Composing a pointwise inverse after its original morphism gives a source identity. -/
private theorem comp_inv {G : GroupoidInFunctors.{u, v, w} C} {T : C} {x y : G.U.obj T}
    (p : G.PointHom T x y) : comp p (inv p) = id G T x := by
  apply PointHom.ext
  change G.composePoints T (G.i.app T p.arrow) p.arrow _ = G.e.app T x
  have h : ((𝟙 G.R) ≫ G.i) ≫ G.s = (𝟙 G.R) ≫ G.t := by
    simp [Category.assoc, G.inverse_source]
  have H := (composePoints_app G ((𝟙 G.R) ≫ G.i) (𝟙 G.R) h T p.arrow).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (G.comp_inverse (𝟙 G.R) h) T) p.arrow)
  simpa only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
    types_id_apply, p.source] using H

end PointHom

/-- The explicit groupoid structure on the evaluation of a groupoid in functors at `T`. -/
@[reducible]
def pointGroupoid (G : GroupoidInFunctors.{u, v, w} C) (T : C) : Groupoid.{w, w} (G.U.obj T) where
  Hom := fun x y ↦ G.PointHom T x y
  id := PointHom.id G T
  comp := PointHom.comp
  id_comp := private PointHom.id_comp
  comp_id := private PointHom.comp_id
  assoc := private PointHom.assoc
  inv := PointHom.inv
  inv_comp := private PointHom.inv_comp
  comp_inv := private PointHom.comp_inv

/-- The bundled groupoid of the evaluation of a groupoid in functors at `T`. -/
def groupoidPoints (G : GroupoidInFunctors.{u, v, w} C) (T : C) : Grpd.{w, w} :=
  ⟨G.U.obj T, G.pointGroupoid T⟩

/-- The objects of `groupoidPoints G T` are the values of the object functor at `T`. -/
theorem groupoidPoints_obj (G : GroupoidInFunctors.{u, v, w} C) (T : C) :
    (G.groupoidPoints T : Type w) = G.U.obj T := by
  rfl

/-- Evaluation at `T` is a groupoid whose morphisms from `x` to `y` are arrows in
`G.R.obj T` with source `x` and target `y`. -/
theorem pointGroupoid_spec (G : GroupoidInFunctors.{u, v, w} C) (T : C) (x y : G.U.obj T) :
    (G.pointGroupoid T).Hom x y = G.PointHom T x y := by
  rfl

/-- The evaluated groupoid identities and inverses are the components of the structure maps. -/
theorem pointGroupoid_operations_spec (G : GroupoidInFunctors.{u, v, w} C) (T : C) :
    (∀ x : G.U.obj T, ((G.pointGroupoid T).id x).arrow = G.e.app T x) ∧
      (∀ {x y : G.U.obj T} (p : G.PointHom T x y),
        ((G.pointGroupoid T).inv p).arrow = G.i.app T p.arrow) := by
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The canonical map between composable-arrow pullbacks induced by maps of objects and arrows. -/
def composableMap {G H : GroupoidInFunctors.{u, v, w} C} (obj : G.U ⟶ H.U) (arrow : G.R ⟶ H.R)
    (map_s : G.s ≫ obj = arrow ≫ H.s) (map_t : G.t ≫ obj = arrow ≫ H.t) :
    pullback G.s G.t ⟶ pullback H.s H.t :=
  pullback.map G.s G.t H.s H.t arrow arrow obj map_s map_t

/-- The first projection of `composableMap` is the arrow map after the first projection. -/
theorem composableMap_fst {G H : GroupoidInFunctors.{u, v, w} C} (obj : G.U ⟶ H.U)
    (arrow : G.R ⟶ H.R) (map_s : G.s ≫ obj = arrow ≫ H.s)
    (map_t : G.t ≫ obj = arrow ≫ H.t) :
    composableMap obj arrow map_s map_t ≫ pullback.fst H.s H.t =
      pullback.fst G.s G.t ≫ arrow := by
  simp [composableMap, pullback.map, pullback.lift_fst, pullback.lift_snd]

/-- The second projection of `composableMap` is the arrow map after the second projection. -/
theorem composableMap_snd {G H : GroupoidInFunctors.{u, v, w} C} (obj : G.U ⟶ H.U)
    (arrow : G.R ⟶ H.R) (map_s : G.s ≫ obj = arrow ≫ H.s)
    (map_t : G.t ≫ obj = arrow ≫ H.t) :
    composableMap obj arrow map_s map_t ≫ pullback.snd H.s H.t =
      pullback.snd G.s G.t ≫ arrow := by
  simp [composableMap, pullback.map, pullback.lift_fst, pullback.lift_snd]

/-- A morphism of groupoids in functors consists of compatible maps on objects and arrows. -/
structure Hom (G H : GroupoidInFunctors.{u, v, w} C) where
  /-- The map on objects. -/
  obj : G.U ⟶ H.U
  /-- The map on arrows. -/
  arrow : G.R ⟶ H.R
  /-- Compatibility with source. -/
  map_s : G.s ≫ obj = arrow ≫ H.s
  /-- Compatibility with target. -/
  map_t : G.t ≫ obj = arrow ≫ H.t
  /-- Compatibility with composition. -/
  map_c : G.c ≫ arrow = composableMap obj arrow map_s map_t ≫ H.c

namespace Hom

/-- A groupoid morphism preserves both source and target. -/
theorem source_target_spec {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    (G.s ≫ f.obj = f.arrow ≫ H.s) ∧ (G.t ≫ f.obj = f.arrow ≫ H.t) := by
  exact ⟨f.map_s, f.map_t⟩

/-- Identity natural transformations commute with the source map. -/
private theorem id_map_s (G : GroupoidInFunctors.{u, v, w} C) :
    G.s ≫ 𝟙 G.U = 𝟙 G.R ≫ G.s := by
  simp

/-- Identity natural transformations commute with the target map. -/
private theorem id_map_t (G : GroupoidInFunctors.{u, v, w} C) :
    G.t ≫ 𝟙 G.U = 𝟙 G.R ≫ G.t := by
  simp

/-- Identity natural transformations preserve the composition map. -/
private theorem id_map_c (G : GroupoidInFunctors.{u, v, w} C) :
    G.c ≫ 𝟙 G.R =
      GroupoidInFunctors.composableMap (𝟙 G.U) (𝟙 G.R) (id_map_s G) (id_map_t G) ≫ G.c := by
  have h : GroupoidInFunctors.composableMap (𝟙 G.U) (𝟙 G.R)
      (id_map_s G) (id_map_t G) = 𝟙 _ := by
    apply pullback.hom_ext <;> simp [GroupoidInFunctors.composableMap, pullback.map, pullback.lift_fst, pullback.lift_snd]
  simp [h]

/-- The identity morphism of a groupoid in functors. -/
def id (G : GroupoidInFunctors.{u, v, w} C) : Hom G G where
  obj := 𝟙 G.U
  arrow := 𝟙 G.R
  map_s := private id_map_s G
  map_t := private id_map_t G
  map_c := private id_map_c G

/-- The object component of the identity morphism is the identity. -/
theorem id_obj (G : GroupoidInFunctors.{u, v, w} C) : (id G).obj = 𝟙 G.U := by
  rfl

/-- The arrow component of the identity morphism is the identity. -/
theorem id_arrow (G : GroupoidInFunctors.{u, v, w} C) : (id G).arrow = 𝟙 G.R := by
  rfl

/-- Composite object and arrow maps commute with the source map. -/
private theorem comp_map_s {G H K : GroupoidInFunctors.{u, v, w} C}
    (f : Hom G H) (g : Hom H K) : G.s ≫ (f.obj ≫ g.obj) = (f.arrow ≫ g.arrow) ≫ K.s := by
  rw [← Category.assoc, f.map_s, Category.assoc, g.map_s, Category.assoc]

/-- Composite object and arrow maps commute with the target map. -/
private theorem comp_map_t {G H K : GroupoidInFunctors.{u, v, w} C}
    (f : Hom G H) (g : Hom H K) : G.t ≫ (f.obj ≫ g.obj) = (f.arrow ≫ g.arrow) ≫ K.t := by
  rw [← Category.assoc, f.map_t, Category.assoc, g.map_t, Category.assoc]

/-- Composite object and arrow maps preserve the composition map. -/
private theorem comp_map_c {G H K : GroupoidInFunctors.{u, v, w} C}
    (f : Hom G H) (g : Hom H K) :
    G.c ≫ (f.arrow ≫ g.arrow) =
      GroupoidInFunctors.composableMap (f.obj ≫ g.obj) (f.arrow ≫ g.arrow)
        (comp_map_s f g) (comp_map_t f g) ≫ K.c := by
  have h : GroupoidInFunctors.composableMap (f.obj ≫ g.obj) (f.arrow ≫ g.arrow)
      (comp_map_s f g) (comp_map_t f g) =
      GroupoidInFunctors.composableMap f.obj f.arrow f.map_s f.map_t ≫
        GroupoidInFunctors.composableMap g.obj g.arrow g.map_s g.map_t := by
    apply pullback.hom_ext <;> simp [Category.assoc, GroupoidInFunctors.composableMap, pullback.map,
      pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  rw [← Category.assoc, f.map_c, Category.assoc, g.map_c, h, Category.assoc]

/-- Composition of morphisms of groupoids in functors. -/
def comp {G H K : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) (g : Hom H K) : Hom G K where
  obj := f.obj ≫ g.obj
  arrow := f.arrow ≫ g.arrow
  map_s := private comp_map_s f g
  map_t := private comp_map_t f g
  map_c := private comp_map_c f g

/-- The object component of a composite is the composite of the object components. -/
theorem comp_obj {G H K : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) (g : Hom H K) :
    (comp f g).obj = f.obj ≫ g.obj := by
  rfl

/-- The arrow component of a composite is the composite of the arrow components. -/
theorem comp_arrow {G H K : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) (g : Hom H K) :
    (comp f g).arrow = f.arrow ≫ g.arrow := by
  rfl

/-- Morphisms of groupoids in functors are determined by their object and arrow maps. -/
theorem ext {G H : GroupoidInFunctors.{u, v, w} C} {f g : Hom G H}
    (h_obj : f.obj = g.obj) (h_arrow : f.arrow = g.arrow) : f = g := by
  cases f
  cases g
  cases h_obj
  cases h_arrow
  rfl

/-- The identity groupoid morphism is a left identity for composition. -/
theorem id_comp {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    comp (id G) f = f := by
  apply ext <;> simp [comp, id]

/-- The identity groupoid morphism is a right identity for composition. -/
theorem comp_id {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    comp f (id H) = f := by
  apply ext <;> simp [comp, id]

/-- Composition of groupoid morphisms is associative. -/
theorem assoc {G H K L : GroupoidInFunctors.{u, v, w} C}
    (first : Hom G H) (second : Hom H K) (third : Hom K L) :
    comp (comp first second) third = comp first (comp second third) := by
  apply ext <;> simp [comp, Category.assoc]

private theorem map_composePoints {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H)
    (T : C) (later earlier : G.R.obj T) (h : G.s.app T later = G.t.app T earlier)
    (h' : H.s.app T (f.arrow.app T later) = H.t.app T (f.arrow.app T earlier)) :
    f.arrow.app T (G.composePoints T later earlier h) =
      H.composePoints T (f.arrow.app T later) (f.arrow.app T earlier) h' := by
  obtain ⟨p, hp, hq⟩ := exists_pullbackPoint G.s G.t T later earlier h
  have hp' : (pullback.fst H.s H.t).app T ((GroupoidInFunctors.composableMap f.obj f.arrow f.map_s f.map_t).app T p) =
      f.arrow.app T later :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (GroupoidInFunctors.composableMap_fst f.obj f.arrow f.map_s f.map_t) T) p).trans
      (congrArg (f.arrow.app T) hp)
  have hq' : (pullback.snd H.s H.t).app T ((GroupoidInFunctors.composableMap f.obj f.arrow f.map_s f.map_t).app T p) =
      f.arrow.app T earlier :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (GroupoidInFunctors.composableMap_snd f.obj f.arrow f.map_s f.map_t) T) p).trans
      (congrArg (f.arrow.app T) hq)
  rw [composePoints_eq_of_projections G T later earlier h p hp hq,
    composePoints_eq_of_projections H T _ _ h' ((GroupoidInFunctors.composableMap f.obj f.arrow f.map_s f.map_t).app T p) hp' hq']
  exact ConcreteCategory.congr_hom (NatTrans.congr_app f.map_c T) p

/-- A morphism of groupoids in functors preserves identity arrows. -/
theorem map_e {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    G.e ≫ f.arrow = f.obj ≫ H.e := by
  ext T x
  have h : G.e ≫ G.s = G.e ≫ G.t := G.identity_source.trans G.identity_target.symm
  have he : G.compose G.e G.e h = G.e := by
    have h' : G.e ≫ G.s = ((G.e ≫ G.s) ≫ G.e) ≫ G.t := by
      simp [G.identity_source, G.identity_target]
    simpa only [compose, G.identity_source, Category.id_comp] using G.right_identity G.e h'
  have he' := (composePoints_app G G.e G.e h T x).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app he T) x)
  let p : H.PointHom T (f.obj.app T x) (f.obj.app T x) :=
    PointHom.ofArrow (f.arrow.app T (G.e.app T x))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app f.map_s T) (G.e.app T x)).symm.trans
        (congrArg (f.obj.app T) (ConcreteCategory.congr_hom (NatTrans.congr_app G.identity_source T) x)))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app f.map_t T) (G.e.app T x)).symm.trans
        (congrArg (f.obj.app T) (ConcreteCategory.congr_hom (NatTrans.congr_app G.identity_target T) x)))
  have hp : PointHom.comp p p = p := by
    apply PointHom.ext
    exact (Hom.map_composePoints f T _ _ _ _).symm.trans
      (congrArg (f.arrow.app T) he')
  have hp' : p = PointHom.id H T (f.obj.app T x) := by
    apply (cancel_mono (C := H.groupoidPoints T) p).mp
    exact hp.trans ((H.pointGroupoid T).id_comp p).symm
  exact congrArg PointHom.arrow hp'

/-- A morphism of groupoids in functors preserves inverse arrows. -/
theorem map_i {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    G.i ≫ f.arrow = f.arrow ≫ H.i := by
  ext T a
  let p : G.PointHom T (G.s.app T a) (G.t.app T a) := PointHom.ofArrow a rfl rfl
  let q : H.PointHom T (f.obj.app T (G.s.app T a)) (f.obj.app T (G.t.app T a)) :=
    PointHom.ofArrow (f.arrow.app T a)
      (ConcreteCategory.congr_hom (NatTrans.congr_app f.map_s T) a).symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app f.map_t T) a).symm
  let qi : H.PointHom T (f.obj.app T (G.t.app T a)) (f.obj.app T (G.s.app T a)) :=
    PointHom.ofArrow (f.arrow.app T (G.i.app T a))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app f.map_s T) (G.i.app T a)).symm.trans
        (congrArg (f.obj.app T) (ConcreteCategory.congr_hom (NatTrans.congr_app G.inverse_source T) a)))
      ((ConcreteCategory.congr_hom (NatTrans.congr_app f.map_t T) (G.i.app T a)).symm.trans
        (congrArg (f.obj.app T) (ConcreteCategory.congr_hom (NatTrans.congr_app G.inverse_target T) a)))
  have he : G.composePoints T (G.i.app T a) a
      (ConcreteCategory.congr_hom (NatTrans.congr_app G.inverse_source T) a) = G.e.app T (G.s.app T a) :=
    congrArg PointHom.arrow ((G.pointGroupoid T).comp_inv p)
  have hqi : PointHom.comp q qi = PointHom.id H T (f.obj.app T (G.s.app T a)) := by
    apply PointHom.ext
    exact ((Hom.map_composePoints f T (G.i.app T a) a
      (ConcreteCategory.congr_hom (NatTrans.congr_app G.inverse_source T) a) _).symm.trans
        (congrArg (f.arrow.app T) he)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Hom.map_e f) T) (G.s.app T a))
  have hi : qi = PointHom.inv q := by
    apply (cancel_epi (C := H.groupoidPoints T) q).mp
    exact hqi.trans ((H.pointGroupoid T).comp_inv q).symm
  exact congrArg PointHom.arrow hi

/-- The induced map on pullbacks of the source and target maps. -/
def composableMap {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    pullback G.s G.t ⟶ pullback H.s H.t :=
  GroupoidInFunctors.composableMap f.obj f.arrow f.map_s f.map_t

/-- The first projection of `f.composableMap` is the arrow map after the first projection. -/
theorem composableMap_fst {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    f.composableMap ≫ pullback.fst H.s H.t = pullback.fst G.s G.t ≫ f.arrow := by
  exact GroupoidInFunctors.composableMap_fst _ _ _ _

/-- The second projection of `f.composableMap` is the arrow map after the second projection. -/
theorem composableMap_snd {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    f.composableMap ≫ pullback.snd H.s H.t = pullback.snd G.s G.t ≫ f.arrow := by
  exact GroupoidInFunctors.composableMap_snd _ _ _ _

/-- The evaluated arrow map of a groupoid morphism preserves the specified source. -/
private theorem mapPoints_source {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H)
    (T : C) {x y : G.U.obj T} (p : G.PointHom T x y) :
    H.s.app T (f.arrow.app T p.arrow) = f.obj.app T x := by
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app f.map_s T) p.arrow).symm.trans
    (congrArg (f.obj.app T) p.source)

/-- The evaluated arrow map of a groupoid morphism preserves the specified target. -/
private theorem mapPoints_target {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H)
    (T : C) {x y : G.U.obj T} (p : G.PointHom T x y) :
    H.t.app T (f.arrow.app T p.arrow) = f.obj.app T y := by
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app f.map_t T) p.arrow).symm.trans
    (congrArg (f.obj.app T) p.target)

/-- The evaluated object and arrow maps of a groupoid morphism preserve identity arrows. -/
private theorem mapPoints_id {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H)
    (T : C) (x : G.U.obj T) :
    PointHom.ofArrow (f.arrow.app T (PointHom.id G T x).arrow)
        (mapPoints_source f T (PointHom.id G T x)) (mapPoints_target f T (PointHom.id G T x)) =
      PointHom.id H T (f.obj.app T x) := by
  apply PointHom.ext
  exact ConcreteCategory.congr_hom (NatTrans.congr_app f.map_e T) x

/-- The evaluated object and arrow maps of a groupoid morphism preserve composition. -/
private theorem mapPoints_comp {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H)
    (T : C) {x y z : G.U.obj T} (earlier : G.PointHom T x y) (later : G.PointHom T y z) :
    PointHom.ofArrow (f.arrow.app T (PointHom.comp earlier later).arrow)
        (mapPoints_source f T (PointHom.comp earlier later))
        (mapPoints_target f T (PointHom.comp earlier later)) =
      PointHom.comp
        (PointHom.ofArrow (f.arrow.app T earlier.arrow)
          (mapPoints_source f T earlier) (mapPoints_target f T earlier))
        (PointHom.ofArrow (f.arrow.app T later.arrow)
          (mapPoints_source f T later) (mapPoints_target f T later)) := by
  apply PointHom.ext
  exact Hom.map_composePoints f T _ _ _ _

/-- The functor of evaluations induced by a morphism of groupoids in functors. -/
def mapPoints {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) (T : C) :
    (G.groupoidPoints T : Grpd.{w, w}) ⥤ (H.groupoidPoints T : Grpd.{w, w}) where
  obj := fun x ↦ f.obj.app T x
  map := fun {x y} (p : G.PointHom T x y) ↦
    { arrow := f.arrow.app T p.arrow
      source := private mapPoints_source f T p
      target := private mapPoints_target f T p }
  map_id := private mapPoints_id f T
  map_comp := private mapPoints_comp f T

/-- On objects, the induced functor on points is the object-map component at `T`. -/
theorem mapPoints_obj {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) (T : C)
    (x : G.U.obj T) : (f.mapPoints T).obj x = f.obj.app T x := by
  rfl

/-- On arrows, the induced functor on points is the arrow-map component at `T`. -/
theorem mapPoints_map_arrow {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H)
    (T : C) {x y : G.U.obj T} (p : G.PointHom T x y) :
    ((f.mapPoints T).map p).arrow = f.arrow.app T p.arrow := by
  rfl

end Hom

/-- The category of groupoids in functors has compatible object and arrow maps as morphisms. -/
@[reducible]
def category (C : Type u) [Category.{v} C] : Category.{max u w} (GroupoidInFunctors.{u, v, w} C) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The arrow transition of an evaluated groupoid preserves the specified source. -/
private theorem mapPoints_source (G : GroupoidInFunctors.{u, v, w} C) {T T' : C}
    (transition : T ⟶ T') {x y : G.U.obj T} (p : G.PointHom T x y) :
    G.s.app T' (G.R.map transition p.arrow) = G.U.map transition x := by
  exact (ConcreteCategory.congr_hom (G.s.naturality transition) p.arrow).trans
    (congrArg (G.U.map transition) p.source)

/-- The arrow transition of an evaluated groupoid preserves the specified target. -/
private theorem mapPoints_target (G : GroupoidInFunctors.{u, v, w} C) {T T' : C}
    (transition : T ⟶ T') {x y : G.U.obj T} (p : G.PointHom T x y) :
    G.t.app T' (G.R.map transition p.arrow) = G.U.map transition y := by
  exact (ConcreteCategory.congr_hom (G.t.naturality transition) p.arrow).trans
    (congrArg (G.U.map transition) p.target)

/-- Transition maps of evaluated groupoids preserve identity arrows. -/
private theorem mapPoints_id (G : GroupoidInFunctors.{u, v, w} C) {T T' : C}
    (transition : T ⟶ T') (x : G.U.obj T) :
    PointHom.ofArrow (G.R.map transition (PointHom.id G T x).arrow)
        (mapPoints_source G transition (PointHom.id G T x))
        (mapPoints_target G transition (PointHom.id G T x)) =
      PointHom.id G T' (G.U.map transition x) := by
  apply PointHom.ext
  exact (ConcreteCategory.congr_hom (G.e.naturality transition) x).symm

/-- Transition maps of evaluated groupoids preserve composition. -/
private theorem mapPoints_comp (G : GroupoidInFunctors.{u, v, w} C) {T T' : C}
    (transition : T ⟶ T') {x y z : G.U.obj T}
    (earlier : G.PointHom T x y) (later : G.PointHom T y z) :
    PointHom.ofArrow (G.R.map transition (PointHom.comp earlier later).arrow)
        (mapPoints_source G transition (PointHom.comp earlier later))
        (mapPoints_target G transition (PointHom.comp earlier later)) =
      PointHom.comp
        (PointHom.ofArrow (G.R.map transition earlier.arrow)
          (mapPoints_source G transition earlier) (mapPoints_target G transition earlier))
        (PointHom.ofArrow (G.R.map transition later.arrow)
          (mapPoints_source G transition later) (mapPoints_target G transition later)) := by
  apply PointHom.ext
  exact composePoints_naturality G transition _ _ _ _

/-- A base-category morphism induces a functor between the evaluated groupoids. -/
def mapPoints (G : GroupoidInFunctors.{u, v, w} C) {T T' : C} (transition : T ⟶ T') :
    (G.groupoidPoints T : Grpd.{w, w}) ⥤ (G.groupoidPoints T' : Grpd.{w, w}) where
  obj := fun x ↦ G.U.map transition x
  map := fun {x y} (p : G.PointHom T x y) ↦
    { arrow := G.R.map transition p.arrow
      source := private mapPoints_source G transition p
      target := private mapPoints_target G transition p }
  map_id := private mapPoints_id G transition
  map_comp := private mapPoints_comp G transition

private theorem pointHom_hext {G : GroupoidInFunctors.{u, v, w} C} {T : C}
    {x y x' y' : G.U.obj T} {p : G.PointHom T x y} {q : G.PointHom T x' y'}
    (hx : x = x') (hy : y = y') (h : p.arrow = q.arrow) : HEq p q := by
  cases hx
  cases hy
  exact heq_of_eq (PointHom.ext h)

/-- Identity base morphisms induce identity functors of evaluated groupoids. -/
private theorem toFunctor_map_id (G : GroupoidInFunctors.{u, v, w} C) (T : C) :
    G.mapPoints (𝟙 T) = 𝟭 (G.groupoidPoints T) := by
  refine Functor.hext (F := G.mapPoints (𝟙 T)) (G := 𝟭 (G.groupoidPoints T))
    (fun x ↦ ConcreteCategory.congr_hom (G.U.map_id T) x) ?_
  intro x y p
  apply pointHom_hext (G := G) (T := T)
  · exact ConcreteCategory.congr_hom (G.U.map_id T) x
  · exact ConcreteCategory.congr_hom (G.U.map_id T) y
  · exact ConcreteCategory.congr_hom (G.R.map_id T) (p : G.PointHom T x y).arrow

/-- Composition of base morphisms induces composition of the evaluated functors. -/
private theorem toFunctor_map_comp (G : GroupoidInFunctors.{u, v, w} C) {T T' T'' : C}
    (first : T ⟶ T') (second : T' ⟶ T'') :
    G.mapPoints (first ≫ second) = G.mapPoints first ⋙ G.mapPoints second := by
  refine Functor.hext (F := G.mapPoints (first ≫ second))
    (G := G.mapPoints first ⋙ G.mapPoints second)
    (fun x ↦ ConcreteCategory.congr_hom (G.U.map_comp first second) x) ?_
  intro x y p
  apply pointHom_hext (G := G) (T := T'')
  · exact ConcreteCategory.congr_hom (G.U.map_comp first second) x
  · exact ConcreteCategory.congr_hom (G.U.map_comp first second) y
  · exact ConcreteCategory.congr_hom (G.R.map_comp first second) (p : G.PointHom T x y).arrow

/-- The functor `C ⥤ Grpd` sending each object to the evaluation groupoid. -/
def toFunctor (G : GroupoidInFunctors.{u, v, w} C) : C ⥤ Grpd.{w, w} where
  obj T := G.groupoidPoints T
  map := G.mapPoints
  map_id := private toFunctor_map_id G
  map_comp := private toFunctor_map_comp G

/-- `toFunctor` evaluates to the point groupoid at each object. -/
theorem toFunctor_obj (G : GroupoidInFunctors.{u, v, w} C) (T : C) :
    (toFunctor G).obj T = G.groupoidPoints T := by
  rfl

end GroupoidInFunctors

end CategoryTheory
