module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fppf.LocallySurjective

/-!
# Restriction-induced maps of quotient sheaves

Pullback of a pre-relation induces canonical maps on quotient presheaves and fppf
quotient sheaves. For pre-equivalence relations these maps are injective, and they
are isomorphisms when the restricting morphism is surjective as a map of sheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits ConcreteCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

/-- The first pullback projection intertwines the target maps of a restriction. -/
private theorem restrict_t_comp {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) :
    Limits.pullback.fst P.hom (prod.map g g) ≫ P.t = (P.pullback g).t ≫ g :=
  ((congrArg (fun k ↦ Limits.pullback.fst P.hom (prod.map g g) ≫ k)
      (rfl : P.t = P.hom ≫ prod.fst)).trans
    (Limits.pullback.condition_assoc (prod.fst : U ⨯ U ⟶ U))).trans
    (((congrArg (fun k ↦ Limits.pullback.snd P.hom (prod.map g g) ≫ k) (prod.map_fst g g)).trans
        (Category.assoc (Limits.pullback.snd P.hom (prod.map g g)) prod.fst g).symm).trans
      (congrArg (fun k ↦ k ≫ g)
        (rfl : Limits.pullback.snd P.hom (prod.map g g) ≫ prod.fst = (P.pullback g).t)))

/-- The first pullback projection intertwines the source maps of a restriction. -/
private theorem restrict_s_comp {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) :
    Limits.pullback.fst P.hom (prod.map g g) ≫ P.s = (P.pullback g).s ≫ g :=
  ((congrArg (fun k ↦ Limits.pullback.fst P.hom (prod.map g g) ≫ k)
      (rfl : P.s = P.hom ≫ prod.snd)).trans
    (Limits.pullback.condition_assoc (prod.snd : U ⨯ U ⟶ U))).trans
    (((congrArg (fun k ↦ Limits.pullback.snd P.hom (prod.map g g) ≫ k) (prod.map_snd g g)).trans
        (Category.assoc (Limits.pullback.snd P.hom (prod.map g g)) prod.snd g).symm).trans
      (congrArg (fun k ↦ k ≫ g)
        (rfl : Limits.pullback.snd P.hom (prod.map g g) ≫ prod.snd = (P.pullback g).s)))

/-- The first pullback projection intertwines the target maps on underlying algebraic spaces. -/
private theorem restrict_t_comp_left {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) :
    (Limits.pullback.fst P.hom (prod.map g g)).left ≫ P.t.left =
      (P.pullback g).t.left ≫ g.left :=
  ((Over.comp_left _ _ _ (Limits.pullback.fst P.hom (prod.map g g)) P.t).symm.trans
    (congrArg Over.Hom.left (P.restrict_t_comp g))).trans
    (Over.comp_left _ _ _ (P.pullback g).t g)

/-- The first pullback projection intertwines the source maps on underlying algebraic spaces. -/
private theorem restrict_s_comp_left {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) :
    (Limits.pullback.fst P.hom (prod.map g g)).left ≫ P.s.left =
      (P.pullback g).s.left ≫ g.left :=
  ((Over.comp_left _ _ _ (Limits.pullback.fst P.hom (prod.map g g)) P.s).symm.trans
    (congrArg Over.Hom.left (P.restrict_s_comp g))).trans
    (Over.comp_left _ _ _ (P.pullback g).s g)

/-- The first pullback projection intertwines target maps on scheme-valued points. -/
private theorem restrict_t_comp_app {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) (T : Over S) :
    (Limits.pullback.fst P.hom (prod.map g g)).left.app (op T) ≫ P.t.left.app (op T) =
      (P.pullback g).t.left.app (op T) ≫ g.left.app (op T) :=
  ((NatTrans.comp_app (Limits.pullback.fst P.hom (prod.map g g)).left P.t.left (op T)).symm.trans
    (NatTrans.congr_app (P.restrict_t_comp_left g) (op T))).trans
    (NatTrans.comp_app (P.pullback g).t.left g.left (op T))

/-- The first pullback projection intertwines source maps on scheme-valued points. -/
private theorem restrict_s_comp_app {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) (T : Over S) :
    (Limits.pullback.fst P.hom (prod.map g g)).left.app (op T) ≫ P.s.left.app (op T) =
      (P.pullback g).s.left.app (op T) ≫ g.left.app (op T) :=
  ((NatTrans.comp_app (Limits.pullback.fst P.hom (prod.map g g)).left P.s.left (op T)).symm.trans
    (NatTrans.congr_app (P.restrict_s_comp_left g) (op T))).trans
    (NatTrans.comp_app (P.pullback g).s.left g.left (op T))

/-- Applying `g` to the target projection of a restricted relation recovers the original
target projection of the first pullback projection. -/
private theorem restrict_t_app {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) {T : Over S}
    (r : (P.pullback g).left.left.functorOfPoints.obj (op T)) :
    P.t.left.app (op T) ((Limits.pullback.fst P.hom (prod.map g g)).left.app (op T) r) =
      g.left.app (op T) ((P.pullback g).t.left.app (op T) r) :=
  (Eq.symm
      (CategoryTheory.comp_apply
        ((Limits.pullback.fst P.hom (prod.map g g)).left.app (op T))
        (P.t.left.app (op T)) r)).trans
    ((ConcreteCategory.congr_hom (P.restrict_t_comp_app g T) r).trans
      (CategoryTheory.comp_apply
        ((P.pullback g).t.left.app (op T)) (g.left.app (op T)) r))

/-- Applying `g` to the source projection of a restricted relation recovers the original
source projection of the first pullback projection. -/
private theorem restrict_s_app {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) {T : Over S}
    (r : (P.pullback g).left.left.functorOfPoints.obj (op T)) :
    P.s.left.app (op T) ((Limits.pullback.fst P.hom (prod.map g g)).left.app (op T) r) =
      g.left.app (op T) ((P.pullback g).s.left.app (op T) r) :=
  (Eq.symm
      (CategoryTheory.comp_apply
        ((Limits.pullback.fst P.hom (prod.map g g)).left.app (op T))
        (P.s.left.app (op T)) r)).trans
    ((ConcreteCategory.congr_hom (P.restrict_s_comp_app g T) r).trans
      (CategoryTheory.comp_apply
        ((P.pullback g).s.left.app (op T)) (g.left.app (op T)) r))

/-- Related scheme-valued points of a restriction remain related after applying `g`. -/
private theorem restrict_schemePointRel {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) {T : Over S}
    {x y : U'.left.functorOfPoints.obj (op T)}
    (h : (P.pullback g).schemePointRel T x y) :
    P.schemePointRel T (g.left.app (op T) x) (g.left.app (op T) y) :=
  match h with
  | ⟨r, hx, hy⟩ =>
    ⟨(Limits.pullback.fst P.hom (prod.map g g)).left.app (op T) r,
      (P.restrict_t_app g r).trans (congrArg (g.left.app (op T)) hx),
      (P.restrict_s_app g r).trans (congrArg (g.left.app (op T)) hy)⟩

/-- The maps on quotient classes induced by a morphism commute with restriction
along morphisms of schemes over the base. -/
theorem quotientPresheafMap_naturality {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U U' : Over B} (P : PreRelation U) (g : U' ⟶ U)
    {T T' : (Over S)ᵒᵖ} (f : T ⟶ T') :
    (P.pullback g).quotientPresheaf.map f ≫
        TypeCat.ofHom (Quot.map (g.left.app T') fun _ _ h ↦ by exact restrict_schemePointRel P g h) =
      TypeCat.ofHom (Quot.map (g.left.app T) fun _ _ h ↦ by exact restrict_schemePointRel P g h) ≫
        P.quotientPresheaf.map f := by
  apply ConcreteCategory.ext_apply
  intro q
  refine Quot.inductionOn q ?_
  intro a
  change Quot.mk _ (g.left.app T' (U'.left.functorOfPoints.map f a)) =
    Quot.mk _ (U.left.functorOfPoints.map f (g.left.app T a))
  exact congrArg (Quot.mk _) (NatTrans.naturality_apply g.left f a)

/-- The map of quotient presheaves induced by restriction of a pre-relation along `g`. -/
def quotientPresheafMap {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) :
    (P.pullback g).quotientPresheaf ⟶ P.quotientPresheaf where
  app T :=
    TypeCat.ofHom <|
      Quot.map (g.left.app T) fun _ _ h ↦ by exact restrict_schemePointRel P g h
  naturality {_ _} f := P.quotientPresheafMap_naturality g f

/-- The restriction-induced quotient presheaf map sends the class of a point to the
class of its image under `g`. -/
theorem quotientPresheafMap_mk {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) (T : Over S)
    (a : U'.left.functorOfPoints.obj (op T)) :
    (P.quotientPresheafMap g).app (op T) (Quot.mk ((P.pullback g).schemePointRel T) a) =
      Quot.mk (P.schemePointRel T) (g.left.app (op T) a) := by
  rfl

/-- The map of fppf quotient sheaves `U'/R' ⟶ U/R` induced by restriction along `g`. -/
def quotientSheafMap {S : Scheme.{u}} {B : AlgebraicSpace S} {U U' : Over B}
    (P : PreRelation U) (g : U' ⟶ U) :
    (P.pullback g).quotientSheaf ⟶ P.quotientSheaf :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type (u + 1))).map
    (Functor.whiskerRight (P.quotientPresheafMap g) uliftFunctor.{u + 1, u})

/-- The restriction-induced quotient sheaf map sends the class of a point of `U'` to
the class of its image under `g`. -/
theorem quotientSheafMap_quotientClass {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U U' : Over B} (P : PreRelation U) (g : U' ⟶ U) (T : Over S)
    (a : U'.left.functorOfPoints.obj (op T)) :
    (P.quotientSheafMap g).hom.app (op T) ((P.pullback g).quotientClass T a) =
      P.quotientClass T (g.left.app (op T) a) := by
  exact (ConcreteCategory.congr_hom (CC := fun X : Type (u + 1) ↦ X)
    (NatTrans.congr_app
      (toSheafify_naturality (Scheme.fppfTopology.over S)
        (Functor.whiskerRight (P.quotientPresheafMap g) uliftFunctor.{u + 1, u}))
      (op T)) (ULift.up (Quot.mk ((P.pullback g).schemePointRel T) a))).symm

/-- The quotient projections form a commutative square with the restriction-induced
quotient sheaf map. -/
theorem quotientMap_comp_quotientSheafMap {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U U' : Over B} (P : PreRelation U) (g : U' ⟶ U) :
    (P.pullback g).quotientMap ≫ P.quotientSheafMap g =
      toSheaf.map g.left ≫ P.quotientMap := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.ext_apply
  intro a
  change (P.quotientSheafMap g).hom.app T
      ((P.pullback g).quotientClass T.unop a.down) =
    P.quotientClass T.unop (g.left.app T a.down)
  exact P.quotientSheafMap_quotientClass g T.unop a.down

/-- On a fixed base fibre, scheme-valued relations agree with relations in the slice. -/
private theorem schemePointRel_iff_slice {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U : Over B} (P : PreRelation U) (T : Over S) (σ : ofOver T ⟶ B)
    (x y : Over.mk σ ⟶ U) :
    P.schemePointRel T (yonedaEquiv x.left) (yonedaEquiv y.left) ↔
      P.pointRel (Over.mk σ) x y := by
  constructor
  · rintro ⟨r, hx, hy⟩
    let r' : ofOver T ⟶ P.left.left := yonedaEquiv.symm r
    have ht : r' ≫ P.t.left = x.left := by
      apply (yonedaEquiv (C := Over S) (X := T)
        (F := U.left.functorOfPoints)).injective
      change P.t.left.app (op T) (yonedaEquiv r') = yonedaEquiv x.left
      simpa only [r', Equiv.apply_symm_apply] using hx
    have hs : r' ≫ P.s.left = y.left := by
      apply (yonedaEquiv (C := Over S) (X := T)
        (F := U.left.functorOfPoints)).injective
      change P.s.left.app (op T) (yonedaEquiv r') = yonedaEquiv y.left
      simpa only [r', Equiv.apply_symm_apply] using hy
    have hb : r' ≫ P.left.hom = σ := by
      rw [← P.t.w, ← Category.assoc, ht]
      exact x.w
    refine ⟨Over.homMk r' hb, ?_, ?_⟩
    · exact Over.OverMorphism.ext ht
    · exact Over.OverMorphism.ext hs
  · rintro ⟨r, hx, hy⟩
    refine ⟨yonedaEquiv r.left, ?_, ?_⟩
    · have hx' := congrArg (fun k : Over.mk σ ⟶ U ↦ yonedaEquiv k.left) hx
      change P.t.left.app (op T) (yonedaEquiv r.left) = yonedaEquiv x.left at hx'
      exact hx'
    · have hy' := congrArg (fun k : Over.mk σ ⟶ U ↦ yonedaEquiv k.left) hy
      change P.s.left.app (op T) (yonedaEquiv r.left) = yonedaEquiv y.left at hy'
      exact hy'

/-- Related scheme points, viewed as morphisms, have the same structure morphism. -/
private theorem schemePointRel_base_comp {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U : Over B} (P : PreRelation U) {T : Over S} (x y : ofOver T ⟶ U.left)
    (h : P.schemePointRel T (yonedaEquiv x) (yonedaEquiv y)) :
    x ≫ U.hom = y ≫ U.hom := by
  apply (yonedaEquiv (C := Over S) (X := T) (F := B.functorOfPoints)).injective
  change U.hom.app (op T) (yonedaEquiv x) = U.hom.app (op T) (yonedaEquiv y)
  exact P.schemePointRel_hom_eq h

/-- A pre-equivalence relation is an equivalence relation on all scheme-valued points,
with each equivalence class contained in one fibre over the base. -/
private theorem schemePointRel_equivalence {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U : Over B} (P : PreRelation U) (hP : P.IsPreEquivalence) (T : Over S) :
    Equivalence (P.schemePointRel T) := by
  have hfibre (σ : ofOver T ⟶ B) (x y : ofOver T ⟶ U.left)
      (hx : x ≫ U.hom = σ) (hy : y ≫ U.hom = σ) :
      P.schemePointRel T (yonedaEquiv x) (yonedaEquiv y) ↔
        P.pointRel (Over.mk σ) (Over.homMk x hx) (Over.homMk y hy) :=
    P.schemePointRel_iff_slice T σ (Over.homMk x hx) (Over.homMk y hy)
  refine ⟨?_, ?_, ?_⟩
  · intro x
    let a : ofOver T ⟶ U.left := yonedaEquiv.symm x
    have h := (hfibre (a ≫ U.hom) a a rfl rfl).2 ((hP T _).refl _)
    simpa only [a, Equiv.apply_symm_apply] using h
  · intro x y h
    let a : ofOver T ⟶ U.left := yonedaEquiv.symm x
    let b : ofOver T ⟶ U.left := yonedaEquiv.symm y
    have hab : P.schemePointRel T (yonedaEquiv a) (yonedaEquiv b) := by
      simpa only [a, b, Equiv.apply_symm_apply] using h
    have hb : b ≫ U.hom = a ≫ U.hom := (P.schemePointRel_base_comp a b hab).symm
    have h' := (hfibre (a ≫ U.hom) b a hb rfl).2
      ((hP T _).symm ((hfibre (a ≫ U.hom) a b rfl hb).1 hab))
    simpa only [a, b, Equiv.apply_symm_apply] using h'
  · intro x y z hxy hyz
    let a : ofOver T ⟶ U.left := yonedaEquiv.symm x
    let b : ofOver T ⟶ U.left := yonedaEquiv.symm y
    let c : ofOver T ⟶ U.left := yonedaEquiv.symm z
    have hab : P.schemePointRel T (yonedaEquiv a) (yonedaEquiv b) := by
      simpa only [a, b, Equiv.apply_symm_apply] using hxy
    have hbc : P.schemePointRel T (yonedaEquiv b) (yonedaEquiv c) := by
      simpa only [b, c, Equiv.apply_symm_apply] using hyz
    have hb : b ≫ U.hom = a ≫ U.hom := (P.schemePointRel_base_comp a b hab).symm
    have hc : c ≫ U.hom = a ≫ U.hom :=
      (P.schemePointRel_base_comp b c hbc).symm.trans hb
    have h' := (hfibre (a ≫ U.hom) a c rfl hc).2
      ((hP T _).trans ((hfibre (a ≫ U.hom) a b rfl hb).1 hab)
        ((hfibre (a ≫ U.hom) b c hb hc).1 hbc))
    simpa only [a, c, Equiv.apply_symm_apply] using h'

/-- A relation between the images of two scheme points lifts to the restricted relation. -/
private theorem schemePointRel_restrict_lift {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U U' : Over B} (P : PreRelation U) (g : U' ⟶ U) (T : Over S)
    (x y : U'.left.functorOfPoints.obj (op T))
    (h : P.schemePointRel T (g.left.app (op T) x) (g.left.app (op T) y)) :
    (P.pullback g).schemePointRel T x y := by
  let a : ofOver T ⟶ U'.left := yonedaEquiv.symm x
  let b : ofOver T ⟶ U'.left := yonedaEquiv.symm y
  have hab : P.schemePointRel T (yonedaEquiv (a ≫ g.left))
      (yonedaEquiv (b ≫ g.left)) := by
    simpa only [yonedaEquiv_comp, a, b, Equiv.apply_symm_apply] using h
  have hb : b ≫ U'.hom = a ≫ U'.hom := by
    have hw := (P.schemePointRel_base_comp (a ≫ g.left) (b ≫ g.left) hab).symm
    simpa only [Category.assoc, g.w] using hw
  let a' : Over.mk (a ≫ U'.hom) ⟶ U' := Over.homMk a rfl
  let b' : Over.mk (a ≫ U'.hom) ⟶ U' := Over.homMk b hb
  have hrel : P.pointRel (Over.mk (a ≫ U'.hom)) (a' ≫ g) (b' ≫ g) :=
    (P.schemePointRel_iff_slice T _ _ _).1 hab
  obtain ⟨r, hr₁, hr₂⟩ := hrel
  have hw : r ≫ P.hom = prod.lift a' b' ≫ prod.map g g := by
    apply prod.hom_ext
    · simpa only [t, Category.assoc, prod.map_fst, prod.lift_fst_assoc] using hr₁
    · simpa only [s, Category.assoc, prod.map_snd, prod.lift_snd_assoc] using hr₂
  let r' : Over.mk (a ≫ U'.hom) ⟶ (P.pullback g).left :=
    Limits.pullback.lift r (prod.lift a' b') hw
  have ht : r' ≫ (P.pullback g).t = a' := by
    change (Limits.pullback.lift r (prod.lift a' b') hw ≫
      Limits.pullback.snd P.hom (prod.map g g)) ≫ prod.fst = a'
    rw [Limits.pullback.lift_snd, prod.lift_fst]
  have hs : r' ≫ (P.pullback g).s = b' := by
    change (Limits.pullback.lift r (prod.lift a' b') hw ≫
      Limits.pullback.snd P.hom (prod.map g g)) ≫ prod.snd = b'
    rw [Limits.pullback.lift_snd, prod.lift_snd]
  have h' := ((P.pullback g).schemePointRel_iff_slice T _ a' b').2 ⟨r', ht, hs⟩
  simpa only [a', b', Over.homMk_left, a, b, Equiv.apply_symm_apply] using h'

/-- Restriction of a pre-equivalence relation induces injective maps on quotient presheaves. -/
private theorem quotientPresheafMap_injective {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U U' : Over B} (P : PreRelation U) (g : U' ⟶ U) (hP : P.IsPreEquivalence)
    (T : (Over S)ᵒᵖ) : Function.Injective ((P.quotientPresheafMap g).app T) := by
  intro x y
  refine Quot.induction_on₂ x y ?_
  intro a b h
  apply Quot.sound
  apply P.schemePointRel_restrict_lift g T.unop a b
  exact (P.schemePointRel_equivalence hP T.unop).eqvGen_iff.mp (Quot.eq.mp h)

/-- Restricting a pre-equivalence relation induces an injective map of fppf quotient sheaves. -/
theorem quotientSheafMap_isLocallyInjective {S : Scheme.{u}} {B : AlgebraicSpace S}
    {U U' : Over B} (P : PreRelation U) (g : U' ⟶ U) (hP : P.IsPreEquivalence) :
    Sheaf.IsLocallyInjective (P.quotientSheafMap g) := by
  apply (Presheaf.isLocallyInjective_presheafToSheaf_map_iff _ _).2
  apply Presheaf.isLocallyInjective_of_injective
  intro T x y h
  apply ULift.ext
  apply P.quotientPresheafMap_injective g hP T
  exact congrArg ULift.down h

/-- A morphism surjective as a map of fppf sheaves induces an isomorphism on the
quotient sheaves of a pre-equivalence relation and its restriction. -/
theorem quotientSheafMap_isIso_of_locallySurjective {S : Scheme.{u}}
    {B : AlgebraicSpace S} {U U' : Over B} (P : PreRelation U) (g : U' ⟶ U)
    (hP : P.IsPreEquivalence)
    (hg : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) g.left) :
    IsIso (P.quotientSheafMap g) := by
    let J := Scheme.fppfTopology.over S
    letI : Presheaf.IsLocallySurjective J
        (Functor.whiskerRight P.quotientMk uliftFunctor.{u + 1, u}) :=
      Presheaf.isLocallySurjective_of_surjective J _ (by
        intro T q
        obtain ⟨q⟩ := q
        refine Quot.inductionOn q ?_
        intro a
        exact ⟨ULift.up a, rfl⟩)
    letI : Sheaf.IsLocallySurjective P.quotientMap :=
      Presheaf.isLocallySurjective_comp J
        (Functor.whiskerRight P.quotientMk uliftFunctor.{u + 1, u})
        (toSheafify J (P.quotientPresheaf ⋙ uliftFunctor.{u + 1, u}))
    letI : Sheaf.IsLocallySurjective (toSheaf.map g.left) := by
      constructor
      intro T x
      refine J.superset_covering (S := Presheaf.imageSieve g.left x.down) ?_
        (hg.imageSieve_mem x.down)
      rintro Y f ⟨a, ha⟩
      exact ⟨ULift.up a, congrArg ULift.up ha⟩
    letI : Sheaf.IsLocallySurjective (toSheaf.map g.left ≫ P.quotientMap) :=
      inferInstance
    letI : Sheaf.IsLocallySurjective (P.quotientSheafMap g) :=
      Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
        (congrArg (fun f ↦ f.hom) (P.quotientMap_comp_quotientSheafMap g))
    letI := P.quotientSheafMap_isLocallyInjective g hP
    letI := Sheaf.mono_of_isLocallyInjective (P.quotientSheafMap g)
    exact isIso_of_mono_of_epi (P.quotientSheafMap g)

/-- A singleton fppf covering induces an isomorphism on the quotient sheaves of a
pre-equivalence relation and its restriction. -/
theorem quotientSheafMap_isIso_of_fppfCovering {S : Scheme.{u}}
    {B : AlgebraicSpace S} {U U' : Over B} (P : PreRelation U) (g : U' ⟶ U)
    (hP : P.IsPreEquivalence)
    [FppfCovering (fun _ : PUnit ↦ U'.left) (fun _ ↦ g.left)] :
    IsIso (P.quotientSheafMap g) := by
    rename_i hc
    have hflat : Flat g.left := hc.flat PUnit.unit
    have hlfp : LocallyOfFinitePresentation g.left := hc.locallyOfFinitePresentation PUnit.unit
    have hcov : Set.range (Points.map g.left) = Set.univ := by simpa only [Set.iUnion_const] using hc.covers
    letI : FppfCovering (X := U.left) (fun _ : PUnit.{1} ↦ U'.left) (fun _ ↦ g.left) :=
      @FppfCovering.mk S PUnit.{1} U.left (fun _ ↦ U'.left) (fun _ ↦ g.left)
        (fun _ ↦ hflat) (fun _ ↦ hlfp) (by simpa only [Set.iUnion_const] using hcov)
    apply P.quotientSheafMap_isIso_of_locallySurjective g hP
    exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac
      (Scheme.fppfTopology.over S)
      (show (Sigma.desc (fun _ : PUnit.{1} ↦ 𝟙 U'.left.functorOfPoints)) ≫ g.left =
        sheafCoproductDesc (fun _ : PUnit.{1} ↦ U'.left) (fun _ ↦ g.left) by
          apply Sigma.hom_ext
          intro i
          dsimp only [sheafCoproductDesc]
          rw [← Category.assoc, Sigma.ι_desc, Sigma.ι_desc, Category.id_comp])

end AlgebraicGeometry.AlgebraicSpace.PreRelation
