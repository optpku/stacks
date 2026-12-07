module

public import Mathlib.CategoryTheory.Category.Cat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.OfScheme
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent

/-!
# Quasi-coherent modules on groupoids in algebraic spaces

Equivariant quasi-coherent modules on a groupoid in algebraic spaces, together with the
canonical comparison isomorphisms for ordinary quasi-coherent pullback along morphisms of
algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- Equal morphisms of algebraic spaces induce canonically isomorphic pullback functors on
quasi-coherent modules. -/
def pullbackEqIso {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f g : X ⟶ Y} (h : f = g) :
    AlgebraicSpace.QCoh.pullback f ≅ AlgebraicSpace.QCoh.pullback g :=
  eqToIso (congrArg AlgebraicSpace.QCoh.pullback h)

/-- Pullback of quasi-coherent modules along an identity morphism is canonically isomorphic
to the identity functor, by lifting `SmallEtaleModuleGlueing.modulesPullbackId`. -/
def pullbackIdIso {S : Scheme.{u}} (X : AlgebraicSpace S) :
    AlgebraicSpace.QCoh.pullback (𝟙 X) ≅ 𝟭 (AlgebraicSpace.QCoh X) :=
  NatIso.ofComponents
    (fun F ↦
      (AlgebraicSpace.quasiCoherentModuleProperty X).isoMk
        ((AlgebraicSpace.SmallEtaleModuleGlueing.modulesPullbackId X).app F.obj))
    (by
      intro F H f
      apply ObjectProperty.hom_ext
      exact (AlgebraicSpace.SmallEtaleModuleGlueing.modulesPullbackId X).hom.naturality
        f.hom)

/-- Pull an action morphism back along a map into its arrow space, including the canonical
comparison maps. -/
def reindexAction {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (target source : X ⟶ Y)
    (h : Z ⟶ X) (F : AlgebraicSpace.QCoh Y)
    (action : (AlgebraicSpace.QCoh.pullback target).obj F ⟶
      (AlgebraicSpace.QCoh.pullback source).obj F) :
    (AlgebraicSpace.QCoh.pullback (h ≫ target)).obj F ⟶
      (AlgebraicSpace.QCoh.pullback (h ≫ source)).obj F :=
  ((AlgebraicSpace.QCoh.pullbackCompIso target h).symm).hom.app F ≫
    (AlgebraicSpace.QCoh.pullback h).map action ≫
      ((AlgebraicSpace.QCoh.pullbackCompIso source h).symm).inv.app F

/-- The first projection from the space of composable arrows. -/
def composableFst {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    (pullback G.s G.t).left ⟶ G.R.left :=
  (pullback.fst G.s G.t).left

/-- The second projection from the space of composable arrows. -/
def composableSnd {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    (pullback G.s G.t).left ⟶ G.R.left :=
  (pullback.snd G.s G.t).left

/-- The composition map on the underlying algebraic spaces. -/
def compositionMap {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) :
    (pullback G.s G.t).left ⟶ G.R.left :=
  G.c.left

/-- On composable arrows, the source of the first arrow equals the target of the second. -/
theorem composableConditionLeft {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    composableFst G ≫ G.s.left = composableSnd G ≫ G.t.left := by
  exact congrArg (fun k ↦ k.left) (pullback.condition : pullback.fst G.s G.t ≫ G.s =
    pullback.snd G.s G.t ≫ G.t)

/-- The target of a composite is the target of the first arrow. -/
theorem compositionTargetLeft {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    compositionMap G ≫ G.t.left = composableFst G ≫ G.t.left := by
  exact congrArg (fun k ↦ k.left) G.comp_target

/-- The source of a composite is the source of the second arrow. -/
theorem compositionSourceLeft {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    compositionMap G ≫ G.s.left = composableSnd G ≫ G.s.left := by
  exact congrArg (fun k ↦ k.left) G.comp_source

/-- The target of an identity arrow is the underlying object. -/
theorem identityTargetLeft {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.e.left ≫ G.t.left = 𝟙 G.U.left := by
  exact congrArg (fun k ↦ k.left) G.identity_target

/-- The source of an identity arrow is the underlying object. -/
theorem identitySourceLeft {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) :
    G.e.left ≫ G.s.left = 𝟙 G.U.left := by
  exact congrArg (fun k ↦ k.left) G.identity_source

/-- The cocycle condition for an equivariance map `t^* F ⟶ s^* F`. -/
def Cocycle {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (F : AlgebraicSpace.QCoh G.U.left)
    (action : (AlgebraicSpace.QCoh.pullback G.t.left).obj F ⟶
      (AlgebraicSpace.QCoh.pullback G.s.left).obj F) : Prop :=
  reindexAction G.t.left G.s.left (composableFst G) F action ≫
      (pullbackEqIso (composableConditionLeft G)).hom.app F ≫
        reindexAction G.t.left G.s.left (composableSnd G) F action =
    (pullbackEqIso (compositionTargetLeft G)).inv.app F ≫
      reindexAction G.t.left G.s.left (compositionMap G) F action ≫
        (pullbackEqIso (compositionSourceLeft G)).hom.app F

/-- The unit condition for an equivariance map `t^* F ⟶ s^* F`. -/
def Unit {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (F : AlgebraicSpace.QCoh G.U.left)
    (action : (AlgebraicSpace.QCoh.pullback G.t.left).obj F ⟶
      (AlgebraicSpace.QCoh.pullback G.s.left).obj F) : Prop :=
  (pullbackIdIso G.U.left).inv.app F ≫
      (pullbackEqIso (identityTargetLeft G)).inv.app F ≫
        reindexAction G.t.left G.s.left G.e.left F action ≫
          (pullbackEqIso (identitySourceLeft G)).hom.app F ≫
            (pullbackIdIso G.U.left).hom.app F =
    𝟙 F

/-- A quasi-coherent module on a groupoid in algebraic spaces, with its equivariance map,
cocycle law, and unit law. -/
structure System {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) where
  /-- The underlying quasi-coherent module on the space of objects. -/
  obj : AlgebraicSpace.QCoh G.U.left
  /-- The equivariance map `t^* F ⟶ s^* F`. -/
  action : (AlgebraicSpace.QCoh.pullback G.t.left).obj obj ⟶
    (AlgebraicSpace.QCoh.pullback G.s.left).obj obj
  /-- The equivariance map satisfies the cocycle condition. -/
  cocycle : Cocycle G obj action
  /-- Pullback of the equivariance map along the identity section is the identity. -/
  unit : Unit G obj action

namespace System

/-- Construct an equivariant quasi-coherent module from its module, action, and laws. -/
def of {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (F : AlgebraicSpace.QCoh G.U.left)
    (action : (AlgebraicSpace.QCoh.pullback G.t.left).obj F ⟶
      (AlgebraicSpace.QCoh.pullback G.s.left).obj F)
    (cocycle : Cocycle G F action) (unit : Unit G F action) : System G :=
  ⟨F, action, cocycle, unit⟩

/-- An equivariant quasi-coherent module satisfies its cocycle and unit laws. -/
theorem spec {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (A : System G) :
    Cocycle G A.obj A.action ∧ Unit G A.obj A.action :=
  ⟨A.cocycle, A.unit⟩

/-- A morphism of equivariant quasi-coherent modules is a module morphism compatible with
their equivariance maps. -/
structure Hom {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (M N : System G) where
  /-- The underlying quasi-coherent-module morphism. -/
  hom : M.obj ⟶ N.obj
  /-- Compatibility with the equivariance maps. -/
  compatibility :
    (AlgebraicSpace.QCoh.pullback G.t.left).map hom ≫ N.action =
      M.action ≫ (AlgebraicSpace.QCoh.pullback G.s.left).map hom

namespace Hom

/-- Construct an equivariant morphism from an underlying compatible module morphism. -/
def of {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {M N : System G} (hom : M.obj ⟶ N.obj)
    (compatibility :
      (AlgebraicSpace.QCoh.pullback G.t.left).map hom ≫ N.action =
        M.action ≫ (AlgebraicSpace.QCoh.pullback G.s.left).map hom) : Hom M N :=
  ⟨hom, compatibility⟩

/-- Equivariant morphisms are determined by their underlying module morphisms. -/
theorem ext {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {M N : System G} {f g : Hom M N} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The identity module morphism is equivariant. -/
theorem id_compatibility {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} (A : System G) :
    (AlgebraicSpace.QCoh.pullback G.t.left).map (𝟙 A.obj) ≫ A.action =
      A.action ≫ (AlgebraicSpace.QCoh.pullback G.s.left).map (𝟙 A.obj) := by
  simp

/-- The identity equivariant morphism. -/
def id {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (A : System G) : Hom A A :=
  ⟨𝟙 A.obj, id_compatibility A⟩

/-- Compatibility with equivariance is preserved by composition. -/
theorem comp_compatibility {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupoidAlgebraicSpace B} {M N P : System G} (f : Hom M N) (g : Hom N P) :
    (AlgebraicSpace.QCoh.pullback G.t.left).map (f.hom ≫ g.hom) ≫ P.action =
      M.action ≫ (AlgebraicSpace.QCoh.pullback G.s.left).map (f.hom ≫ g.hom) := by
  calc
    _ = ((AlgebraicSpace.QCoh.pullback G.t.left).map f.hom ≫
        (AlgebraicSpace.QCoh.pullback G.t.left).map g.hom) ≫ P.action := by
      rw [Functor.map_comp]
    _ = (AlgebraicSpace.QCoh.pullback G.t.left).map f.hom ≫
        ((AlgebraicSpace.QCoh.pullback G.t.left).map g.hom ≫ P.action) := by
      simp only [Category.assoc]
    _ = (AlgebraicSpace.QCoh.pullback G.t.left).map f.hom ≫
        (N.action ≫ (AlgebraicSpace.QCoh.pullback G.s.left).map g.hom) := by
      rw [g.compatibility]
    _ = ((AlgebraicSpace.QCoh.pullback G.t.left).map f.hom ≫ N.action) ≫
        (AlgebraicSpace.QCoh.pullback G.s.left).map g.hom := by
      simp only [Category.assoc]
    _ = (M.action ≫ (AlgebraicSpace.QCoh.pullback G.s.left).map f.hom) ≫
        (AlgebraicSpace.QCoh.pullback G.s.left).map g.hom := by
      rw [f.compatibility]
    _ = _ := by
      simp only [Functor.map_comp, Category.assoc]

/-- Composition of equivariant morphisms. -/
def comp {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {M N P : System G} (f : Hom M N) (g : Hom N P) : Hom M P :=
  ⟨f.hom ≫ g.hom, comp_compatibility f g⟩

/-- Left identity for equivariant morphisms. -/
theorem id_comp {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {M N : System G} (f : Hom M N) : comp (id M) f = f := by
  apply ext
  simp [comp, id]

/-- Right identity for equivariant morphisms. -/
theorem comp_id {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {M N : System G} (f : Hom M N) : comp f (id N) = f := by
  apply ext
  simp [comp, id]

/-- Associativity of equivariant morphisms. -/
theorem assoc {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {M N P Q : System G} (f : Hom M N) (g : Hom N P) (h : Hom P Q) :
    comp (comp f g) h = comp f (comp g h) := by
  apply ext
  simp [comp]

end Hom

end System

/-- The explicit category structure on equivariant quasi-coherent systems. -/
@[reducible] def systemCategory {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) : Category (System G) where
  Hom := System.Hom
  id := System.Hom.id
  comp := System.Hom.comp
  id_comp := System.Hom.id_comp
  comp_id := System.Hom.comp_id
  assoc := System.Hom.assoc

/-- The category of equivariant quasi-coherent modules on a groupoid in algebraic spaces. -/
def QCoh {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B) : Cat :=
  @Cat.of (System G) (systemCategory G)

namespace QCoh

/-- Construct an object of `G.QCoh` from a module, action, cocycle law, and unit law. -/
def of {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (F : AlgebraicSpace.QCoh G.U.left)
    (action : (AlgebraicSpace.QCoh.pullback G.t.left).obj F ⟶
      (AlgebraicSpace.QCoh.pullback G.s.left).obj F)
    (cocycle : Cocycle G F action) (unit : Unit G F action) : G.QCoh :=
  System.of F action cocycle unit

/-- The underlying quasi-coherent module of an equivariant object. -/
def obj {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (A : G.QCoh) : AlgebraicSpace.QCoh G.U.left :=
  System.obj A

/-- The equivariance map of an equivariant quasi-coherent module. -/
def action {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    (A : G.QCoh) :
    (AlgebraicSpace.QCoh.pullback G.t.left).obj A.obj ⟶
      (AlgebraicSpace.QCoh.pullback G.s.left).obj A.obj :=
  System.action A

/-- The underlying module map of an equivariant morphism. -/
def hom {S : Scheme.{u}} {B : AlgebraicSpace S} {G : GroupoidAlgebraicSpace B}
    {M N : G.QCoh} (f : M ⟶ N) : M.obj ⟶ N.obj :=
  (f : System.Hom M N).hom

end QCoh

/-! ### Comparison with the scheme-groupoid presentation

For a groupoid scheme, `ofScheme` regards its object and arrow schemes as represented
algebraic spaces.  The following comparison restricts the resulting algebraic-space
systems back to the underlying schemes.  The action is transported through the canonical
pullback comparison isomorphisms, so the comparison records the same `t^* F ⟶ s^* F`
orientation as the scheme-groupoid definition.
-/
namespace SchemeComparison

/-- The underlying scheme module obtained by restricting an algebraic-space system on
`ofScheme G` to the object scheme of `G`. -/
noncomputable def restrictSystemObj {S : Scheme.{u}} (G : GroupoidScheme S)
    (E : System (ofScheme G)) : Scheme.QCoh G.U.left :=
  (AlgebraicSpace.QCoh.restrictToScheme G.U).obj E.obj

/-- The equivariance map obtained by restricting an algebraic-space system to the scheme
groupoid.  The two `restrictPullbackIso` components transport the action across the
canonical scheme/algebraic-space pullback comparisons. -/
noncomputable def restrictSystemAction {S : Scheme.{u}} (G : GroupoidScheme S)
    (E : System (ofScheme G)) :
    (Scheme.QCoh.pullback G.t.left).obj (restrictSystemObj G E) ⟶
      (Scheme.QCoh.pullback G.s.left).obj (restrictSystemObj G E) :=
  ((AlgebraicSpace.QCoh.restrictPullbackIso G.t).inv.app E.obj) ≫
    (AlgebraicSpace.QCoh.restrictToScheme G.R).map E.action ≫
      (AlgebraicSpace.QCoh.restrictPullbackIso G.s).hom.app E.obj

/-- Restriction transports the cocycle law to the scheme-groupoid cocycle law. -/
theorem restrictSystemAction_cocycle {S : Scheme.{u}} (G : GroupoidScheme S)
    (E : System (ofScheme G)) :
    GroupoidScheme.Cocycle G (restrictSystemObj G E) (restrictSystemAction G E) := sorry

/-- Restriction transports the unit law to the scheme-groupoid unit law. -/
theorem restrictSystemAction_unit {S : Scheme.{u}} (G : GroupoidScheme S)
    (E : System (ofScheme G)) :
    GroupoidScheme.Unit G (restrictSystemObj G E) (restrictSystemAction G E) := sorry

/-- Restrict an algebraic-space system on `ofScheme G` to a system on the scheme groupoid. -/
def restrictSystem {S : Scheme.{u}} (G : GroupoidScheme S)
    (E : System (ofScheme G)) : GroupoidScheme.System G :=
  GroupoidScheme.System.of (restrictSystemObj G E) (restrictSystemAction G E)
    (restrictSystemAction_cocycle G E) (restrictSystemAction_unit G E)

/-- Transporting actions through natural comparison isomorphisms preserves compatibility. -/
private theorem transportActionCompatibility
    {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
    (L M : C ⥤ D) (L' M' : C' ⥤ D') (R : C ⥤ C') (T : D ⥤ D')
    (eL : L ⋙ T ≅ R ⋙ L') (eM : M ⋙ T ≅ R ⋙ M')
    {E F : C} (f : E ⟶ F) (a : L.obj E ⟶ M.obj E) (b : L.obj F ⟶ M.obj F)
    (hf : L.map f ≫ b = a ≫ M.map f) :
    L'.map (R.map f) ≫ (eL.inv.app F ≫ T.map b ≫ eM.hom.app F) =
      (eL.inv.app E ≫ T.map a ≫ eM.hom.app E) ≫ M'.map (R.map f) := by
  have hL : L'.map (R.map f) ≫ eL.inv.app F =
      eL.inv.app E ≫ T.map (L.map f) := eL.inv.naturality f
  have hM : T.map (M.map f) ≫ eM.hom.app F =
      eM.hom.app E ≫ M'.map (R.map f) := eM.hom.naturality f
  calc
    _ = (eL.inv.app E ≫ T.map (L.map f)) ≫ (T.map b ≫ eM.hom.app F) := by
      erw [← Category.assoc, hL]
      rfl
    _ = eL.inv.app E ≫ (T.map (L.map f) ≫ T.map b) ≫ eM.hom.app F := by
      simp only [Category.assoc]
    _ = eL.inv.app E ≫ T.map (a ≫ M.map f) ≫ eM.hom.app F := by
      erw [← T.map_comp, hf]
    _ = eL.inv.app E ≫ T.map a ≫ (eM.hom.app E ≫ M'.map (R.map f)) := by
      erw [T.map_comp, Category.assoc, hM]
      rfl
    _ = _ := by
      simp only [Category.assoc]

/-- Restriction preserves the equivariance compatibility equation on morphisms. -/
theorem restrictSystemMap_compatibility {S : Scheme.{u}} (G : GroupoidScheme S)
    {E F : System (ofScheme G)} (f : System.Hom E F) :
    (Scheme.QCoh.pullback G.t.left).map
        ((AlgebraicSpace.QCoh.restrictToScheme G.U).map f.hom) ≫
      (restrictSystem G F).action =
    (restrictSystem G E).action ≫
      (Scheme.QCoh.pullback G.s.left).map
        ((AlgebraicSpace.QCoh.restrictToScheme G.U).map f.hom) := by
  exact transportActionCompatibility
    (AlgebraicSpace.QCoh.pullback (ofScheme G).t.left)
    (AlgebraicSpace.QCoh.pullback (ofScheme G).s.left)
    (Scheme.QCoh.pullback G.t.left) (Scheme.QCoh.pullback G.s.left)
    (AlgebraicSpace.QCoh.restrictToScheme G.U)
    (AlgebraicSpace.QCoh.restrictToScheme G.R)
    (AlgebraicSpace.QCoh.restrictPullbackIso G.t)
    (AlgebraicSpace.QCoh.restrictPullbackIso G.s)
    f.hom E.action F.action f.compatibility

/-- The canonical functor from algebraic-space systems on `ofScheme G` to scheme-groupoid
systems. -/
def restrictSystemMap {S : Scheme.{u}} (G : GroupoidScheme S)
    {E F : System (ofScheme G)} (f : System.Hom E F) :
    GroupoidScheme.System.Hom (restrictSystem G E) (restrictSystem G F) :=
  GroupoidScheme.System.Hom.of
    ((AlgebraicSpace.QCoh.restrictToScheme G.U).map f.hom)
    (restrictSystemMap_compatibility G f)

/-- Restriction is functorial on systems. -/
def restrictSystemFunctor {S : Scheme.{u}} (G : GroupoidScheme S) :
    (GroupoidAlgebraicSpace.QCoh (ofScheme G)) ⥤ GroupoidScheme.QCoh G where
  obj := restrictSystem G
  map := restrictSystemMap G
  map_id E := by
    apply GroupoidScheme.System.Hom.ext
    change ((AlgebraicSpace.QCoh.restrictToScheme G.U).map (𝟙 E.obj)) = 𝟙 _
    exact (AlgebraicSpace.QCoh.restrictToScheme G.U).map_id E.obj
  map_comp f g := by
    apply GroupoidScheme.System.Hom.ext
    change ((AlgebraicSpace.QCoh.restrictToScheme G.U).map (f.hom ≫ g.hom)) =
      (AlgebraicSpace.QCoh.restrictToScheme G.U).map f.hom ≫
        (AlgebraicSpace.QCoh.restrictToScheme G.U).map g.hom
    exact (AlgebraicSpace.QCoh.restrictToScheme G.U).map_comp f.hom g.hom

/-- The scheme-groupoid and represented algebraic-space system categories are equivalent.

This is the comparison bridge between the scheme-groupoid formulation of 03LI and the
represented algebraic-space formulation of 0441; the functor above fixes the underlying
module restriction and transports the action through the canonical comparison maps. -/
theorem restrictSystemFunctor_isEquivalence {S : Scheme.{u}} (G : GroupoidScheme S) :
    (restrictSystemFunctor G).IsEquivalence := sorry

end SchemeComparison

end AlgebraicGeometry.GroupoidAlgebraicSpace
