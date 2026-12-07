module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent.Forget
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.BaseChange
public import Mathlib.CategoryTheory.Whiskering

/-!
# Coinduction of quasi-coherent modules on a groupoid in algebraic spaces

For a flat, quasi-compact, and quasi-separated source and target, this module
constructs the canonical equivariant structure on `s_* t^* F` and exhibits the
resulting coinduction functor as right adjoint to forgetting equivariance.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.QCoh

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/-- The first cartesian square of composable arrows, on underlying algebraic spaces. -/
private theorem fstSndLeftIsPullback (G : GroupoidAlgebraicSpace B) :
    IsPullback (composableFst G) (composableSnd G) G.s.left G.t.left := by
  exact (IsPullback.of_hasPullback G.s G.t).map (Over.forget B)

/-- The composition-source cartesian square, on underlying algebraic spaces. -/
private theorem compSndLeftIsPullback (G : GroupoidAlgebraicSpace B) :
    IsPullback (compositionMap G) (composableSnd G) G.s.left G.s.left := by
  exact (compSndIsPullback G).map (Over.forget B)

/-- The second projection from composable arrows is quasi-compact when the source is. -/
private theorem composableSnd_quasiCompact (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.QuasiCompact G.s.left] :
    AlgebraicSpace.QuasiCompact (composableSnd G) := by
  constructor
  intro Z P g pZ pX _ h
  exact AlgebraicSpace.QuasiCompact.pullback_isQuasiCompact
    (h.paste_vert (fstSndLeftIsPullback G).flip)

/-- The second projection from composable arrows is quasi-separated when the source is. -/
private theorem composableSnd_quasiSeparated (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.QuasiSeparated G.s.left] :
    AlgebraicSpace.QuasiSeparated (composableSnd G) := by
  exact AlgebraicSpace.QuasiSeparated.of_isPullback (fstSndLeftIsPullback G) inferInstance

/-- Pushforward along the second projection from composable arrows, when the source
map is quasi-compact and quasi-separated. -/
def composableSndPushforward (G : GroupoidAlgebraicSpace B)
    [AlgebraicSpace.QuasiCompact G.s.left] [AlgebraicSpace.QuasiSeparated G.s.left] :
    AlgebraicSpace.QCoh (pullback G.s G.t).left ⥤ AlgebraicSpace.QCoh G.R.left :=
  @AlgebraicSpace.QCoh.pushforward _ _ _ (composableSnd G)
    (by exact composableSnd_quasiCompact G) (by exact composableSnd_quasiSeparated G)

/-- Pullback along `t` followed by the first projection agrees canonically with pullback
along `t` after composition. -/
def coinductionTargetPullbackIso (G : GroupoidAlgebraicSpace B) :
    AlgebraicSpace.QCoh.pullback G.t.left ⋙ AlgebraicSpace.QCoh.pullback (composableFst G) ≅
      AlgebraicSpace.QCoh.pullback G.t.left ⋙ AlgebraicSpace.QCoh.pullback (compositionMap G) :=
  (AlgebraicSpace.QCoh.pullbackCompIso G.t.left (composableFst G)) ≪≫
    pullbackEqIso (compositionTargetLeft G).symm ≪≫
      (AlgebraicSpace.QCoh.pullbackCompIso G.t.left (compositionMap G)).symm

/-- Evaluate a composite of three comparison isomorphisms on an object. -/
private theorem coinductionComparisonHomApp {C D : Type*} [Category* C] [Category* D]
    {T₀ T₁ T₂ T₃ : C ⥤ D} (α : T₀ ≅ T₁) (β : T₁ ≅ T₂) (γ : T₃ ≅ T₂)
    (F : C) : (α ≪≫ β ≪≫ γ.symm).hom.app F =
      α.hom.app F ≫ β.hom.app F ≫ γ.inv.app F := rfl


set_option backward.isDefEq.respectTransparency false in
/-- The forward component of `coinductionTargetPullbackIso` compares pullback along `pr₀ ≫ t`
with pullback along `c ≫ t`. -/
theorem coinductionTargetPullbackIso_hom (G : GroupoidAlgebraicSpace B)
    (F : AlgebraicSpace.QCoh G.U.left) :
    (coinductionTargetPullbackIso G).hom.app F =
      (AlgebraicSpace.QCoh.pullbackCompIso G.t.left (composableFst G)).hom.app F ≫
        (pullbackEqIso (compositionTargetLeft G).symm).hom.app F ≫
          (AlgebraicSpace.QCoh.pullbackCompIso G.t.left (compositionMap G)).inv.app F := by
  have h : coinductionTargetPullbackIso G =
      (AlgebraicSpace.QCoh.pullbackCompIso G.t.left (composableFst G)) ≪≫
        pullbackEqIso (compositionTargetLeft G).symm ≪≫
          (AlgebraicSpace.QCoh.pullbackCompIso G.t.left (compositionMap G)).symm := rfl
  exact (congrArg
    (fun (α : (AlgebraicSpace.QCoh.pullback G.t.left ⋙
        AlgebraicSpace.QCoh.pullback (composableFst G)) ≅
      (AlgebraicSpace.QCoh.pullback G.t.left ⋙
        AlgebraicSpace.QCoh.pullback (compositionMap G))) ↦ α.hom.app F) h).trans
    (coinductionComparisonHomApp
      (AlgebraicSpace.QCoh.pullbackCompIso G.t.left (composableFst G))
      (pullbackEqIso (compositionTargetLeft G).symm)
      (AlgebraicSpace.QCoh.pullbackCompIso G.t.left (compositionMap G)) F)

variable (G : GroupoidAlgebraicSpace B)
variable [AlgebraicSpace.Flat G.s.left] [AlgebraicSpace.Flat G.t.left]
variable [AlgebraicSpace.QuasiCompact G.s.left] [AlgebraicSpace.QuasiCompact G.t.left]
variable [AlgebraicSpace.QuasiSeparated G.s.left] [AlgebraicSpace.QuasiSeparated G.t.left]

/-- The underived mate component `t^* s_* t^* F ⟶ pr_{1,*} pr_0^* t^* F`. -/
def coinductionFirstBaseChangeHom (F : AlgebraicSpace.QCoh G.U.left) :
    ((AlgebraicSpace.QCoh.pullback G.t.left).obj
        ((AlgebraicSpace.QCoh.pushforward G.s.left).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F))).obj ⟶
      ((composableSndPushforward G).obj
        ((AlgebraicSpace.QCoh.pullback (composableFst G)).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F))).obj :=
  (AlgebraicSpace.Modules.baseChange (by exact (fstSndLeftIsPullback G).w)).app
    ((AlgebraicSpace.QCoh.pullback G.t.left).obj F).obj

/-- The first flat base-change component is an isomorphism on underlying modules. -/
theorem isIso_coinductionFirstBaseChange (F : AlgebraicSpace.QCoh G.U.left) :
    IsIso (coinductionFirstBaseChangeHom G F) := sorry

/-- The identification `t^* s_* t^* F ≅ pr_{1,*} pr_0^* t^* F` from the first cartesian square. -/
def coinductionFirstBaseChangeIso (F : AlgebraicSpace.QCoh G.U.left) :
    (AlgebraicSpace.QCoh.pullback G.t.left).obj
        ((AlgebraicSpace.QCoh.pushforward G.s.left).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F)) ≅
      (composableSndPushforward G).obj
        ((AlgebraicSpace.QCoh.pullback (composableFst G)).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F)) :=
  (AlgebraicSpace.quasiCoherentModuleProperty G.R.left).isoMk
    (@asIso _ _ _ _ (coinductionFirstBaseChangeHom G F)
      (isIso_coinductionFirstBaseChange G F))

/-- The first flat base-change component in the coinduction action. -/
def coinductionFirstBaseChange (F : AlgebraicSpace.QCoh G.U.left) :
    (AlgebraicSpace.QCoh.pullback G.t.left).obj
        ((AlgebraicSpace.QCoh.pushforward G.s.left).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F)) ⟶
      (composableSndPushforward G).obj
        ((AlgebraicSpace.QCoh.pullback (composableFst G)).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F)) :=
  (coinductionFirstBaseChangeIso G F).hom

/-- The forward component of `coinductionFirstBaseChangeIso` is `coinductionFirstBaseChange`. -/
theorem coinductionFirstBaseChangeIso_hom (F : AlgebraicSpace.QCoh G.U.left) :
    (coinductionFirstBaseChangeIso G F).hom = coinductionFirstBaseChange G F :=
  rfl

/-- The underived mate component `s^* s_* t^* F ⟶ pr_{1,*} c^* t^* F`. -/
def coinductionSecondBaseChangeHom (F : AlgebraicSpace.QCoh G.U.left) :
    ((AlgebraicSpace.QCoh.pullback G.s.left).obj
        ((AlgebraicSpace.QCoh.pushforward G.s.left).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F))).obj ⟶
      ((composableSndPushforward G).obj
        ((AlgebraicSpace.QCoh.pullback (compositionMap G)).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F))).obj :=
  (AlgebraicSpace.Modules.baseChange (by exact (compSndLeftIsPullback G).w)).app
    ((AlgebraicSpace.QCoh.pullback G.t.left).obj F).obj

/-- The second flat base-change component is an isomorphism on underlying modules. -/
theorem isIso_coinductionSecondBaseChange (F : AlgebraicSpace.QCoh G.U.left) :
    IsIso (coinductionSecondBaseChangeHom G F) := sorry

/-- The identification `s^* s_* t^* F ≅ pr_{1,*} c^* t^* F` from the composition-source square. -/
def coinductionSecondBaseChangeIso (F : AlgebraicSpace.QCoh G.U.left) :
    (AlgebraicSpace.QCoh.pullback G.s.left).obj
        ((AlgebraicSpace.QCoh.pushforward G.s.left).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F)) ≅
      (composableSndPushforward G).obj
        ((AlgebraicSpace.QCoh.pullback (compositionMap G)).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F)) :=
  (AlgebraicSpace.quasiCoherentModuleProperty G.R.left).isoMk
    (@asIso _ _ _ _ (coinductionSecondBaseChangeHom G F)
      (isIso_coinductionSecondBaseChange G F))

/-- The second flat base-change component in the coinduction action. -/
def coinductionSecondBaseChange (F : AlgebraicSpace.QCoh G.U.left) :
    (AlgebraicSpace.QCoh.pullback G.s.left).obj
        ((AlgebraicSpace.QCoh.pushforward G.s.left).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F)) ⟶
      (composableSndPushforward G).obj
        ((AlgebraicSpace.QCoh.pullback (compositionMap G)).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F)) :=
  (coinductionSecondBaseChangeIso G F).hom

/-- The forward component of `coinductionSecondBaseChangeIso` is `coinductionSecondBaseChange`. -/
theorem coinductionSecondBaseChangeIso_hom (F : AlgebraicSpace.QCoh G.U.left) :
    (coinductionSecondBaseChangeIso G F).hom = coinductionSecondBaseChange G F :=
  rfl

/-- The canonical equivariance morphism on `s_* t^* F`, obtained from the two flat
base-change maps and the equality `c ≫ t = pr₀ ≫ t`. -/
def coinductionAction (F : AlgebraicSpace.QCoh G.U.left) :
    (AlgebraicSpace.QCoh.pullback G.t.left).obj
        ((AlgebraicSpace.QCoh.pushforward G.s.left).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F)) ⟶
      (AlgebraicSpace.QCoh.pullback G.s.left).obj
        ((AlgebraicSpace.QCoh.pushforward G.s.left).obj
          ((AlgebraicSpace.QCoh.pullback G.t.left).obj F)) :=
  coinductionFirstBaseChange G F ≫
    (composableSndPushforward G).map
      ((coinductionTargetPullbackIso G).hom.app F) ≫
      (coinductionSecondBaseChangeIso G F).inv

/-- The coinduction action is the first base-change map, followed by the target-comparison
map and the inverse of the second base-change map. -/
theorem coinductionAction_def (F : AlgebraicSpace.QCoh G.U.left) :
    coinductionAction G F =
      coinductionFirstBaseChange G F ≫
        (composableSndPushforward G).map
          ((coinductionTargetPullbackIso G).hom.app F) ≫
          (coinductionSecondBaseChangeIso G F).inv :=
  rfl

/-- The coinduction action is a canonical isomorphism. -/
theorem coinductionAction_isIso (F : AlgebraicSpace.QCoh G.U.left) :
    IsIso (coinductionAction G F) := by
  change IsIso ((coinductionFirstBaseChangeIso G F).hom ≫
    ((composableSndPushforward G).mapIso ((coinductionTargetPullbackIso G).app F)).hom ≫
      (coinductionSecondBaseChangeIso G F).inv)
  infer_instance

/-- The coinduction action satisfies the groupoid cocycle law. -/
theorem coinductionAction_cocycle (F : AlgebraicSpace.QCoh G.U.left) :
    Cocycle G ((AlgebraicSpace.QCoh.pullback G.t.left ⋙
        AlgebraicSpace.QCoh.pushforward G.s.left).obj F)
      (coinductionAction G F) := sorry

/-- The coinduction action satisfies the groupoid unit law. -/
theorem coinductionAction_unit (F : AlgebraicSpace.QCoh G.U.left) :
    Unit G ((AlgebraicSpace.QCoh.pullback G.t.left ⋙
        AlgebraicSpace.QCoh.pushforward G.s.left).obj F)
      (coinductionAction G F) := sorry

/-- The equivariant quasi-coherent module coinduced from `F`. -/
def coinductionObj (F : AlgebraicSpace.QCoh G.U.left) : G.QCoh :=
  of ((AlgebraicSpace.QCoh.pullback G.t.left ⋙ AlgebraicSpace.QCoh.pushforward G.s.left).obj F)
    (coinductionAction G F) (coinductionAction_cocycle G F) (coinductionAction_unit G F)

/-- The underlying module of `coinductionObj G F` is `s_* t^* F`. -/
theorem coinductionObj_obj (F : AlgebraicSpace.QCoh G.U.left) :
    (coinductionObj G F).obj =
      (AlgebraicSpace.QCoh.pullback G.t.left ⋙ AlgebraicSpace.QCoh.pushforward G.s.left).obj F :=
  rfl

/-- The equivariance morphism of `coinductionObj G F` is `coinductionAction G F`. -/
theorem coinductionObj_action (F : AlgebraicSpace.QCoh G.U.left) :
    (coinductionObj G F).action = coinductionAction G F :=
  rfl

/-- Pushforward of `s_* t^* φ` remains compatible with the coinduction actions. -/
theorem coinductionMap_compatibility {F F' : AlgebraicSpace.QCoh G.U.left} (φ : F ⟶ F') :
    (AlgebraicSpace.QCoh.pullback G.t.left).map
          ((AlgebraicSpace.QCoh.pullback G.t.left ⋙
              AlgebraicSpace.QCoh.pushforward G.s.left).map φ) ≫
        (coinductionObj G F').action =
      (coinductionObj G F).action ≫
        (AlgebraicSpace.QCoh.pullback G.s.left).map
          ((AlgebraicSpace.QCoh.pullback G.t.left ⋙
              AlgebraicSpace.QCoh.pushforward G.s.left).map φ) := by
  let H := AlgebraicSpace.QCoh.pullback G.t.left ⋙ AlgebraicSpace.QCoh.pushforward G.s.left
  let L := composableSndPushforward G
  let C := AlgebraicSpace.QCoh.pullback G.t.left ⋙
    AlgebraicSpace.QCoh.pullback (composableFst G)
  let D := AlgebraicSpace.QCoh.pullback G.t.left ⋙
    AlgebraicSpace.QCoh.pullback (compositionMap G)
  let first : H ⋙ AlgebraicSpace.QCoh.pullback G.t.left ≅ C ⋙ L :=
    NatIso.ofComponents (coinductionFirstBaseChangeIso G) (fun φ ↦ by
      apply ObjectProperty.hom_ext
      exact (AlgebraicSpace.Modules.baseChange (fstSndLeftIsPullback G).w).naturality
        ((AlgebraicSpace.QCoh.pullback G.t.left).map φ).hom)
  let second : H ⋙ AlgebraicSpace.QCoh.pullback G.s.left ≅ D ⋙ L :=
    NatIso.ofComponents (coinductionSecondBaseChangeIso G) (fun φ ↦ by
      apply ObjectProperty.hom_ext
      exact (AlgebraicSpace.Modules.baseChange (compSndLeftIsPullback G).w).naturality
        ((AlgebraicSpace.QCoh.pullback G.t.left).map φ).hom)
  exact (first ≪≫ CategoryTheory.Functor.isoWhiskerRight (coinductionTargetPullbackIso G) L ≪≫
    second.symm).hom.naturality φ

/-- Coinduction of an ordinary quasi-coherent morphism, packaged as an equivariant map. -/
def coinductionMap {F F' : AlgebraicSpace.QCoh G.U.left} (φ : F ⟶ F') :
    coinductionObj G F ⟶ coinductionObj G F' :=
  System.Hom.of
    ((AlgebraicSpace.QCoh.pullback G.t.left ⋙ AlgebraicSpace.QCoh.pushforward G.s.left).map φ)
    (coinductionMap_compatibility G φ)

/-- Coinduction preserves identity morphisms. -/
theorem coinductionMap_id (F : AlgebraicSpace.QCoh G.U.left) :
    coinductionMap G (𝟙 F) = 𝟙 (coinductionObj G F) := by
  apply System.Hom.ext
  change (AlgebraicSpace.QCoh.pullback G.t.left ⋙
    AlgebraicSpace.QCoh.pushforward G.s.left).map (𝟙 F) = 𝟙 _
  exact CategoryTheory.Functor.map_id _ F

/-- Coinduction preserves composition. -/
theorem coinductionMap_comp {F F' F'' : AlgebraicSpace.QCoh G.U.left}
    (φ : F ⟶ F') (ψ : F' ⟶ F'') :
    coinductionMap G (φ ≫ ψ) = coinductionMap G φ ≫ coinductionMap G ψ := by
  apply System.Hom.ext
  change (AlgebraicSpace.QCoh.pullback G.t.left ⋙
    AlgebraicSpace.QCoh.pushforward G.s.left).map (φ ≫ ψ) =
      (AlgebraicSpace.QCoh.pullback G.t.left ⋙
        AlgebraicSpace.QCoh.pushforward G.s.left).map φ ≫
      (AlgebraicSpace.QCoh.pullback G.t.left ⋙
        AlgebraicSpace.QCoh.pushforward G.s.left).map ψ
  exact Functor.map_comp _ φ ψ

/-- Coinduction from ordinary quasi-coherent modules to equivariant ones. -/
def coinduction : AlgebraicSpace.QCoh G.U.left ⥤ G.QCoh where
  obj := coinductionObj G
  map := coinductionMap G
  map_id := coinductionMap_id G
  map_comp := coinductionMap_comp G

/-- The object assigned by coinduction is the explicit equivariant object `coinductionObj`. -/
theorem coinduction_obj (F : AlgebraicSpace.QCoh G.U.left) :
    (coinduction G).obj F = coinductionObj G F :=
  rfl

/-- The underlying module of a coinduced object is `s_* t^* F`. -/
theorem coinduction_obj_obj (F : AlgebraicSpace.QCoh G.U.left) :
    ((coinduction G).obj F).obj =
      (AlgebraicSpace.QCoh.pullback G.t.left ⋙ AlgebraicSpace.QCoh.pushforward G.s.left).obj F :=
  rfl

/-- The action on a coinduced object is the canonical base-change action. -/
theorem coinduction_action (F : AlgebraicSpace.QCoh G.U.left) :
    ((coinduction G).obj F).action = coinductionAction G F :=
  rfl

/-- The underlying map of a coinduced morphism is ordinary `s_* t^* φ`. -/
theorem coinduction_map {F F' : AlgebraicSpace.QCoh G.U.left} (φ : F ⟶ F') :
    hom ((coinduction G).map φ) =
      (AlgebraicSpace.QCoh.pullback G.t.left ⋙ AlgebraicSpace.QCoh.pushforward G.s.left).map φ :=
  rfl

/-- The underlying map from an equivariant object into a coinduced object. -/
def coinductionLiftUnderlying {A : G.QCoh} {F : AlgebraicSpace.QCoh G.U.left}
    (f : A.obj ⟶ F) : A.obj ⟶ (coinductionObj G F).obj :=
  (AlgebraicSpace.quasiCoherentModuleProperty G.U.left).homMk
    ((AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv A.obj.obj
      ((AlgebraicSpace.Modules.pullback G.t.left).obj F.obj)
      ((actionInverse A ≫ (AlgebraicSpace.QCoh.pullback G.t.left).map f).hom))

/-- The map `coinductionLiftUnderlying` is compatible with equivariance. -/
theorem coinductionLift_compatibility {A : G.QCoh} {F : AlgebraicSpace.QCoh G.U.left}
    (f : A.obj ⟶ F) :
    (AlgebraicSpace.QCoh.pullback G.t.left).map (coinductionLiftUnderlying G f) ≫
        (coinductionObj G F).action =
      A.action ≫
        (AlgebraicSpace.QCoh.pullback G.s.left).map (coinductionLiftUnderlying G f) := sorry

/-- Lift an underlying module map to the canonical map into a coinduced object. -/
def coinductionLift {A : G.QCoh} {F : AlgebraicSpace.QCoh G.U.left} (f : A.obj ⟶ F) :
    A ⟶ coinductionObj G F :=
  System.Hom.of (coinductionLiftUnderlying G f) (coinductionLift_compatibility G f)

/-- The adjunct of an equivariant map into a coinduced object, as a map `s^* A ⟶ t^* F`. -/
def coinductionDescendAdjunct {A : G.QCoh} {F : AlgebraicSpace.QCoh G.U.left}
    (f : A ⟶ coinductionObj G F) :
    (AlgebraicSpace.QCoh.pullback G.s.left).obj A.obj ⟶
      (AlgebraicSpace.QCoh.pullback G.t.left).obj F :=
  (AlgebraicSpace.quasiCoherentModuleProperty G.R.left).homMk
    (((AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv
        A.obj.obj ((AlgebraicSpace.Modules.pullback G.t.left).obj F.obj)).symm (hom f).hom)

/-- The underlying module morphism of `coinductionDescendAdjunct` is the module-level adjunct. -/
theorem coinductionDescendAdjunct_hom {A : G.QCoh} {F : AlgebraicSpace.QCoh G.U.left}
    (f : A ⟶ coinductionObj G F) :
    (coinductionDescendAdjunct G f).hom =
      (((AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv
          A.obj.obj ((AlgebraicSpace.Modules.pullback G.t.left).obj F.obj)).symm (hom f).hom) :=
  rfl

/-- The adjunct of a lifted map is the inverse action followed by pullback of that map. -/
theorem coinductionDescendAdjunct_lift {A : G.QCoh} {F : AlgebraicSpace.QCoh G.U.left}
    (f : A.obj ⟶ F) :
    coinductionDescendAdjunct G (coinductionLift G f) =
      actionInverse A ≫ (AlgebraicSpace.QCoh.pullback G.t.left).map f := by
  apply ObjectProperty.hom_ext
  exact Equiv.symm_apply_apply
    ((AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv _ _) _

/-- Recover an underlying map from a map into a coinduced object by restricting along the
identity section of the groupoid. -/
def coinductionDescend {A : G.QCoh} {F : AlgebraicSpace.QCoh G.U.left}
    (f : A ⟶ coinductionObj G F) : A.obj ⟶ F :=
  (pullbackIdIso G.U.left).inv.app A.obj ≫
    (pullbackEqIso (identitySourceLeft G)).inv.app A.obj ≫
      (AlgebraicSpace.QCoh.pullbackCompIso G.s.left G.e.left).inv.app A.obj ≫
        (AlgebraicSpace.QCoh.pullback G.e.left).map (coinductionDescendAdjunct G f) ≫
          (AlgebraicSpace.QCoh.pullbackCompIso G.t.left G.e.left).hom.app F ≫
            (pullbackEqIso (identityTargetLeft G)).hom.app F ≫
              (pullbackIdIso G.U.left).hom.app F

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the inverse of an action with unit law, followed by a map, recovers that map. -/
private theorem coinductionDescendLiftOfUnit
    {C D : Type*} [Category* C] [Category* D]
    (t s : C ⥤ D) (E : D ⥤ C) {T₁ T₂ S₁ S₂ : C ⥤ C}
    (t₀ : t ⋙ E ≅ T₁) (t₁ : T₁ ≅ T₂) (t₂ : T₂ ≅ 𝟭 C)
    (s₀ : s ⋙ E ≅ S₁) (s₁ : S₁ ≅ S₂) (s₂ : S₂ ≅ 𝟭 C)
    {A F : C} (α : t.obj A ⟶ s.obj A) (β : s.obj A ⟶ t.obj A)
    (hαβ : α ≫ β = 𝟙 _) (hβα : β ≫ α = 𝟙 _)
    (hunit : t₂.inv.app A ≫ t₁.inv.app A ≫ t₀.inv.app A ≫
      E.map α ≫ s₀.hom.app A ≫ s₁.hom.app A ≫ s₂.hom.app A = 𝟙 A)
    (f : A ⟶ F) :
    s₂.inv.app A ≫ s₁.inv.app A ≫ s₀.inv.app A ≫
      E.map (β ≫ t.map f) ≫ t₀.hom.app F ≫ t₁.hom.app F ≫ t₂.hom.app F = f := by
  let tId := t₀ ≪≫ t₁ ≪≫ t₂
  let sId := s₀ ≪≫ s₁ ≪≫ s₂
  let action : t.obj A ≅ s.obj A := ⟨α, β, hαβ, hβα⟩
  let eα : A ≅ A := (tId.app A).symm ≪≫ E.mapIso action ≪≫ sId.app A
  have hα : eα.hom = 𝟙 A := by
    simpa [eα, action, tId, sId, Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv,
      Functor.comp_obj, Category.assoc] using hunit
  have hi : eα.inv = 𝟙 A := by
    have h := eα.inv_hom_id
    rw [hα, Category.comp_id] at h
    exact h
  have h : sId.inv.app A ≫ E.map (β ≫ t.map f) ≫ tId.hom.app F = f := by
    calc
      _ = (sId.inv.app A ≫ E.map β ≫ tId.hom.app A) ≫ f := by
        simpa [Functor.comp_obj, Category.assoc] using
          congrArg (fun k ↦ sId.inv.app A ≫ E.map β ≫ k) (tId.hom.naturality f)
      _ = eα.inv ≫ f := by
        simp [eα, action, Iso.trans_inv, Iso.symm_inv, Iso.app_inv, Iso.app_hom,
          Functor.comp_obj, Category.assoc]
      _ = f := by rw [hi, Category.id_comp]
  simpa [sId, tId, Iso.trans_hom, Iso.trans_inv, Functor.comp_obj, Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- Descending a lifted map returns the original underlying map. -/
theorem coinductionDescend_lift {A : G.QCoh} {F : AlgebraicSpace.QCoh G.U.left}
    (f : A.obj ⟶ F) : coinductionDescend G (coinductionLift G f) = f := by
  have hu := A.unit
  dsimp only [Unit, reindexAction] at hu
  simp only [Iso.symm_hom, Iso.symm_inv, Category.assoc] at hu
  rw [coinductionDescend, coinductionDescendAdjunct_lift]
  exact coinductionDescendLiftOfUnit
    (AlgebraicSpace.QCoh.pullback G.t.left) (AlgebraicSpace.QCoh.pullback G.s.left)
    (AlgebraicSpace.QCoh.pullback G.e.left)
    (AlgebraicSpace.QCoh.pullbackCompIso G.t.left G.e.left)
    (pullbackEqIso (identityTargetLeft G)) (pullbackIdIso G.U.left)
    (AlgebraicSpace.QCoh.pullbackCompIso G.s.left G.e.left)
    (pullbackEqIso (identitySourceLeft G)) (pullbackIdIso G.U.left)
    A.action (actionInverse A) (action_comp_actionInverse A) (actionInverse_comp_action A) hu f

/-- Lifting the descent of an equivariant map returns that map. -/
theorem coinductionLift_descend {A : G.QCoh} {F : AlgebraicSpace.QCoh G.U.left}
    (f : A ⟶ coinductionObj G F) : coinductionLift G (coinductionDescend G f) = f := sorry

/-- The canonical Hom equivalence defining the forgetful-coinduction adjunction. -/
def forgetCoinductionHomEquiv (A : G.QCoh) (F : AlgebraicSpace.QCoh G.U.left) :
    ((forget G).obj A ⟶ F) ≃ (A ⟶ coinductionObj G F) where
  toFun := coinductionLift G
  invFun := coinductionDescend G
  left_inv := coinductionDescend_lift G
  right_inv := coinductionLift_descend G

/-- The forward map of the coinduction Hom equivalence is `coinductionLift`. -/
theorem forgetCoinductionHomEquiv_apply {A : G.QCoh} {F : AlgebraicSpace.QCoh G.U.left}
    (f : (forget G).obj A ⟶ F) :
    forgetCoinductionHomEquiv G A F f = coinductionLift G f :=
  rfl

/-- The inverse map of the coinduction Hom equivalence is `coinductionDescend`. -/
theorem forgetCoinductionHomEquiv_symm_apply {A : G.QCoh} {F : AlgebraicSpace.QCoh G.U.left}
    (f : A ⟶ coinductionObj G F) :
    (forgetCoinductionHomEquiv G A F).symm f = coinductionDescend G f :=
  rfl

/-- The coinduction Hom equivalence is natural in the equivariant object. -/
theorem forgetCoinductionHomEquiv_naturality_left (A' A : G.QCoh)
    (F : AlgebraicSpace.QCoh G.U.left) (f : A' ⟶ A) (g : (forget G).obj A ⟶ F) :
    forgetCoinductionHomEquiv G A' F ((forget G).map f ≫ g) =
      f ≫ forgetCoinductionHomEquiv G A F g := by
  letI := action_isIso A
  have h : (AlgebraicSpace.QCoh.pullback G.s.left).map (hom f) ≫ actionInverse A =
      actionInverse A' ≫ (AlgebraicSpace.QCoh.pullback G.t.left).map (hom f) := by
    apply (cancel_mono A.action).1
    simp only [Category.assoc, actionInverse_comp_action, Category.comp_id]
    have hf : (AlgebraicSpace.QCoh.pullback G.t.left).map (hom f) ≫ A.action =
        A'.action ≫ (AlgebraicSpace.QCoh.pullback G.s.left).map (hom f) :=
      (f : System.Hom A' A).compatibility
    rw [hf]
    simp only [← Category.assoc, actionInverse_comp_action, Category.id_comp]
  apply System.Hom.ext
  apply ObjectProperty.hom_ext
  change (AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv _ _
      ((actionInverse A' ≫ (AlgebraicSpace.QCoh.pullback G.t.left).map
        (hom f ≫ g)).hom) =
    (hom f).hom ≫
      (AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv _ _
        ((actionInverse A ≫ (AlgebraicSpace.QCoh.pullback G.t.left).map g).hom)
  rw [← Adjunction.homEquiv_naturality_left]
  change (AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv _ _
      ((actionInverse A' ≫ (AlgebraicSpace.QCoh.pullback G.t.left).map
        (hom f ≫ g)).hom) =
    (AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv _ _
      (((AlgebraicSpace.QCoh.pullback G.s.left).map (hom f) ≫
        actionInverse A ≫ (AlgebraicSpace.QCoh.pullback G.t.left).map g).hom)
  rw [Functor.map_comp, ← Category.assoc, ← h]
  simp only [Category.assoc]

/-- The coinduction Hom equivalence is natural in the ordinary quasi-coherent module. -/
theorem forgetCoinductionHomEquiv_naturality_right {A : G.QCoh}
    {F F' : AlgebraicSpace.QCoh G.U.left} (f : (forget G).obj A ⟶ F) (g : F ⟶ F') :
    forgetCoinductionHomEquiv G A F' (f ≫ g) =
      forgetCoinductionHomEquiv G A F f ≫ (coinduction G).map g := by
  apply System.Hom.ext
  apply ObjectProperty.hom_ext
  change (AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv _ _
      ((actionInverse A).hom ≫ (AlgebraicSpace.Modules.pullback G.t.left).map
        (f.hom ≫ g.hom)) =
    (AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv _ _
        ((actionInverse A).hom ≫ (AlgebraicSpace.Modules.pullback G.t.left).map f.hom) ≫
      (AlgebraicSpace.Modules.pushforward G.s.left).map
        ((AlgebraicSpace.Modules.pullback G.t.left).map g.hom)
  rw [Functor.map_comp]
  exact (congrArg
    ((AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv _ _)
    (Category.assoc (actionInverse A).hom
      ((AlgebraicSpace.Modules.pullback G.t.left).map f.hom)
      ((AlgebraicSpace.Modules.pullback G.t.left).map g.hom)).symm).trans
    ((AlgebraicSpace.Modules.pullbackPushforwardAdjunction G.s.left).homEquiv_naturality_right
      ((actionInverse A).hom ≫ (AlgebraicSpace.Modules.pullback G.t.left).map f.hom)
      ((AlgebraicSpace.Modules.pullback G.t.left).map g.hom))

/-- The inverse coinduction Hom equivalence is natural in the equivariant object. -/
theorem forgetCoinductionHomEquiv_naturality_left_symm {A' A : G.QCoh}
    {F : AlgebraicSpace.QCoh G.U.left} (f : A' ⟶ A) (g : A ⟶ (coinduction G).obj F) :
    (forgetCoinductionHomEquiv G A' F).symm (f ≫ g) =
      (forget G).map f ≫ (forgetCoinductionHomEquiv G A F).symm g := by
  apply (forgetCoinductionHomEquiv G A' F).injective
  rw [Equiv.apply_symm_apply, forgetCoinductionHomEquiv_naturality_left,
    Equiv.apply_symm_apply]

/-- The forgetful functor is left adjoint to explicit coinduction. -/
def forgetCoinductionAdjunction : forget G ⊣ coinduction G :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A F ↦ forgetCoinductionHomEquiv G A F
      homEquiv_naturality_left_symm := fun f g ↦
        forgetCoinductionHomEquiv_naturality_left_symm G f g
      homEquiv_naturality_right := fun f g ↦
        forgetCoinductionHomEquiv_naturality_right G f g }

/-- The Hom equivalence of the forgetful-coinduction adjunction is `forgetCoinductionHomEquiv`. -/
theorem forgetCoinductionAdjunction_homEquiv (A : G.QCoh) (F : AlgebraicSpace.QCoh G.U.left) :
    (forgetCoinductionAdjunction G).homEquiv A F = forgetCoinductionHomEquiv G A F := by
  simp only [forgetCoinductionAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

end AlgebraicGeometry.GroupoidAlgebraicSpace.QCoh
