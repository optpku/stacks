module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small.RingedTopos
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.Comparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.AffineFppf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Flat
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.SiteSized
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Fppf.DirectImageLift
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Lifted fppf modules and small-étale flat base change

The base schemes lie in `u`, while coefficient rings and module section
carriers lie in `u + 1`. Flat base change is defined by the cartesian
small-étale comparison along every morphism over a flat scheme map.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ObjectProperty CategoryTheory.Limits Opposite
open FiberedCategoryOver.Groupoids RingedSite.Hom
open scoped Bicategory
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicStack
variable {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]

/-- Fppf module sheaves with the same carrier universe as `QC(X)`. -/
abbrev LiftedFppfModules := RingedSite.ModuleCat.{u + 1} (liftedFppfRingedSite X)

namespace CoefficientLift

/-- The lifted original fppf coefficients agree with the actual lifted
structure sheaf by identity maps on `ULift` global sections. -/
abbrev coefficientIso :
    SheafOfModules.UniverseLift.ring (ringedSite X).structureSheaf ≅
      (liftedFppfRingedSite X).structureSheaf :=
  fppfCoefficientIso X

/-- Lift both section carriers and scalar rings, then transport along the
specified identity-on-sections coefficient isomorphism. This functor is not
asserted to be essentially surjective onto all large modules. -/
abbrev modules : fppfModules X ⥤ LiftedFppfModules X :=
  fppfModuleUniverseLift X

omit [AlgebraicStack X] in
/-- Sections of the comparison are literally universe lifts. -/
theorem modules_carrier (M : fppfModules X) (V : X.totalᵒᵖ) :
    (((modules X).obj M).val.obj V : Type (u + 1)) =
      ULift.{u + 1} (M.val.obj V) := rfl

omit [AlgebraicStack X] in
/-- The comparison lifts each restriction map. -/
@[simp] theorem modules_restriction_up (M : fppfModules X)
    {V W : X.totalᵒᵖ} (f : V ⟶ W) (m : M.val.obj V) :
    ((modules X).obj M).val.map f (ULift.up m) =
      ULift.up (M.val.map f m) := rfl

omit [AlgebraicStack X] in
/-- The comparison lifts the specified module morphism. -/
@[simp] theorem modules_map_up {M N : fppfModules X} (f : M ⟶ N)
    (V : X.totalᵒᵖ) (m : M.val.obj V) :
    ((modules X).map f).val.app V (ULift.up m) =
      ULift.up (f.val.app V m) := rfl

instance modules_additive : (modules X).Additive where
  map_add := by intros; ext V m; rfl

/-- Changing scalar rings retains the underlying additive presheaf, so the
sheaf condition descends along an inclusion of topologies. Keeping this
calculation abstract avoids unfolding the geometric coefficient sheaves. -/
private theorem restrictScalars_isSheaf_of_le.{v, w, r, z}
    {C : Type v} [Category.{w} C] {J K : GrothendieckTopology C}
    {R T : Cᵒᵖ ⥤ RingCat.{r}} (α : R ⟶ T)
    (M : PresheafOfModules.{z} T) (hJK : J ≤ K)
    (hM : Presheaf.IsSheaf K M.presheaf) :
    Presheaf.IsSheaf J ((PresheafOfModules.restrictScalars α).obj M).presheaf :=
  Presheaf.IsSheaf.of_le hJK hM

end CoefficientLift

/-- The two lifted coefficient presentations agree by the actual identity
maps of global-section rings. -/
def liftedEtaleToFppfCoefficients :
    (commEtaleRingedSiteLift X).structureSheaf.obj ⟶
      (liftedFppfStructureSheaf X).obj where
  app _ := 𝟙 _
  naturality := by intros; rfl

/-- The fppf sheaf condition implies the étale sheaf condition after this
identity-on-carriers coefficient restriction. -/
theorem liftedRestriction_isSheaf (M : LiftedFppfModules X) :
    Presheaf.IsSheaf X.etaleTopology
      ((PresheafOfModules.restrictScalars (liftedEtaleToFppfCoefficients X)).obj
        M.val).presheaf := by
  exact CoefficientLift.restrictScalars_isSheaf_of_le
    (liftedEtaleToFppfCoefficients X) M.val
    (etaleTopology_le_fppfTopology X) M.isSheaf

/-- Actual restriction from fppf to étale modules; all section carriers and
restriction maps are retained. -/
def liftedFppfToEtale : LiftedFppfModules X ⥤
    RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X) where
  obj M := ⟨(PresheafOfModules.restrictScalars (liftedEtaleToFppfCoefficients X)).obj M.val,
    liftedRestriction_isSheaf X M⟩
  map f := ⟨(PresheafOfModules.restrictScalars (liftedEtaleToFppfCoefficients X)).map f.val⟩
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- These are lifted global-section rings, with their genuine commutative
ring structure. -/
instance liftedFppfCoeffCommRing (x : X.totalᵒᵖ) :
    CommRing ((liftedFppfStructureSheaf X).obj.obj x) := by
  change CommRing (ULift.{u + 1} Γ((X.p.obj x.unop).left, ⊤))
  infer_instance

/-- The tensor comparison sends `1 ⊗ m` to the restriction of `m`. -/
def liftedModuleBaseChange (M : LiftedFppfModules X) {x y : X.total} (φ : x ⟶ y) :
    (ModuleCat.extendScalars.{u + 1, u + 1, u + 1}
      (((liftedFppfStructureSheaf X).obj.map φ.op).hom)).obj
        (M.val.obj (op y)) ⟶ M.val.obj (op x) :=
  ((ModuleCat.extendRestrictScalarsAdj.{u + 1, u + 1, u + 1}
      (((liftedFppfStructureSheaf X).obj.map φ.op).hom)).homEquiv _ _).symm
    (M.val.map φ.op)

/-- The tensor base-change condition along flat morphisms between affine objects. -/
def liftedFlatBaseChange (M : LiftedFppfModules X) : Prop :=
  ∀ {x y : X.total} (φ : x ⟶ y),
    IsAffine (X.p.obj x).left → IsAffine (X.p.obj y).left →
      AlgebraicGeometry.Flat (X.p.map φ).left → IsIso (liftedModuleBaseChange X M φ)

/-- Universe-lifted ring map `𝒪_{U_étale}(W) ⟶ 𝒪_X((smallEtaleEval x).obj W)`. -/
def restrictRingHomLift {x : X.total} (W : (X.p.obj x).left.Etale) :
    (Scheme.Etale.Small.liftedStructureSheaf (X.p.obj x).left).obj.obj (op W) ⟶
      (commEtaleRingedSiteLift X).structureSheaf.obj.obj (op ((smallEtaleEval x).obj W)) :=
  RingCat.ofHom (RingHom.ulift (R := Γ(W.left, ⊤))
    (S := Γ((X.p.obj ((smallEtaleEval x).obj W)).left, ⊤)) (restrictRingHom x W).hom)

/-- Unfolding of `restrictRingHomLift` as the universe lift of `restrictRingHom`. -/
theorem restrictRingHomLift_apply {x : X.total}
    (W : (X.p.obj x).left.Etale)
    (r : (Scheme.Etale.Small.liftedStructureSheaf (X.p.obj x).left).obj.obj (op W)) :
    (restrictRingHomLift X W).hom r =
      ULift.up ((restrictRingHom x W).hom (ULift.down r)) := rfl

/-- The ring presheaf on `U_étale` with value the lifted `𝒪_X` at cartesian lifts. -/
def restrictEtaleRingLift (x : X.total) :
    ((X.p.obj x).left.Etale)ᵒᵖ ⥤ RingCat.{u + 1} :=
  (smallEtaleEval x).op ⋙ (commEtaleRingedSiteLift X).structureSheaf.obj

/-- Unfolding of `restrictEtaleRingLift` on an étale object. -/
theorem restrictEtaleRingLift_obj (x : X.total) (W : (X.p.obj x).left.Etale) :
    (restrictEtaleRingLift X x).obj (op W) =
      (commEtaleRingedSiteLift X).structureSheaf.obj.obj (op ((smallEtaleEval x).obj W)) := rfl

/-- `F` evaluated at cartesian lifts of `x`, as a presheaf of modules over
`restrictEtaleRingLift x`. -/
def restrictEtaleModulesLift
    (F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) (x : X.total) :
    PresheafOfModules.{u + 1} (restrictEtaleRingLift X x) :=
  (PresheafOfModules.pushforward₀ (smallEtaleEval x)
    (commEtaleRingedSiteLift X).structureSheaf.obj).obj F.val

/-- Unfolding of `restrictEtaleModulesLift` on an étale object. -/
theorem restrictEtaleModulesLift_obj
    (F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) (x : X.total)
    (W : (X.p.obj x).left.Etale) :
    (restrictEtaleModulesLift X F x).obj (op W) =
      F.val.obj (op ((smallEtaleEval x).obj W)) := rfl

/-- The natural map of ring presheaves `𝒪_{U_étale} ⟶ restrictEtaleRingLift x`. -/
def restrictRingNatTransLift (x : X.total) :
    (Scheme.Etale.Small.liftedStructureSheaf (X.p.obj x).left).obj ⟶
      restrictEtaleRingLift X x where
  app W := restrictRingHomLift X (x := x) W.unop
  naturality := by
    intro V W f
    ext r
    apply ULift.ext
    exact congrArg (fun g => g.hom r.down) ((restrictRingNatTrans x).naturality f)

/-- Components of `restrictRingNatTransLift` are `restrictRingHomLift`. -/
theorem restrictRingNatTransLift_app (x : X.total) (W : (X.p.obj x).left.Etale) :
    (restrictRingNatTransLift X x).app (op W) =
      restrictRingHomLift X (x := x) W := rfl

/-- The small-étale restriction `F|_{U_étale}` as a sheaf of lifted
`𝒪_{U_étale}`-modules, by cartesian-lift evaluation. -/
def restrictEtaleLift
    (F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) (x : X.total) :
    RingedSite.ModuleCat.{u + 1}
      (Scheme.Etale.Small.liftedRingedSite (X.p.obj x).left) where
  val :=
    (PresheafOfModules.restrictScalars (restrictRingNatTransLift X x)).obj
      (restrictEtaleModulesLift X F x)
  isSheaf := sorry

/-- At `W` étale over `U`, the value of `restrictEtaleLift F x` is `F` at a
cartesian lift of `x`, with scalars restricted along `restrictRingHomLift`. -/
theorem restrictEtaleLift_obj
    (F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) (x : X.total)
    (W : (X.p.obj x).left.Etale) :
    (restrictEtaleLift X F x).val.obj (op W) =
      (ModuleCat.restrictScalars (restrictRingHomLift X (x := x) W).hom).obj
        (F.val.obj (op ((smallEtaleEval x).obj W))) := rfl

/-- Compatibility of the lifted cartesian fill-in with small-étale structure
maps: `φring.comp αy = αx.comp a_small^♯`. -/
theorem restrictRingHomLift_fillIn {x y : X.total} (φ : x ⟶ y)
    (V' : (X.p.obj y).left.Etale) :
    ((commEtaleRingedSiteLift X).structureSheaf.obj.map (comparisonPushHom φ V').op).hom.comp
        (restrictRingHomLift X (x := y) V').hom =
      (restrictRingHomLift X (x := x)
          ((Scheme.smallEtalePullback (X.p.map φ).left).obj V')).hom.comp
        ((Scheme.Etale.Small.liftedRingedHom (X.p.map φ).left).structureSheafMap.hom.app
          (op V')).hom := by
  ext r
  apply ULift.ext
  exact RingHom.congr_fun (restrictRingHom_fillIn φ V') r.down

/-- The push-form comparison
`c_φ : F|_{V_étale} ⟶ a_small,*(F|_{U_étale})` of lifted `𝒪_{V_étale}`-modules,
with components `F(φ')` on cartesian fill-ins. -/
def liftedModuleComparisonPushforward {x y : X.total} (φ : x ⟶ y)
    (F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) :
    restrictEtaleLift X F y ⟶
      ((Scheme.Etale.Small.liftedRingedHom (X.p.map φ).left).modulePushforward.{u + 1}).obj
        (restrictEtaleLift X F x) where
  val :=
    { app := fun V' ↦
        let a := (X.p.map φ).left
        let U' := (Scheme.smallEtalePullback a).obj V'.unop
        let αy := (restrictRingHomLift X (x := y) V'.unop).hom
        let αx := (restrictRingHomLift X (x := x) U').hom
        let φring :=
          ((commEtaleRingedSiteLift X).structureSheaf.obj.map (comparisonPushHom φ V'.unop).op).hom
        let aSharp :=
          ((Scheme.Etale.Small.liftedRingedHom a).structureSheafMap.hom.app V').hom
        (ModuleCat.restrictScalars αy).map (F.val.map (comparisonPushHom φ V'.unop).op) ≫
          (ModuleCat.restrictScalarsComp'App αy φring (φring.comp αy) rfl _).inv ≫
            (ModuleCat.restrictScalarsCongr
                (restrictRingHomLift_fillIn X φ V'.unop)).hom.app _ ≫
              (ModuleCat.restrictScalarsComp'App aSharp αx (αx.comp aSharp) rfl _).hom
      naturality := by
        intro V W f
        ext m
        exact congrArg (fun g => g m) ((comparisonPush φ F.val.presheaf).naturality f) }

/-- On an étale object `V' ⟶ V`, the push-form comparison has the same
underlying abelian map as `F(φ')`. -/
theorem liftedModuleComparisonPushforward_app {x y : X.total} (φ : x ⟶ y)
    (F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X))
    (V' : (X.p.obj y).left.Etale) (m : (restrictEtaleLift X F y).val.obj (op V')) :
    (liftedModuleComparisonPushforward X φ F).val.app (op V') m =
      (F.val.map (comparisonPushHom φ V').op).hom m := rfl

/-- The small-étale comparison
`c_φ : a_small^*(F|_{V_étale}) ⟶ F|_{U_étale}` of lifted `𝒪_{U_étale}`-modules,
obtained as the adjunct of `liftedModuleComparisonPushforward`. -/
def liftedModuleComparison {x y : X.total} (φ : x ⟶ y)
    (F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) :
    ((Scheme.Etale.Small.liftedRingedHom (X.p.map φ).left).modulePullback.{u + 1}).obj
        (restrictEtaleLift X F y) ⟶
      restrictEtaleLift X F x :=
  (modulePullbackHomEquiv (Scheme.Etale.Small.liftedRingedHom (X.p.map φ).left)
      (restrictEtaleLift X F y) (restrictEtaleLift X F x)).symm
    (liftedModuleComparisonPushforward X φ F)

/-- `liftedModuleComparison φ F` is the adjunct of
`liftedModuleComparisonPushforward φ F`. -/
theorem liftedModuleComparison_adjunct {x y : X.total} (φ : x ⟶ y)
    (F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) :
    modulePullbackHomEquiv (Scheme.Etale.Small.liftedRingedHom (X.p.map φ).left)
        (restrictEtaleLift X F y) (restrictEtaleLift X F x)
        (liftedModuleComparison X φ F) =
      liftedModuleComparisonPushforward X φ F :=
  (modulePullbackHomEquiv (Scheme.Etale.Small.liftedRingedHom (X.p.map φ).left)
    (restrictEtaleLift X F y) (restrictEtaleLift X F x)).apply_symm_apply _

/-- A lifted étale `𝒪_X`-module has the flat base change property if `c_φ` is
an isomorphism whenever `φ` lies over a flat morphism of schemes. -/
@[mk_iff]
class HasFlatBaseChangeLift
    (F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) : Prop where
  /-- The comparison `c_φ` is an isomorphism along every flat lying-over morphism. -/
  comparison_isIso : ∀ {x y : X.total} (φ : x ⟶ y),
    AlgebraicGeometry.Flat (X.p.map φ).left → IsIso (liftedModuleComparison X φ F)

/-- Flat base change holds exactly when `c_φ` is an isomorphism whenever the
scheme morphism underlying `φ` is flat. -/
theorem hasFlatBaseChangeLift_spec
    (F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) :
    HasFlatBaseChangeLift X F ↔
      ∀ {x y : X.total} (φ : x ⟶ y),
        AlgebraicGeometry.Flat (X.p.map φ).left →
          IsIso (liftedModuleComparison X φ F) := hasFlatBaseChangeLift_iff X F

/-- The lifted étale structure sheaf has the flat base change property. -/
instance instHasFlatBaseChangeLiftUnit :
    HasFlatBaseChangeLift X
      (SheafOfModules.unit (commEtaleRingedSiteLift X).structureSheaf) := sorry

/-- The comparison `c_φ` is an isomorphism when `F` has lifted flat base change
and `φ` lies over a flat morphism. -/
instance instLiftedModuleComparisonIsIso
    {F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)}
    [hF : HasFlatBaseChangeLift X F] {x y : X.total} (φ : x ⟶ y)
    [hflat : AlgebraicGeometry.Flat (X.p.map φ).left] :
    IsIso (liftedModuleComparison X φ F) :=
  hF.comparison_isIso φ hflat

/-- The object property of lifted étale `𝒪_X`-modules with the flat base change
property. -/
abbrev hasFlatBaseChangeLift :
    ObjectProperty (RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) :=
  HasFlatBaseChangeLift X

/-- Membership in `hasFlatBaseChangeLift X` is the class `HasFlatBaseChangeLift`. -/
theorem mem_hasFlatBaseChangeLift
    (F : RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) :
    hasFlatBaseChangeLift X F ↔ HasFlatBaseChangeLift X F := Iff.rfl

/-- Locally quasi-coherent lifted étale modules with the flat base change
property. -/
abbrev liftedEtaleLqcohFbc :
    ObjectProperty (RingedSite.ModuleCat.{u + 1} (commEtaleRingedSiteLift X)) :=
  IsLocallyQuasiCoherentLift ⊓ HasFlatBaseChangeLift X

/-- The object property of fppf modules whose étale restriction is locally
quasi-coherent and has small-étale flat base change. -/
def liftedLqcohFbc : ObjectProperty (LiftedFppfModules X) :=
  (liftedEtaleLqcohFbc X).inverseImage (liftedFppfToEtale X)

/-- An fppf module lies in `liftedLqcohFbc` iff its étale restriction is
locally quasi-coherent and has the small-étale flat base change property. -/
theorem liftedLqcohFbc_iff (M : LiftedFppfModules X) :
    liftedLqcohFbc X M ↔
      IsLocallyQuasiCoherentLift ((liftedFppfToEtale X).obj M) ∧
        HasFlatBaseChangeLift X ((liftedFppfToEtale X).obj M) := Iff.rfl

/-- `liftedLqcohFbc` is the inverse image of lifted étale `LQCoh^{fbc}` along
`liftedFppfToEtale`. -/
theorem liftedLqcohFbc_eq :
    liftedLqcohFbc X = (liftedEtaleLqcohFbc X).inverseImage (liftedFppfToEtale X) := rfl

/-- Parasitic vanishing on flat objects, with no section-size restriction. -/
def liftedParasiticModules : ObjectProperty (LiftedFppfModules X) :=
  fun M => ∀ {U : Over S} (x : X.p.Fiber U),
    AlgebraicStack.Flat (YonedaSlice.representative x) →
      IsZero (M.val.obj (op (CategoryTheory.Functor.Fiber.fiberInclusion.obj x)))

namespace CoefficientLift

/-- Lifting coefficients commutes on sections with the specified push-form
small-étale comparison. The remaining pullback/tensor comparison is needed to
transfer invertibility of its adjunct. -/
@[simp] theorem modules_comparisonPushforward_up (M : fppfModules X)
    {x y : X.total} (φ : x ⟶ y) (W : (X.p.obj y).left.Etale)
    (m : (restrictEtale ((restriction X).obj M) y).val.obj (op W)) :
    (liftedModuleComparisonPushforward X φ
        ((liftedFppfToEtale X).obj ((modules X).obj M))).val.app (op W) (ULift.up m) =
      ULift.up ((moduleComparisonPushforwardOnEvaluation φ ((restriction X).obj M)).val.app
        (op W) m) := rfl

/-- Local quasi-coherence and flat base change are unchanged by lifting
both scalar rings and carriers. -/
theorem modules_lqcohFbc_iff (M : fppfModules X) :
    liftedLqcohFbc X ((modules X).obj M) ↔ FppfModules.lqcohFbc X M := sorry

/-- Parasitic vanishing is unchanged by coefficient lift. -/
theorem modules_parasitic_iff (M : fppfModules X) :
    liftedParasiticModules X ((modules X).obj M) ↔ FppfModules.parasitic X M := by
  rw [FppfModules.isParasitic_spec]
  constructor
  · intro h U x hx
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun a b => ?_⟩
    exact congrArg ULift.down
      ((ModuleCat.isZero_iff_subsingleton.mp (h x hx)).elim (ULift.up a) (ULift.up b))
  · intro h U x hx
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun a b => ?_⟩
    apply ULift.ext
    exact (ModuleCat.isZero_iff_subsingleton.mp (h x hx)).elim a.down b.down

end CoefficientLift

end AlgebraicGeometry.AlgebraicStack
