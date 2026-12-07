module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.FppfTensor
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.PullbackCoherence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Monoidal
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.SpaceComparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.StructureSheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.TensorUnit

/-!
# Affine tensor pullback of quasi-coherent modules

A morphism `f : Spec(B) ⟶ X` of an algebraic stack determines the tensor functor
`f* : QCoh(O_X) ⥤ ModuleCat B`, obtained by pulling back along `f` and evaluating
on the affine slice. A 2-arrow `f₁ ⟶ f₂` induces an isomorphism of these tensor
functors.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Functor CategoryTheory.ObjectProperty Opposite
open FiberedCategoryOver.Groupoids
open scoped Bicategory TensorProduct MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh

variable {S : Scheme.{u}}

/-- The identity object of `slice U`, playing the role of `Spec(B)` in the
fppf site of the slice. -/
def sliceId (U : Over S) : (GroupoidsOver.slice U).total :=
  Over.mk (𝟙 U)

/-- `sliceId U` is the identity morphism of `U`, as an object of `slice U`. -/
theorem sliceId_eq (U : Over S) : sliceId U = Over.mk (𝟙 U) :=
  rfl

/-- The ring map identifying `Γ(U.left, ⊤)` with the structure sheaf of
`slice U` at `sliceId U`. -/
def evalAffineRingHom (U : Over S) :
    Γ(U.left, ⊤) →+*
      (ringedSite (GroupoidsOver.slice U)).structureSheaf.obj.obj
        (op (sliceId U)) :=
  RingHom.id _

/-- `evalAffineRingHom U` is the identity ring homomorphism on global sections. -/
theorem evalAffineRingHom_eq (U : Over S) :
    evalAffineRingHom U = RingHom.id _ :=
  rfl

/-- Evaluation of a quasi-coherent module on the affine slice `U` at `sliceId U`,
as a functor to modules over `Γ(U.left, ⊤)`. -/
def evalAffine (U : Over S) [IsAffine U.left] :
    QCoh (GroupoidsOver.slice U) ⥤ ModuleCat.{u} Γ(U.left, ⊤) :=
  inclusion (GroupoidsOver.slice U) ⋙
    SheafOfModules.evaluation
      (ringedSite (GroupoidsOver.slice U)).structureSheaf (op (sliceId U)) ⋙
    ModuleCat.restrictScalars (evalAffineRingHom U)

/-- Objectwise, `evalAffine` evaluates at `sliceId U` and restricts scalars along
`evalAffineRingHom`. -/
theorem evalAffine_obj (U : Over S) [IsAffine U.left]
    (M : QCoh (GroupoidsOver.slice U)) :
    (evalAffine U).obj M =
      (ModuleCat.restrictScalars (evalAffineRingHom U)).obj
        ((SheafOfModules.evaluation
            (ringedSite (GroupoidsOver.slice U)).structureSheaf
            (op (sliceId U))).obj M.obj) :=
  rfl

/-- Morphisms are evaluated at `sliceId U` and then restricted along
`evalAffineRingHom`. -/
theorem evalAffine_map (U : Over S) [IsAffine U.left]
    {M N : QCoh (GroupoidsOver.slice U)} (φ : M ⟶ N) :
    (evalAffine U).map φ =
      (ModuleCat.restrictScalars (evalAffineRingHom U)).map
        ((SheafOfModules.evaluation
            (ringedSite (GroupoidsOver.slice U)).structureSheaf
            (op (sliceId U))).map φ.hom) :=
  rfl

/-- The tensor functor `f* : QCoh(O_X) ⥤ ModuleCat Γ(U.left, ⊤)` attached to a
morphism from an affine scheme. -/
def tensorPullback {X : GroupoidsOver S} [AlgebraicStack X] {U : Over S}
    [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) :
    QCoh X ⥤ ModuleCat.{u} Γ(U.left, ⊤) :=
  pullback f ⋙ evalAffine U

/-- `tensorPullback f` is pullback along `f` followed by affine evaluation. -/
theorem tensorPullback_obj {X : GroupoidsOver S} [AlgebraicStack X] {U : Over S}
    [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M : QCoh X) :
    (tensorPullback f).obj M = (evalAffine U).obj ((pullback f).obj M) :=
  rfl

/-- A 2-arrow `α : f₁ ⟶ f₂` induces an isomorphism of tensor functors
`f₁* ≅ f₂*`. -/
def tensorPullbackIso {X : GroupoidsOver S} [AlgebraicStack X] {U : Over S}
    [IsAffine U.left] {f1 f2 : GroupoidsOver.slice U ⟶ X} (α : f1 ⟶ f2) :
    tensorPullback f1 ≅ tensorPullback f2 :=
  isoWhiskerRight (pullbackIso (asIso α)).symm (evalAffine U)

/-- Components of `tensorPullbackIso α` are affine evaluation of
`(pullbackIso (asIso α)).symm`. -/
theorem tensorPullbackIso_hom_app {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] {f1 f2 : GroupoidsOver.slice U ⟶ X}
    (α : f1 ⟶ f2) (M : QCoh X) :
    (tensorPullbackIso α).hom.app M =
      (evalAffine U).map ((pullbackIso (asIso α)).inv.app M) :=
  rfl

/-- Affine evaluation of the structure sheaf of `slice U` is the regular module
`Γ(U.left, ⊤)`. -/
def evalAffine_structureSheaf (U : Over S) [IsAffine U.left] :
    (evalAffine U).obj (structureSheaf (GroupoidsOver.slice U)) ≅
      ModuleCat.of Γ(U.left, ⊤) Γ(U.left, ⊤) :=
  (ModuleCat.restrictScalarsId' (evalAffineRingHom U) rfl).app
    ((SheafOfModules.evaluation
        (ringedSite (GroupoidsOver.slice U)).structureSheaf
        (op (sliceId U))).obj
      (structureSheaf (GroupoidsOver.slice U)).obj)

/-- `evalAffine_structureSheaf` is restriction of scalars along the identity
ring map, evaluated on the unit module. -/
theorem evalAffine_structureSheaf_eq (U : Over S) [IsAffine U.left] :
    evalAffine_structureSheaf U =
      (ModuleCat.restrictScalarsId' (evalAffineRingHom U) rfl).app
        ((SheafOfModules.evaluation
            (ringedSite (GroupoidsOver.slice U)).structureSheaf
            (op (sliceId U))).obj
          (structureSheaf (GroupoidsOver.slice U)).obj) :=
  rfl

/-- The unit constraint of `f*`: pullback of `O_X` evaluates to `B`. -/
def tensorPullback_unit {X : GroupoidsOver S} [AlgebraicStack X] {U : Over S}
    [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) :
    (tensorPullback f).obj (structureSheaf X) ≅
      ModuleCat.of Γ(U.left, ⊤) Γ(U.left, ⊤) :=
  (evalAffine U).mapIso (structureSheafPullbackIso f) ≪≫
    evalAffine_structureSheaf U

/-- `tensorPullback_unit` is affine evaluation of the structure-sheaf pullback
isomorphism, followed by evaluation of `O` on `slice U`. -/
theorem tensorPullback_unit_eq {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) :
    tensorPullback_unit f =
      (evalAffine U).mapIso (structureSheafPullbackIso f) ≪≫
        evalAffine_structureSheaf U :=
  rfl

/-- Affine evaluation of a quasi-coherent module, before restriction of scalars
along `evalAffineRingHom`. -/
def evalAffine_evaluationIso (U : Over S) [IsAffine U.left]
    (F : QCoh (GroupoidsOver.slice U)) :
    (evalAffine U).obj F ≅
      (SheafOfModules.evaluation
          (ringedSite (GroupoidsOver.slice U)).structureSheaf
          (op (sliceId U))).obj F.obj :=
  (ModuleCat.restrictScalarsId' (evalAffineRingHom U) rfl).app _

/-- `evalAffine_evaluationIso` is restriction of scalars along the identity. -/
theorem evalAffine_evaluationIso_eq (U : Over S) [IsAffine U.left]
    (F : QCoh (GroupoidsOver.slice U)) :
    evalAffine_evaluationIso U F =
      (ModuleCat.restrictScalarsId' (evalAffineRingHom U) rfl).app
        ((SheafOfModules.evaluation
            (ringedSite (GroupoidsOver.slice U)).structureSheaf
            (op (sliceId U))).obj F.obj) :=
  rfl

/-- The image of `sliceId U` along `f`, playing the role of the image of `Spec(B)` in
`X`. -/
def tensorPullback_image {X : GroupoidsOver S} {U : Over S}
    (f : GroupoidsOver.slice U ⟶ X) : X.total :=
  (toCartesianBasedFunctor f).toFunctor.obj (sliceId U)

/-- `tensorPullback_image f` is the total functor of `f` applied to `sliceId U`. -/
theorem tensorPullback_image_eq {X : GroupoidsOver S} {U : Over S}
    (f : GroupoidsOver.slice U ⟶ X) :
    tensorPullback_image f =
      (toCartesianBasedFunctor f).toFunctor.obj (sliceId U) :=
  rfl

/-- The cartesian image of the identity slice object has base `U`. -/
theorem tensorPullback_image_base {X : GroupoidsOver S} {U : Over S}
    (f : GroupoidsOver.slice U ⟶ X) : X.p.obj (tensorPullback_image f) = U :=
  congrArg (fun F => F.obj (sliceId U)) (toCartesianBasedFunctor f).toBasedFunctor.w

instance tensorPullback_image_isAffine {X : GroupoidsOver S} {U : Over S}
    [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) :
    IsAffine (X.p.obj (tensorPullback_image f)).left := by
  rw [tensorPullback_image_base f]
  infer_instance

/-- Evaluation of the inclusion comparison of `QCoh.pullback` at `sliceId`. -/
def pullback_evalIso {X : GroupoidsOver S} [AlgebraicStack X] {U : Over S}
    [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M : QCoh X) :
    (SheafOfModules.evaluation
        (ringedSite (GroupoidsOver.slice U)).structureSheaf
        (op (sliceId U))).obj ((pullback f).obj M).obj ≅
      (SheafOfModules.evaluation
        (ringedSite (GroupoidsOver.slice U)).structureSheaf
        (op (sliceId U))).obj ((modulePullback f).obj M.obj) :=
  (SheafOfModules.evaluation
      (ringedSite (GroupoidsOver.slice U)).structureSheaf
      (op (sliceId U))).mapIso
    ((ObjectProperty.FullSubcategory.restrict.compιIso (modulePullback f)
        (modulePullback_le_inverseImage f)).app M)

/-- `pullback_evalIso` is evaluation of `restrict.compιIso`. -/
theorem pullback_evalIso_eq {X : GroupoidsOver S} [AlgebraicStack X] {U : Over S}
    [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M : QCoh X) :
    pullback_evalIso f M =
      (SheafOfModules.evaluation
          (ringedSite (GroupoidsOver.slice U)).structureSheaf
          (op (sliceId U))).mapIso
        ((ObjectProperty.FullSubcategory.restrict.compιIso (modulePullback f)
            (modulePullback_le_inverseImage f)).app M) :=
  rfl

/-- Affine evaluation of `f* M` compared with evaluation of `modulePullback f`. -/
def tensorPullback_moduleEvalIso {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M : QCoh X) :
    (tensorPullback f).obj M ≅
      (SheafOfModules.evaluation
          (ringedSite (GroupoidsOver.slice U)).structureSheaf
          (op (sliceId U))).obj ((modulePullback f).obj M.obj) :=
  evalAffine_evaluationIso U ((pullback f).obj M) ≪≫ pullback_evalIso f M

/-- `tensorPullback_moduleEvalIso` is affine evaluation followed by the inclusion
comparison of `QCoh.pullback`. -/
theorem tensorPullback_moduleEvalIso_eq {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M : QCoh X) :
    tensorPullback_moduleEvalIso f M =
      evalAffine_evaluationIso U ((pullback f).obj M) ≪≫ pullback_evalIso f M :=
  rfl

/-- The underlying type of affine evaluation of the pullback of a quasi-coherent module. -/
abbrev tensorPullback_evalType {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M : QCoh X) :
    Type u :=
  (tensorPullback f).obj M

/-- `tensorPullback_evalType` is the underlying type of affine evaluation. -/
theorem tensorPullback_evalType_eq {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M : QCoh X) :
    tensorPullback_evalType f M = ((tensorPullback f).obj M : Type u) :=
  rfl

/-- Transport an affine evaluation of `f* M` to a commutative section of `M` at
`f(sliceId)`. -/
def tensorPullback_toCommSection {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M : QCoh X)
    (x : tensorPullback_evalType f M) :
    ((toCommFppfModules X).obj M.obj).val.obj (op (tensorPullback_image f)) :=
  ((modulePullback_evalIso f M.obj (sliceId U)).hom
    ((tensorPullback_moduleEvalIso f M).hom x))

/-- Reverse transport from a commutative section of `M` at `f(sliceId)` to affine
evaluation of `f* M`. -/
def tensorPullback_ofCommSection {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M : QCoh X)
    (s : ((toCommFppfModules X).obj M.obj).val.obj (op (tensorPullback_image f))) :
    tensorPullback_evalType f M :=
  (tensorPullback_moduleEvalIso f M).inv
    ((modulePullback_evalIso f M.obj (sliceId U)).inv s)

section SectionTransport

variable {X : GroupoidsOver S} {U : Over S} (f : GroupoidsOver.slice U ⟶ X)

/-- The coefficient ring equivalence at the image of the identity slice object. -/
def tensorPullback_sectionRingEquiv : Γ(U.left, ⊤) ≃+*
    (commAssociatedStructureSheaf X .fppf).obj.obj (op (tensorPullback_image f)) :=
  structureSheafMap_appRingEquiv f (op (sliceId U))

local instance sectionRingEquiv_homInvPair :
    RingHomInvPair (tensorPullback_sectionRingEquiv f).toRingHom
      (tensorPullback_sectionRingEquiv f).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (tensorPullback_sectionRingEquiv f)

local instance sectionRingEquiv_invHomPair :
    RingHomInvPair (tensorPullback_sectionRingEquiv f).symm.toRingHom
      (tensorPullback_sectionRingEquiv f).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (tensorPullback_sectionRingEquiv f)

/-- The existing forward and reverse section transports form a semilinear
 equivalence over the actual coefficient ring equivalence. -/
def tensorPullback_commSectionEquiv [AlgebraicStack X] [IsAffine U.left]
    (M : QCoh X) :
    tensorPullback_evalType f M ≃ₛₗ[(tensorPullback_sectionRingEquiv f).toRingHom]
      ((toCommFppfModules X).obj M.obj).val.obj (op (tensorPullback_image f)) where
  toFun := tensorPullback_toCommSection f M
  invFun := tensorPullback_ofCommSection f M
  left_inv x := by
    simp [tensorPullback_toCommSection, tensorPullback_ofCommSection]
  right_inv x := by
    simp [tensorPullback_toCommSection, tensorPullback_ofCommSection]
  map_add' x y :=
    map_add ((modulePullback_evalIso f M.obj (sliceId U)).hom.hom.comp
      (tensorPullback_moduleEvalIso f M).hom.hom) x y
  map_smul' r x := by
    exact ((modulePullback_evalIso f M.obj (sliceId U)).hom.hom.comp
      (tensorPullback_moduleEvalIso f M).hom.hom).map_smul' r x

/-- Evaluation of the coefficient-transport tensor comparison, retaining its
 specified inverse coefficient transport. -/
def tensorPullback_commTensorIso [AlgebraicStack X] (M N : QCoh X) :
    (Fppf.moduleTensor M N).val.obj (op (tensorPullback_image f)) ≅
      ((toCommFppfModules X).obj (Fppf.tensor M N).obj).val.obj
        (op (tensorPullback_image f)) :=
  (SheafOfModules.evaluation
    (commAssociatedRingedSite X .fppf).structureSheaf
    (op (tensorPullback_image f))).mapIso
      (toFromCommFppfModulesIso (Fppf.moduleTensor M N)).symm

end SectionTransport

/-- Pure tensor of two commutative sections of `M` and `N` at `f(sliceId)`,
obtained from the already constructed universe-lifted bilinear comparison. -/
def tensorPullback_commTensorSection {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} (f : GroupoidsOver.slice U ⟶ X) (M N : QCoh X)
    (x : ((toCommFppfModules X).obj M.obj).val.obj (op (tensorPullback_image f)))
    (y : ((toCommFppfModules X).obj N.obj).val.obj (op (tensorPullback_image f))) :
    (Fppf.moduleTensor M N).val.obj (op (tensorPullback_image f)) :=
  ((Fppf.moduleTensorLiftBilinear
      ((toCommFppfModules X).obj M.obj)
      ((toCommFppfModules X).obj N.obj)).app
    (op (tensorPullback_image f)) (ULift.up x) (ULift.up y)).down

/-- The historical section pairing is exactly the actual pointwise
comparison, applied to a pure tensor of sections. -/
theorem tensorPullback_commTensorSection_eq_pointwiseComparison
    {X : GroupoidsOver S} [AlgebraicStack X] {U : Over S}
    (f : GroupoidsOver.slice U ⟶ X) (M N : QCoh X)
    (x : ((toCommFppfModules X).obj M.obj).val.obj (op (tensorPullback_image f)))
    (y : ((toCommFppfModules X).obj N.obj).val.obj (op (tensorPullback_image f))) :
    tensorPullback_commTensorSection f M N x y =
      Fppf.moduleTensorPointwiseComparison M N (op (tensorPullback_image f))
        (x ⊗ₜ y) := rfl

/-- Pure tensor of two affine evaluations, as a commutative section of `M ⊗ N` at
`f(sliceId)`. -/
def tensorPullback_tensorSection {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M N : QCoh X)
    (x : tensorPullback_evalType f M) (y : tensorPullback_evalType f N) :
    ((toCommFppfModules X).obj (Fppf.tensor M N).obj).val.obj
      (op (tensorPullback_image f)) :=
  ((Fppf.tensorComparison M N).val.app (op (tensorPullback_image f))).hom
    (tensorPullback_commTensorSection f M N
      (tensorPullback_toCommSection f M x)
      (tensorPullback_toCommSection f N y))

/-- The pairing of affine evaluations into evaluation of `f*(M ⊗ N)`. -/
def tensorPullback_tensorPair {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M N : QCoh X)
    (x : tensorPullback_evalType f M) (y : tensorPullback_evalType f N) :
    tensorPullback_evalType f (Fppf.tensor M N) :=
  tensorPullback_ofCommSection f (Fppf.tensor M N)
    (tensorPullback_tensorSection f M N x y)

/-- The tensor pairing of affine evaluations is additive and scalar-linear in each variable. -/
theorem tensorPullback_tensorBilinear_laws {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    (∀ x x' y, tensorPullback_tensorPair f M N (x + x') y =
      tensorPullback_tensorPair f M N x y + tensorPullback_tensorPair f M N x' y) ∧
    (∀ (r : Γ(U.left, ⊤)) x y, tensorPullback_tensorPair f M N (r • x) y =
      r • tensorPullback_tensorPair f M N x y) ∧
    (∀ x y y', tensorPullback_tensorPair f M N x (y + y') =
      tensorPullback_tensorPair f M N x y + tensorPullback_tensorPair f M N x y') ∧
    (∀ (r : Γ(U.left, ⊤)) x y, tensorPullback_tensorPair f M N x (r • y) =
      r • tensorPullback_tensorPair f M N x y) := sorry

/-- The bilinear pairing of affine evaluations into evaluation of `f*(M ⊗ N)`. -/
def tensorPullback_tensorBilinear {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M N : QCoh X) :
    tensorPullback_evalType f M →ₗ[Γ(U.left, ⊤)]
      tensorPullback_evalType f N →ₗ[Γ(U.left, ⊤)]
        tensorPullback_evalType f (Fppf.tensor M N) :=
  let laws := tensorPullback_tensorBilinear_laws f M N
  LinearMap.mk₂ Γ(U.left, ⊤) (tensorPullback_tensorPair f M N)
    (laws.1) (laws.2.1) (laws.2.2.1) (laws.2.2.2)

/-- The lax tensorator from the tensor of evaluations to evaluation of
`f*(M ⊗ N)`. Despite the historical name, this is the forward map;
its inverse is `tensorPullback_μInv`. -/
def tensorPullback_tensorInv {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M N : QCoh X) :
    ModuleCat.of Γ(U.left, ⊤)
        ((tensorPullback f).obj M ⊗[Γ(U.left, ⊤)] (tensorPullback f).obj N) ⟶
      (tensorPullback f).obj (Fppf.tensor M N) :=
  let source : ModuleCat.{u} Γ(U.left, ⊤) :=
    ModuleCat.of Γ(U.left, ⊤)
      ((tensorPullback f).obj M ⊗[Γ(U.left, ⊤)] (tensorPullback f).obj N)
  let target : ModuleCat.{u} Γ(U.left, ⊤) := (tensorPullback f).obj (Fppf.tensor M N)
  @ModuleCat.ofHom Γ(U.left, ⊤) _ (source : Type u) (target : Type u)
    (ModuleCat.isAddCommGroup source) (ModuleCat.isModule source)
    (ModuleCat.isAddCommGroup target) (ModuleCat.isModule target)
    (TensorProduct.lift (tensorPullback_tensorBilinear f M N))

/-- `tensorPullback_tensorInv` is the tensor-product lift of
`tensorPullback_tensorBilinear`. -/
theorem tensorPullback_tensorInv_eq {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M N : QCoh X) :
    tensorPullback_tensorInv f M N =
      let source : ModuleCat.{u} Γ(U.left, ⊤) :=
        ModuleCat.of Γ(U.left, ⊤)
          ((tensorPullback f).obj M ⊗[Γ(U.left, ⊤)] (tensorPullback f).obj N)
      let target : ModuleCat.{u} Γ(U.left, ⊤) :=
        (tensorPullback f).obj (Fppf.tensor M N)
      @ModuleCat.ofHom Γ(U.left, ⊤) _ (source : Type u) (target : Type u)
        (ModuleCat.isAddCommGroup source) (ModuleCat.isModule source)
        (ModuleCat.isAddCommGroup target) (ModuleCat.isModule target)
        (TensorProduct.lift (tensorPullback_tensorBilinear f M N)) :=
  rfl

/-!
The maps constructed above are the lax (rather than oplax) tensorator data for
affine pullback.  Keeping the unit comparison through `structureSheafIsoTensorUnit`
is important: the explicit `tensorPullback_unit` is indexed by the canonical
structure sheaf, whereas the monoidal unit of `QCoh X` is the inherited unit.
-/

/-- The canonical unit map for the affine pullback lax monoidal structure. -/
def tensorPullback_ε {X : GroupoidsOver S} [AlgebraicStack X] {U : Over S}
    [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) :
    𝟙_ (ModuleCat.{u} Γ(U.left, ⊤)) ⟶
      (tensorPullback f).obj (𝟙_ (QCoh X)) :=
  (tensorPullback_unit f).inv ≫
    (tensorPullback f).map (structureSheafIsoTensorUnit X).hom

/-- The canonical tensorator map for affine pullback. -/
def tensorPullback_μ {X : GroupoidsOver S} [AlgebraicStack X] {U : Over S}
    [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) (M N : QCoh X) :
    (tensorPullback f).obj M ⊗ (tensorPullback f).obj N ⟶
      (tensorPullback f).obj (M ⊗ N) :=
  tensorPullback_tensorInv f M N

/-- Naturality of the canonical affine-pullback tensorator in the first input.

The equality is the usual naturality square for the sectionwise tensor
comparison.  Its proof is a coherence calculation in the fppf tensor model;
the named proposition keeps that calculation visible to downstream users. -/
theorem tensorPullback_μ_natural_left {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    {M M' : QCoh X} (φ : M ⟶ M') (N : QCoh X) :
    (tensorPullback f).map φ ▷ (tensorPullback f).obj N ≫
        tensorPullback_μ f M' N =
      tensorPullback_μ f M N ≫ (tensorPullback f).map (φ ▷ N) :=
  sorry

/-- Naturality of the canonical affine-pullback tensorator in the second input. -/
theorem tensorPullback_μ_natural_right {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M : QCoh X) {N N' : QCoh X} (φ : N ⟶ N') :
    (tensorPullback f).obj M ◁ (tensorPullback f).map φ ≫
        tensorPullback_μ f M N' =
      tensorPullback_μ f M N ≫ (tensorPullback f).map (M ◁ φ) :=
  sorry

/-- Transport of the affine pointwise comparison to the original evaluations.
The remaining geometric certificate is exactly
`Fppf.moduleTensorPointwiseComparison_isIso`; no independent invertibility
certificate for the affine pullback tensorator is used here. -/
def tensorPullback_tensorEquiv {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    ((tensorPullback f).obj M ⊗[Γ(U.left, ⊤)] (tensorPullback f).obj N) ≃ₗ[Γ(U.left, ⊤)]
      (tensorPullback f).obj (Fppf.tensor M N) := by
  letI := sectionRingEquiv_homInvPair f
  letI := sectionRingEquiv_invHomPair f
  let e₁ := TensorProduct.congr
    (tensorPullback_commSectionEquiv f M) (tensorPullback_commSectionEquiv f N)
  let e₂ := (Fppf.moduleTensorPointwiseIso M N (op (tensorPullback_image f))).toLinearEquiv
  let e₃ := (tensorPullback_commTensorIso f M N).toLinearEquiv
  let e₄ := tensorPullback_commSectionEquiv f (Fppf.tensor M N)
  let e := ((e₁.toAddEquiv.trans e₂.toAddEquiv).trans e₃.toAddEquiv).trans
    e₄.toAddEquiv.symm
  exact
    { e with
      map_smul' := by
        intro r t
        change e₄.symm (e₃ (e₂ (e₁ (r • t)))) = r • e₄.symm (e₃ (e₂ (e₁ t)))
        simp [map_smulₛₗ] }

/-- Transport preserves the existing pure-tensor map. -/
theorem tensorPullback_tensorEquiv_toLinearMap {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    (tensorPullback_tensorEquiv f M N).toLinearMap = (tensorPullback_μ f M N).hom := by
  apply TensorProduct.ext'
  intro x y
  change _ = tensorPullback_tensorPair f M N x y
  unfold tensorPullback_tensorPair tensorPullback_tensorSection
  rw [Fppf.tensorComparison_eq]
  rfl

/-- The specified affine-pullback tensorator is invertible.
This certificate concerns the actual map `tensorPullback_μ`, rather than the
unit comparison for associated scalar-extension presheaves. -/
theorem tensorPullback_μ_isIso {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) : IsIso (tensorPullback_μ f M N) := by
  have h : (tensorPullback_tensorEquiv f M N).toModuleIso.hom =
      tensorPullback_μ f M N := by
    apply ModuleCat.hom_ext
    exact tensorPullback_tensorEquiv_toLinearMap f M N
  rw [← h]
  infer_instance

/-- The canonical affine tensor comparison, with the original tensorator as
its forward map. Its inverse is transported from the affine pointwise comparison. -/
def tensorPullback_μIso {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    (tensorPullback f).obj M ⊗ (tensorPullback f).obj N ≅
      (tensorPullback f).obj (M ⊗ N) := by
  let e := (tensorPullback_tensorEquiv f M N).toModuleIso
  have h : e.hom = tensorPullback_μ f M N := by
    apply ModuleCat.hom_ext
    exact tensorPullback_tensorEquiv_toLinearMap f M N
  exact
    { hom := tensorPullback_μ f M N
      inv := e.inv
      hom_inv_id := by rw [← h]; exact e.hom_inv_id
      inv_hom_id := by rw [← h]; exact e.inv_hom_id }

@[simp]
theorem tensorPullback_μIso_hom {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    (tensorPullback_μIso f M N).hom = tensorPullback_μ f M N := rfl

/-- The inverse tensor comparison. Its source is evaluation of the tensor,
in contrast to the forward map historically named `tensorPullback_tensorInv`. -/
def tensorPullback_μInv {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    (tensorPullback f).obj (M ⊗ N) ⟶
      (tensorPullback f).obj M ⊗ (tensorPullback f).obj N :=
  (tensorPullback_μIso f M N).inv

/-- The reverse tensorator is the transported pointwise inverse, with no
 separate selection of an inverse to `tensorPullback_μ`. -/
theorem tensorPullback_μInv_eq_transport {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    tensorPullback_μInv f M N =
      (tensorPullback_tensorEquiv f M N).toModuleIso.inv := rfl

@[simp]
theorem tensorPullback_μ_μInv {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    tensorPullback_μ f M N ≫ tensorPullback_μInv f M N = 𝟙 _ :=
  (tensorPullback_μIso f M N).hom_inv_id

@[simp]
theorem tensorPullback_μInv_μ {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    tensorPullback_μInv f M N ≫ tensorPullback_μ f M N = 𝟙 _ :=
  (tensorPullback_μIso f M N).inv_hom_id

/-- The forward comparison retains the existing pure-tensor formula. -/
@[simp]
theorem tensorPullback_μ_tmul {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) (x : tensorPullback_evalType f M)
    (y : tensorPullback_evalType f N) :
    tensorPullback_μ f M N (x ⊗ₜ y) = tensorPullback_tensorPair f M N x y := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise tensor comparison commutes with exchanging its factors.
This follows from braided sheafification and naturality of its unit, in the
original coefficient universe. -/
theorem moduleTensorPointwiseComparisonPresheaf_braiding {X : GroupoidsOver S}
    (A B : commAssociatedModules X .fppf) :
    @SheafOfModules.RingedSite.moduleSheafificationUnitToVal.{u + 1, u, u, u}
        X.total inferInstance (X.associatedTopology .fppf)
        (associatedTopology_hasSheafCompose_commRing X .fppf)
        (associatedTopology_hasWeakSheafify X .fppf)
        (associatedTopology_wEqualsLocallyBijective X .fppf)
        (commAssociatedStructureSheaf X .fppf)
        (PresheafOfModules.Monoidal.tensorObj
          (R := (commAssociatedStructureSheaf X .fppf).obj) A.val B.val) ≫
      (associatedModuleTensorIso A B).hom.val ≫ (β_ A B).hom.val =
      ((PresheafOfModules.symmetricCategory
        (R := (commAssociatedStructureSheaf X .fppf).obj)).braiding A.val B.val).hom ≫
        @SheafOfModules.RingedSite.moduleSheafificationUnitToVal.{u + 1, u, u, u}
        X.total inferInstance (X.associatedTopology .fppf)
        (associatedTopology_hasSheafCompose_commRing X .fppf)
        (associatedTopology_hasWeakSheafify X .fppf)
        (associatedTopology_wEqualsLocallyBijective X .fppf)
        (commAssociatedStructureSheaf X .fppf)
          (PresheafOfModules.Monoidal.tensorObj
            (R := (commAssociatedStructureSheaf X .fppf).obj) B.val A.val) ≫
        (associatedModuleTensorIso B A).hom.val := by
  letI := associatedTopology_hasSheafCompose_commRing X .fppf
  letI := associatedTopology_hasWeakSheafify X .fppf
  letI := associatedTopology_wEqualsLocallyBijective X .fppf
  let O := commAssociatedStructureSheaf X .fppf
  letI := PresheafOfModules.monoidalCategory (R := O.obj)
  letI := PresheafOfModules.symmetricCategory (R := O.obj)
  let L : PresheafOfModules.{u}
      (SheafOfModules.RingedSite.ringSheaf (X.associatedTopology .fppf) O).obj ⥤
      commAssociatedModules X .fppf :=
    moduleSheafification.{u + 1, u, u, u} (J := X.associatedTopology .fppf) O
  letI : L.Braided :=
    inferInstanceAs ((Localization.Monoidal.toMonoidalCategory
      (PresheafOfModules.sheafification.{u, u, u, u + 1}
        (𝟙 (SheafOfModules.RingedSite.ringSheaf _ O).obj))
      (SheafOfModules.RingedSite.Tensor.weakEquivalences O) (Iso.refl _)).Braided)
  have hi : (associatedModuleTensorIso A B).hom ≫ (β_ A B).hom =
      L.map (β_ A.val B.val).hom ≫ (associatedModuleTensorIso B A).hom := by
    simp only [associatedModuleTensorIso, Iso.trans_hom, Iso.symm_hom,
      MonoidalCategory.tensorIso_hom, Functor.Monoidal.μIso_inv]
    rw (config := { transparency := .all })
      [Category.assoc, BraidedCategory.braiding_naturality]
    rw (config := { transparency := .all }) [Functor.map_braiding L A.val B.val]
    simp only [L, O, Category.assoc, Functor.Monoidal.μ_δ_assoc]
  have hη : (β_ A.val B.val).hom ≫
      SheafOfModules.RingedSite.moduleSheafificationUnitToVal.{u + 1, u, u, u}
      (J := X.associatedTopology .fppf) O (B.val ⊗ A.val) =
      SheafOfModules.RingedSite.moduleSheafificationUnitToVal.{u + 1, u, u, u}
      (J := X.associatedTopology .fppf) O (A.val ⊗ B.val) ≫
        (L.map (β_ A.val B.val).hom).val := by
    let η := SheafOfModules.RingedSite.moduleSheafificationUnit.{u + 1, u, u, u}
      (J := X.associatedTopology .fppf) O ≫
      Functor.whiskerLeft L
        (SheafOfModules.RingedSite.ValRestriction.natTransInv.{u + 1, u, u, u}
          (J := X.associatedTopology .fppf) O)
    simpa only [η, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.id_map,
      Functor.id_obj, Functor.comp_map, SheafOfModules.forget_map, SheafOfModules.forget_obj,
      SheafOfModules.RingedSite.ValRestriction.natTransInv_app,
      SheafOfModules.RingedSite.moduleSheafificationUnitToVal, Category.assoc] using
      η.naturality (β_ A.val B.val).hom
  change SheafOfModules.RingedSite.moduleSheafificationUnitToVal.{u + 1, u, u, u}
      (J := X.associatedTopology .fppf) O (A.val ⊗ B.val) ≫
      ((associatedModuleTensorIso A B).hom ≫ (β_ A B).hom).val =
    (β_ A.val B.val).hom ≫
      SheafOfModules.RingedSite.moduleSheafificationUnitToVal.{u + 1, u, u, u}
      (J := X.associatedTopology .fppf) O (B.val ⊗ A.val) ≫
      (associatedModuleTensorIso B A).hom.val
  rw [hi]
  change SheafOfModules.RingedSite.moduleSheafificationUnitToVal.{u + 1, u, u, u}
      (J := X.associatedTopology .fppf) O (A.val ⊗ B.val) ≫
      (L.map (β_ A.val B.val).hom).val ≫ (associatedModuleTensorIso B A).hom.val = _
  simpa only [Category.assoc] using
    congrArg (fun k => k ≫ (associatedModuleTensorIso B A).hom.val) hη.symm

set_option backward.isDefEq.respectTransparency false in
/-- The canonical affine tensor comparison preserves the symmetry: on pure
tensors this is the exchange of the two commutative sections. -/
theorem tensorPullback_μ_braiding {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    tensorPullback_μ f M N ≫ (tensorPullback f).map (β_ M N).hom =
      (β_ ((tensorPullback f).obj M) ((tensorPullback f).obj N)).hom ≫
        tensorPullback_μ f N M := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change (tensorPullback f).map (β_ M N).hom (tensorPullback_tensorPair f M N x y) =
    tensorPullback_tensorPair f N M y x
  unfold tensorPullback_tensorPair tensorPullback_tensorSection
  rw [Fppf.tensorComparison_eq, Fppf.tensorComparison_eq]
  let A := (toCommFppfModules X).obj M.obj
  let B := (toCommFppfModules X).obj N.obj
  let p := op (tensorPullback_image f)
  change ((β_ A B).hom.val.app p)
      (tensorPullback_commTensorSection f M N
        (tensorPullback_toCommSection f M x) (tensorPullback_toCommSection f N y)) =
    tensorPullback_commTensorSection f N M
      (tensorPullback_toCommSection f N y) (tensorPullback_toCommSection f M x)
  exact congrArg (fun k => k.app p
    (tensorPullback_toCommSection f M x ⊗ₜ tensorPullback_toCommSection f N y))
    (moduleTensorPointwiseComparisonPresheaf_braiding A B)

/-- The inverse comparison sends the existing tensor pairing back to a pure
tensor, without changing the original pairing. -/
@[simp]
theorem tensorPullback_μInv_tensorPair {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) (x : tensorPullback_evalType f M)
    (y : tensorPullback_evalType f N) :
    tensorPullback_μInv f M N (tensorPullback_tensorPair f M N x y) = x ⊗ₜ y := by
  rw [← tensorPullback_μ_tmul]
  exact LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (tensorPullback_μ_μInv f M N)) (x ⊗ₜ y)

/-- Naturality of the inverse affine tensor comparison in the first input. -/
theorem tensorPullback_μInv_natural_left {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    {M M' : QCoh X} (φ : M ⟶ M') (N : QCoh X) :
    (tensorPullback f).map (φ ▷ N) ≫ tensorPullback_μInv f M' N =
      tensorPullback_μInv f M N ≫
        (tensorPullback f).map φ ▷ (tensorPullback f).obj N := by
  letI := tensorPullback_μ_isIso f M' N
  apply (cancel_mono (tensorPullback_μ f M' N)).1
  simp only [Category.assoc, tensorPullback_μInv_μ, Category.comp_id]
  rw [tensorPullback_μ_natural_left]
  simp only [← Category.assoc, tensorPullback_μInv_μ, Category.id_comp]

/-- Naturality of the inverse affine tensor comparison in the second input. -/
theorem tensorPullback_μInv_natural_right {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M : QCoh X) {N N' : QCoh X} (φ : N ⟶ N') :
    (tensorPullback f).map (M ◁ φ) ≫ tensorPullback_μInv f M N' =
      tensorPullback_μInv f M N ≫
        (tensorPullback f).obj M ◁ (tensorPullback f).map φ := by
  letI := tensorPullback_μ_isIso f M N'
  apply (cancel_mono (tensorPullback_μ f M N')).1
  simp only [Category.assoc, tensorPullback_μInv_μ, Category.comp_id]
  rw [tensorPullback_μ_natural_right]
  simp only [← Category.assoc, tensorPullback_μInv_μ, Category.id_comp]

/-- Associativity coherence for the affine-pullback tensorator. -/
theorem tensorPullback_μ_associativity {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N P : QCoh X) :
    tensorPullback_μ f M N ▷ (tensorPullback f).obj P ≫
        tensorPullback_μ f (M ⊗ N) P ≫
        (tensorPullback f).map (α_ M N P).hom =
      (α_ ((tensorPullback f).obj M) ((tensorPullback f).obj N)
          ((tensorPullback f).obj P)).hom ≫
        (tensorPullback f).obj M ◁ tensorPullback_μ f N P ≫
        tensorPullback_μ f M (N ⊗ P) :=
  sorry

/-- Left-unit coherence for the affine-pullback tensorator. -/
theorem tensorPullback_μ_left_unitality {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M : QCoh X) :
    (λ_ ((tensorPullback f).obj M)).hom =
      (tensorPullback_ε f) ▷ (tensorPullback f).obj M ≫
        tensorPullback_μ f (𝟙_ (QCoh X)) M ≫
        (tensorPullback f).map (λ_ M).hom :=
  sorry

/-- Right-unit coherence for the affine-pullback tensorator. -/
theorem tensorPullback_μ_right_unitality {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M : QCoh X) :
    (ρ_ ((tensorPullback f).obj M)).hom =
      (tensorPullback f).obj M ◁ tensorPullback_ε f ≫
        tensorPullback_μ f M (𝟙_ (QCoh X)) ≫
        (tensorPullback f).map (ρ_ M).hom :=
  sorry

/-- The canonical affine-pullback lax monoidal structure. -/
noncomputable instance tensorPullback_laxMonoidal {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} [IsAffine U.left]
    (f : GroupoidsOver.slice U ⟶ X) : (tensorPullback f).LaxMonoidal where
  ε := tensorPullback_ε f
  μ := tensorPullback_μ f
  μ_natural_left := tensorPullback_μ_natural_left f
  μ_natural_right := by
    intro N N' M φ
    exact tensorPullback_μ_natural_right f M φ
  associativity := tensorPullback_μ_associativity f
  left_unitality := tensorPullback_μ_left_unitality f
  right_unitality := tensorPullback_μ_right_unitality f

/-- The existing affine comparison maps give a strong monoidal functor.
The inverse tensorator is the unique inverse of `tensorPullback_μ`, certified
by the separately named geometric theorem `tensorPullback_μ_isIso`. -/
noncomputable instance tensorPullback_monoidal {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} [IsAffine U.left]
    (f : GroupoidsOver.slice U ⟶ X) : (tensorPullback f).Monoidal := by
  letI : IsIso (Functor.LaxMonoidal.ε (tensorPullback f)) := by
    change IsIso (tensorPullback_ε f)
    unfold tensorPullback_ε
    infer_instance
  letI : ∀ M N : QCoh X,
      IsIso (Functor.LaxMonoidal.μ (tensorPullback f) M N) :=
    tensorPullback_μ_isIso f
  exact Functor.Monoidal.ofLaxMonoidal (tensorPullback f)

/-- Affine pullback is lax braided for its specified unit and tensorator. -/
noncomputable instance tensorPullback_laxBraided {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} [IsAffine U.left]
    (f : GroupoidsOver.slice U ⟶ X) : (tensorPullback f).LaxBraided where
  toLaxMonoidal := tensorPullback_laxMonoidal f
  braided := tensorPullback_μ_braiding f

/-- The canonical strong monoidal affine pullback preserves braiding. -/
noncomputable instance tensorPullback_braided {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} [IsAffine U.left]
    (f : GroupoidsOver.slice U ⟶ X) : (tensorPullback f).Braided where
  toMonoidal := tensorPullback_monoidal f
  braided := tensorPullback_μ_braiding f

/-- The standard unit map is the original affine comparison. -/
@[simp]
theorem tensorPullback_monoidal_ε {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X) :
    Functor.LaxMonoidal.ε (tensorPullback f) = tensorPullback_ε f := rfl

/-- The standard tensorator is the original pure-tensor comparison. -/
@[simp]
theorem tensorPullback_monoidal_μ {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    Functor.LaxMonoidal.μ (tensorPullback f) M N = tensorPullback_μ f M N := rfl

/-- The standard inverse tensorator is the prescribed comparison's inverse. -/
@[simp]
theorem tensorPullback_monoidal_δ {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] (f : GroupoidsOver.slice U ⟶ X)
    (M N : QCoh X) :
    Functor.OplaxMonoidal.δ (tensorPullback f) M N = tensorPullback_μInv f M N := by
  letI := tensorPullback_μ_isIso f M N
  apply (cancel_mono (tensorPullback_μ f M N)).1
  calc
    Functor.OplaxMonoidal.δ (tensorPullback f) M N ≫ tensorPullback_μ f M N =
        𝟙 _ := Functor.Monoidal.δ_μ (tensorPullback f) M N
    _ = tensorPullback_μInv f M N ≫ tensorPullback_μ f M N :=
      (tensorPullback_μInv_μ f M N).symm

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the identity pullback is canonically affine evaluation.
All components are the existing evaluation comparisons and restriction along
an identity ring map. -/
def tensorPullbackIdEvalIso (U : Over S) [IsAffine U.left] :
    tensorPullback (𝟙 (GroupoidsOver.slice U)) ≅ evalAffine U :=
  NatIso.ofComponents (fun M =>
    tensorPullback_moduleEvalIso (𝟙 _) M ≪≫
      modulePullback_evalIso (𝟙 _) M.obj (sliceId U) ≪≫
      (ModuleCat.restrictScalarsId' _ rfl).app _ ≪≫
      (evalAffine_evaluationIso U M).symm) (by
    intro M N φ
    ext x
    rfl)

/-- The affine evaluation functor is strong monoidal via its canonical
identification with evaluation of the identity pullback. -/
noncomputable instance evalAffine_monoidal (U : Over S) [IsAffine U.left] :
    (evalAffine U).Monoidal :=
  Functor.Monoidal.transport (tensorPullbackIdEvalIso U)

/-- The identity-pullback comparison is monoidal for the transported structure. -/
instance tensorPullbackIdEvalIso_isMonoidal (U : Over S) [IsAffine U.left] :
    NatTrans.IsMonoidal (tensorPullbackIdEvalIso U).hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport (tensorPullbackIdEvalIso U)

/-- The existing monoidal identity-pullback comparison transports braiding to
affine evaluation without changing its monoidal structure. -/
noncomputable instance evalAffine_laxBraided (U : Over S) [IsAffine U.left] :
    (evalAffine U).LaxBraided where
  toLaxMonoidal := (evalAffine_monoidal U).toLaxMonoidal
  braided := (Functor.LaxBraided.ofNatIso (tensorPullbackIdEvalIso U)).braided

/-- Affine evaluation is braided for the previously specified tensor and unit
comparisons. -/
noncomputable instance evalAffine_braided (U : Over S) [IsAffine U.left] :
    (evalAffine U).Braided where
  toMonoidal := evalAffine_monoidal U
  braided := (evalAffine_laxBraided U).braided

/-- The affine evaluation unit is the original identity-pullback comparison,
followed by the canonical evaluation identification. -/
@[simp]
theorem evalAffine_monoidal_ε (U : Over S) [IsAffine U.left] :
    Functor.LaxMonoidal.ε (evalAffine U) =
      tensorPullback_ε (𝟙 (GroupoidsOver.slice U)) ≫
        (tensorPullbackIdEvalIso U).hom.app (𝟙_ (QCoh (GroupoidsOver.slice U))) := rfl

/-- The affine evaluation tensorator is the original tensor comparison under
the canonical identity-pullback evaluation identification. -/
@[simp]
theorem evalAffine_monoidal_μ (U : Over S) [IsAffine U.left]
    (M N : QCoh (GroupoidsOver.slice U)) :
    Functor.LaxMonoidal.μ (evalAffine U) M N =
      ((tensorPullbackIdEvalIso U).inv.app M ⊗ₘ
        (tensorPullbackIdEvalIso U).inv.app N) ≫
      tensorPullback_μ (𝟙 (GroupoidsOver.slice U)) M N ≫
      (tensorPullbackIdEvalIso U).hom.app (M ⊗ N) := rfl

/-- The inverse tensorator of affine evaluation uses the inverse of the same
specified comparison, with the canonical evaluation identifications. -/
@[simp]
theorem evalAffine_monoidal_δ (U : Over S) [IsAffine U.left]
    (M N : QCoh (GroupoidsOver.slice U)) :
    Functor.OplaxMonoidal.δ (evalAffine U) M N =
      (tensorPullbackIdEvalIso U).inv.app (M ⊗ N) ≫
      tensorPullback_μInv (𝟙 (GroupoidsOver.slice U)) M N ≫
      ((tensorPullbackIdEvalIso U).hom.app M ⊗ₘ
        (tensorPullbackIdEvalIso U).hom.app N) := by
  apply (cancel_mono (Functor.LaxMonoidal.μ (evalAffine U) M N)).1
  rw [Functor.Monoidal.δ_μ, evalAffine_monoidal_μ]
  simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    Iso.hom_inv_id_app, MonoidalCategory.id_tensorHom_id, Category.id_comp]
  rw [← Category.assoc (tensorPullback_μInv (𝟙 _) M N), tensorPullback_μInv_μ,
    Category.id_comp, Iso.inv_hom_id_app]

/-- An isomorphism of affine tensor functors is compatible with the tensor and
unit constraints of `f*`. -/
def IsTensorNatIso {X : GroupoidsOver S} [AlgebraicStack X] {U : Over S}
    [IsAffine U.left] {f1 f2 : GroupoidsOver.slice U ⟶ X}
    (t : tensorPullback f1 ≅ tensorPullback f2) : Prop :=
  (∀ M N : QCoh X,
      tensorPullback_tensorInv f1 M N ≫ t.hom.app (Fppf.tensor M N) =
        ModuleCat.ofHom (TensorProduct.map (t.hom.app M).hom (t.hom.app N).hom) ≫
          tensorPullback_tensorInv f2 M N) ∧
    t.hom.app (structureSheaf X) ≫ (tensorPullback_unit f2).hom =
      (tensorPullback_unit f1).hom

/-- Tensor-naturality of `t` is the tensor square against
`tensorPullback_tensorInv` for all `M, N`, together with the unit square. -/
theorem IsTensorNatIso.iff {X : GroupoidsOver S} [AlgebraicStack X] {U : Over S}
    [IsAffine U.left] {f1 f2 : GroupoidsOver.slice U ⟶ X}
    (t : tensorPullback f1 ≅ tensorPullback f2) :
    IsTensorNatIso t ↔
      (∀ M N : QCoh X,
          tensorPullback_tensorInv f1 M N ≫ t.hom.app (Fppf.tensor M N) =
            ModuleCat.ofHom (TensorProduct.map (t.hom.app M).hom (t.hom.app N).hom) ≫
              tensorPullback_tensorInv f2 M N) ∧
        t.hom.app (structureSheaf X) ≫ (tensorPullback_unit f2).hom =
          (tensorPullback_unit f1).hom :=
  Iff.rfl

/-- The affine-pullback tensor square is the standard monoidal naturality square.

The displayed equivalence is the compatibility bridge for clients which use
`NatTrans.IsMonoidal`; the left side is retained as the source-facing API. -/
theorem IsTensorNatIso.iff_isMonoidal {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] {f1 f2 : GroupoidsOver.slice U ⟶ X}
    (t : tensorPullback f1 ≅ tensorPullback f2) :
    IsTensorNatIso t ↔ NatTrans.IsMonoidal t.hom := by
  constructor
  · intro h
    constructor
    · change tensorPullback_ε f1 ≫ t.hom.app (𝟙_ (QCoh X)) =
        tensorPullback_ε f2
      simp only [tensorPullback_ε, Category.assoc]
      rw [t.hom.naturality (structureSheafIsoTensorUnit X).hom]
      have hunit : (tensorPullback_unit f1).inv ≫
          t.hom.app (structureSheaf X) = (tensorPullback_unit f2).inv := by
        apply (cancel_mono (tensorPullback_unit f2).hom).1
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [h.2]
        simp
      rw [← Category.assoc, hunit]
    · intro M N
      change tensorPullback_tensorInv f1 M N ≫
          t.hom.app (Fppf.tensor M N) =
        ModuleCat.ofHom (TensorProduct.map (t.hom.app M).hom
          (t.hom.app N).hom) ≫ tensorPullback_tensorInv f2 M N
      exact h.1 M N
  · intro h
    constructor
    · intro M N
      change tensorPullback_tensorInv f1 M N ≫
          t.hom.app (Fppf.tensor M N) =
        ModuleCat.ofHom (TensorProduct.map (t.hom.app M).hom
          (t.hom.app N).hom) ≫ tensorPullback_tensorInv f2 M N
      exact h.tensor M N
    · have hstd : tensorPullback_ε f1 ≫
          t.hom.app (𝟙_ (QCoh X)) = tensorPullback_ε f2 :=
        NatTrans.IsMonoidal.unit (τ := t.hom)
      change (tensorPullback_unit f1).inv ≫
          (tensorPullback f1).map (structureSheafIsoTensorUnit X).hom ≫
          t.hom.app (𝟙_ (QCoh X)) =
        (tensorPullback_unit f2).inv ≫
          (tensorPullback f2).map (structureSheafIsoTensorUnit X).hom at hstd
      rw [t.hom.naturality (structureSheafIsoTensorUnit X).hom] at hstd
      have hunit : (tensorPullback_unit f1).inv ≫
          t.hom.app (structureSheaf X) = (tensorPullback_unit f2).inv := by
        apply (cancel_mono ((tensorPullback f2).map
          (structureSheafIsoTensorUnit X).hom)).1
        simpa [Category.assoc] using hstd
      have hs : t.hom.app (structureSheaf X) =
          (tensorPullback_unit f1).hom ≫ (tensorPullback_unit f2).inv := by
        calc
          t.hom.app (structureSheaf X) = 𝟙 _ ≫
              t.hom.app (structureSheaf X) := by simp
          _ = (tensorPullback_unit f1).hom ≫
              (tensorPullback_unit f1).inv ≫
              t.hom.app (structureSheaf X) := by simp
          _ = (tensorPullback_unit f1).hom ≫
              (tensorPullback_unit f2).inv := by rw [hunit]
      rw [hs]
      simp

/-- Convert the source-facing affine-pullback predicate to mathlib's standard
monoidal natural-transformation class. -/
theorem IsTensorNatIso.to_isMonoidal {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] {f1 f2 : GroupoidsOver.slice U ⟶ X}
    (t : tensorPullback f1 ≅ tensorPullback f2) (h : IsTensorNatIso t) :
    NatTrans.IsMonoidal t.hom :=
  (IsTensorNatIso.iff_isMonoidal t).mp h

/-- Recover the source-facing affine-pullback predicate from a standard
monoidal natural-transformation proof. -/
theorem IsTensorNatIso.of_isMonoidal {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] {f1 f2 : GroupoidsOver.slice U ⟶ X}
    (t : tensorPullback f1 ≅ tensorPullback f2)
    (h : NatTrans.IsMonoidal t.hom) : IsTensorNatIso t :=
  (IsTensorNatIso.iff_isMonoidal t).mpr h

/-- Tensor-compatible affine comparisons compose by the standard monoidal rule. -/
theorem IsTensorNatIso.trans {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] {f1 f2 f3 : GroupoidsOver.slice U ⟶ X}
    {t : tensorPullback f1 ≅ tensorPullback f2}
    {s : tensorPullback f2 ≅ tensorPullback f3}
    (ht : IsTensorNatIso t) (hs : IsTensorNatIso s) : IsTensorNatIso (t ≪≫ s) := by
  letI := IsTensorNatIso.to_isMonoidal t ht
  letI := IsTensorNatIso.to_isMonoidal s hs
  apply IsTensorNatIso.of_isMonoidal
  change NatTrans.IsMonoidal (t.hom ≫ s.hom)
  infer_instance

/-- Inverting a tensor-compatible comparison uses the standard inverse rule. -/
theorem IsTensorNatIso.symm {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} [IsAffine U.left] {f1 f2 : GroupoidsOver.slice U ⟶ X}
    {t : tensorPullback f1 ≅ tensorPullback f2} (ht : IsTensorNatIso t) :
    IsTensorNatIso t.symm := by
  letI := IsTensorNatIso.to_isMonoidal t ht
  apply IsTensorNatIso.of_isMonoidal
  change NatTrans.IsMonoidal t.inv
  infer_instance

/-- A 2-arrow induces a tensor-natural isomorphism of affine tensor functors. -/
theorem IsTensorNatIso.of_tensorPullbackIso {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} [IsAffine U.left]
    {f1 f2 : GroupoidsOver.slice U ⟶ X} (α : f1 ⟶ f2) :
    IsTensorNatIso (tensorPullbackIso α) :=
  sorry

end AlgebraicGeometry.GroupoidsOver.QCoh

