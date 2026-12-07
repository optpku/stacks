module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.CommFppf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.InternalHom
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear

/-! # Tensor and internal Hom in the direct fppf coefficient presentation -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
  AlgebraicGeometry.GroupoidsOver CategoryTheory.MonoidalCategory
  SheafOfModules SheafOfModules.RingedSite
open scoped SheafOfModules.RingedSite TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh.Fppf

variable {S : Scheme.{u}} {X : GroupoidsOver S}

/-- Tensor product of two quasi-coherent modules, computed in the commutative
fppf presentation of `Mod(𝒪_𝒳)`. -/
abbrev moduleTensor [AlgebraicStack X] (F G : QCoh X) : commAssociatedModules X .fppf :=
  moduleTensorAssociated
    ((toCommFppfModules X).obj F.obj) ((toCommFppfModules X).obj G.obj)

/-- `moduleTensor` is the ringed-site tensor product of the transported modules. -/
theorem moduleTensor_eq [AlgebraicStack X] (F G : QCoh X) :
    moduleTensor F G =
      moduleTensorAssociated
        ((toCommFppfModules X).obj F.obj) ((toCommFppfModules X).obj G.obj) :=
  rfl

/-- Inverse coefficient transport of the ambient tensor of quasi-coherent
 modules is quasi-coherent. -/
theorem tensor_isQuasicoherent [AlgebraicStack X] (F G : QCoh X) :
    quasiCoherentModuleProperty X
      ((fromCommFppfModules X).obj (moduleTensor F G)) :=
  (QCoh.quasicoherentTensor F G).property

/-- The tensor product of two quasi-coherent `𝒪_𝒳`-modules, computed in
`Mod(𝒪_𝒳)`, as an object of `QCoh(𝒪_𝒳)`. The underlying fppf module is the
transport of the commutative module tensor. -/
def tensor [AlgebraicStack X] (F G : QCoh X) : QCoh X :=
  QCoh.quasicoherentTensor F G

/-- The direct fppf tensor uses the common quasi-coherent tensor owner. -/
theorem tensor_eq_quasicoherentTensor [AlgebraicStack X] (F G : QCoh X) :
    tensor F G = QCoh.quasicoherentTensor F G := rfl

/-- The underlying fppf module of `tensor` is the transport of the commutative
fppf module tensor. -/
theorem tensor_obj [AlgebraicStack X] (F G : QCoh X) :
    (tensor F G).obj = (fromCommFppfModules X).obj (moduleTensor F G) :=
  rfl

/-- Canonical comparison in the commutative fppf presentation from the module
tensor to the identity-on-Γ transport of `tensor F G`. -/
def tensorComparison [AlgebraicStack X] (F G : QCoh X) :
    moduleTensor F G ⟶ (toCommFppfModules X).obj (tensor F G).obj :=
  QCoh.tensorComparison .fppf F G

/-- `tensorComparison` is the inverse of `toFromCommFppfModulesIso`. -/
theorem tensorComparison_eq [AlgebraicStack X] (F G : QCoh X) :
    tensorComparison F G = (toFromCommFppfModulesIso (moduleTensor F G)).inv := by
  rw [tensorComparison, QCoh.tensorComparison_eq_associated,
    QCoh.toFromCommAssociatedModulesIso_inv_eq_commFppf]
  rfl

/-- The direct fppf comparison also uses the general associated coefficient counit. -/
theorem tensorComparison_eq_associated [AlgebraicStack X] (F G : QCoh X) :
    tensorComparison F G = (toFromCommAssociatedModulesIso (moduleTensor F G)).inv :=
  QCoh.tensorComparison_eq_associated F G

/-- Tensor products computed in `Mod(𝒪_𝒳)` agree with the quasi-coherent tensor. -/
instance tensorComparison_isIso [AlgebraicStack X] (F G : QCoh X) :
    IsIso (tensorComparison F G) :=
  QCoh.tensorComparison_isIso_fppf F G

/-- The common pointwise comparison specialized to the actual quasi-coherent
modules in the direct commutative fppf presentation. -/
abbrev moduleTensorPointwiseComparisonPresheaf [AlgebraicStack X] (M N : QCoh X) :=
  QCoh.moduleTensorPointwiseComparisonPresheaf
    ((toCommFppfModules X).obj M.obj) ((toCommFppfModules X).obj N.obj)

/-- The actual pointwise tensor-to-sheaf-tensor comparison for two quasi-coherent
modules. Its source is the tensor of their sections, not an associated
scalar-extension presheaf. -/
def moduleTensorPointwiseComparison [AlgebraicStack X] (M N : QCoh X)
    (x : X.totalᵒᵖ) :
    ModuleCat.of ((commAssociatedStructureSheaf X .fppf).obj.obj x)
      (((toCommFppfModules X).obj M.obj).val.obj x ⊗[
        (commAssociatedStructureSheaf X .fppf).obj.obj x]
        ((toCommFppfModules X).obj N.obj).val.obj x) ⟶
      (moduleTensor M N).val.obj x :=
  (moduleTensorPointwiseComparisonPresheaf M N).app x

/-- The forward comparison commutes with restrictions on the fppf site. -/
theorem moduleTensorPointwiseComparison_naturality [AlgebraicStack X]
    (M N : QCoh X) {x y : X.totalᵒᵖ} (i : x ⟶ y)
    (t : ((toCommFppfModules X).obj M.obj).val.obj x ⊗[
      (commAssociatedStructureSheaf X .fppf).obj.obj x]
      ((toCommFppfModules X).obj N.obj).val.obj x) :
    (moduleTensor M N).val.map i (moduleTensorPointwiseComparison M N x t) =
      moduleTensorPointwiseComparison M N y
        ((PresheafOfModules.Monoidal.tensorObj
          (R := (commAssociatedStructureSheaf X .fppf).obj)
          ((toCommFppfModules X).obj M.obj).val
          ((toCommFppfModules X).obj N.obj).val).map i t) :=
  (PresheafOfModules.naturality_apply (moduleTensorPointwiseComparisonPresheaf M N) i t).symm

/-- On an affine object the pointwise tensor comparison is invertible.
This is the geometric affine-sections comparison for the actual modules `M`
and `N`; it is stronger than the unit comparison for scalar-extension
presheaves. -/
theorem moduleTensorPointwiseComparison_isIso [AlgebraicStack X]
    (M N : QCoh X) (x : X.totalᵒᵖ) [IsAffine (X.p.obj x.unop).left] :
    IsIso (moduleTensorPointwiseComparison M N x) := by
  sorry

/-- The unique inverse of the specified affine pointwise tensor comparison.
Its geometric invertibility certificate is named separately. -/
def moduleTensorPointwiseIso [AlgebraicStack X]
    (M N : QCoh X) (x : X.totalᵒᵖ) [IsAffine (X.p.obj x.unop).left] :
    ModuleCat.of ((commAssociatedStructureSheaf X .fppf).obj.obj x)
      (((toCommFppfModules X).obj M.obj).val.obj x ⊗[
        (commAssociatedStructureSheaf X .fppf).obj.obj x]
        ((toCommFppfModules X).obj N.obj).val.obj x) ≅
      (moduleTensor M N).val.obj x := by
  letI := moduleTensorPointwiseComparison_isIso M N x
  exact asIso (moduleTensorPointwiseComparison M N x)

@[simp]
theorem moduleTensorPointwiseIso_hom [AlgebraicStack X]
    (M N : QCoh X) (x : X.totalᵒᵖ) [IsAffine (X.p.obj x.unop).left] :
    (moduleTensorPointwiseIso M N x).hom =
      moduleTensorPointwiseComparison M N x := rfl

/-- Both composites use the original pure-tensor comparison. -/
@[simp]
theorem moduleTensorPointwiseComparison_inv_id [AlgebraicStack X]
    (M N : QCoh X) (x : X.totalᵒᵖ) [IsAffine (X.p.obj x.unop).left] :
    moduleTensorPointwiseComparison M N x ≫
      (moduleTensorPointwiseIso M N x).inv = 𝟙 _ :=
  (moduleTensorPointwiseIso M N x).hom_inv_id

@[simp]
theorem moduleTensorPointwiseComparison_id_inv [AlgebraicStack X]
    (M N : QCoh X) (x : X.totalᵒᵖ) [IsAffine (X.p.obj x.unop).left] :
    (moduleTensorPointwiseIso M N x).inv ≫
      moduleTensorPointwiseComparison M N x = 𝟙 _ :=
  (moduleTensorPointwiseIso M N x).inv_hom_id

/-- The sectionwise comparison retains the existing lifted pure-tensor pairing. -/
@[simp]
theorem moduleTensorPointwiseComparison_tmul [AlgebraicStack X]
    (M N : QCoh X) (x : X.totalᵒᵖ)
    (m : ((toCommFppfModules X).obj M.obj).val.obj x)
    (n : ((toCommFppfModules X).obj N.obj).val.obj x) :
    moduleTensorPointwiseComparison M N x (m ⊗ₜ n) =
      (QCoh.moduleTensorLiftPairing
        ((toCommFppfModules X).obj M.obj)
        ((toCommFppfModules X).obj N.obj) x (ULift.up m) (ULift.up n)).down := rfl

/-- The inverse recovers the original tensor of sections on pure tensors. -/
@[simp]
theorem moduleTensorPointwiseIso_inv_tmul [AlgebraicStack X]
    (M N : QCoh X) (x : X.totalᵒᵖ) [IsAffine (X.p.obj x.unop).left]
    (m : ((toCommFppfModules X).obj M.obj).val.obj x)
    (n : ((toCommFppfModules X).obj N.obj).val.obj x) :
    (moduleTensorPointwiseIso M N x).inv
      (moduleTensorPointwiseComparison M N x (m ⊗ₜ n)) = m ⊗ₜ n := by
  exact ConcreteCategory.congr_hom
    (moduleTensorPointwiseComparison_inv_id M N x) (m ⊗ₜ n)

/-- The inverse affine comparison commutes with restriction between affine
objects. No affineness assumption is made on other objects of the site. -/
theorem moduleTensorPointwiseIso_inv_naturality [AlgebraicStack X]
    (M N : QCoh X) {x y : X.totalᵒᵖ}
    [IsAffine (X.p.obj x.unop).left] [IsAffine (X.p.obj y.unop).left]
    (i : x ⟶ y) (s : (moduleTensor M N).val.obj x) :
    (moduleTensorPointwiseIso M N y).inv ((moduleTensor M N).val.map i s) =
      (PresheafOfModules.Monoidal.tensorObj
        (R := (commAssociatedStructureSheaf X .fppf).obj)
        ((toCommFppfModules X).obj M.obj).val
        ((toCommFppfModules X).obj N.obj).val).map i
          ((moduleTensorPointwiseIso M N x).inv s) := by
  apply (moduleTensorPointwiseIso M N y).toLinearEquiv.injective
  change moduleTensorPointwiseComparison M N y
      ((moduleTensorPointwiseIso M N y).inv ((moduleTensor M N).val.map i s)) =
    moduleTensorPointwiseComparison M N y
      ((PresheafOfModules.Monoidal.tensorObj
          (R := (commAssociatedStructureSheaf X .fppf).obj)
          ((toCommFppfModules X).obj M.obj).val
          ((toCommFppfModules X).obj N.obj).val).map i
          ((moduleTensorPointwiseIso M N x).inv s))
  rw [← moduleTensorPointwiseComparison_naturality]
  have hx := ConcreteCategory.congr_hom
    (moduleTensorPointwiseComparison_id_inv M N x) s
  have hy := ConcreteCategory.congr_hom
    (moduleTensorPointwiseComparison_id_inv M N y) ((moduleTensor M N).val.map i s)
  change moduleTensorPointwiseComparison M N x
    ((moduleTensorPointwiseIso M N x).inv s) = s at hx
  change moduleTensorPointwiseComparison M N y
    ((moduleTensorPointwiseIso M N y).inv ((moduleTensor M N).val.map i s)) =
      (moduleTensor M N).val.map i s at hy
  exact hy.trans (congrArg ((moduleTensor M N).val.map i) hx).symm

/-- The lifted pure-tensor pairing is additive and linear in each variable,
 and commutes with restriction to every object of the fppf site. -/
theorem moduleTensorLiftBilinear_laws [AlgebraicStack X]
    (M N : commAssociatedModules X .fppf) :
    let b := QCoh.moduleTensorLiftPairing M N;
    (∀ U x x' y, b U (x + x') y = b U x y + b U x' y) ∧
    (∀ U (r : (commAssociatedStructureSheafLift X .fppf).obj.obj U) x y,
      b U (@SMul.smul ((commAssociatedStructureSheafLift X .fppf).obj.obj U)
        (commAssociatedModuleLiftObj M U)
        (ModuleCat.isModule (commAssociatedModuleLiftObj M U)).toSMul r x) y = @SMul.smul ((commAssociatedStructureSheafLift X .fppf).obj.obj U)
        (commAssociatedModuleLiftObj (moduleTensorAssociated M N) U)
        (ModuleCat.isModule (commAssociatedModuleLiftObj (moduleTensorAssociated M N) U)).toSMul r (b U x y)) ∧
    (∀ U x y y', b U x (y + y') = b U x y + b U x y') ∧
    (∀ U (r : (commAssociatedStructureSheafLift X .fppf).obj.obj U) x y,
      b U x (@SMul.smul ((commAssociatedStructureSheafLift X .fppf).obj.obj U)
        (commAssociatedModuleLiftObj N U)
        (ModuleCat.isModule (commAssociatedModuleLiftObj N U)).toSMul r y) = @SMul.smul ((commAssociatedStructureSheafLift X .fppf).obj.obj U)
        (commAssociatedModuleLiftObj (moduleTensorAssociated M N) U)
        (ModuleCat.isModule (commAssociatedModuleLiftObj (moduleTensorAssociated M N) U)).toSMul r (b U x y)) ∧
    (∀ {U V : X.totalᵒᵖ} (i : U ⟶ V) x y,
      ((commAssociatedModulesLiftFunctor X .fppf).obj
        (moduleTensorAssociated M N)).val.map i
          (b U x y) =
        b V (((commAssociatedModulesLiftFunctor X .fppf).obj M).val.map i x)
          (((commAssociatedModulesLiftFunctor X .fppf).obj N).val.map i y)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro U x x' y
    exact LinearMap.map_add₂ ((QCoh.moduleTensorLiftBilinear M N).app U) x x' y
  · intro U r x y
    exact LinearMap.map_smul₂ ((QCoh.moduleTensorLiftBilinear M N).app U) r x y
  · intro U x y y'
    exact ((QCoh.moduleTensorLiftBilinear M N).app U x).map_add y y'
  · intro U r x y
    exact ((QCoh.moduleTensorLiftBilinear M N).app U x).map_smul r y
  · intro U V i x y
    exact (QCoh.moduleTensorLiftBilinear M N).naturality i x y

/-- The lifted pure-tensor pairing as a restriction-compatible bilinear map
 into the lift of the module-category tensor. -/
noncomputable def moduleTensorLiftBilinear [AlgebraicStack X]
    (M N : commAssociatedModules X .fppf) :
    SheafOfModules.RingedSite.SectionBilinearMap.{u + 1, u}
      (commAssociatedStructureSheafLift X .fppf)
      ((commAssociatedModulesLiftFunctor X .fppf).obj M)
      ((commAssociatedModulesLiftFunctor X .fppf).obj N)
      ((commAssociatedModulesLiftFunctor X .fppf).obj
        (moduleTensorAssociated M N)) :=
  QCoh.moduleTensorLiftBilinear M N

/-- The direct fppf bilinear map is the specialization of the common map. -/
theorem moduleTensorLiftBilinear_eq [AlgebraicStack X]
    (M N : commAssociatedModules X .fppf) :
    moduleTensorLiftBilinear M N = QCoh.moduleTensorLiftBilinear M N := rfl

/-- Comparison from the tensor of universe lifts to the lift of the module
tensor. -/
noncomputable def moduleTensorLiftComparison [AlgebraicStack X]
    (M N : commAssociatedModules X .fppf) :
    moduleTensorAssociatedLift
      ((commAssociatedModulesLiftFunctor X .fppf).obj M)
      ((commAssociatedModulesLiftFunctor X .fppf).obj N) ⟶
    (commAssociatedModulesLiftFunctor X .fppf).obj
      (moduleTensorAssociated M N) :=
  QCoh.moduleTensorLiftComparison M N

/-- The direct fppf lift comparison is the specialization of the common map. -/
theorem moduleTensorLiftComparison_eq [AlgebraicStack X]
    (M N : commAssociatedModules X .fppf) :
    moduleTensorLiftComparison M N = QCoh.moduleTensorLiftComparison M N := rfl

/-- The comparison determined by an evaluation `F ⊗ H ⟶ G`: transport to the
commutative fppf presentation, lift universes, and curry into the actual sheaf
of local morphisms. -/
def internalHomComparison [AlgebraicStack X] (F G H : QCoh X)
    (ev : tensor F H ⟶ G) :
    (commAssociatedModulesLiftFunctor X .fppf).obj ((toCommFppfModules X).obj H.obj) ⟶
      SheafOfModules.RingedSite.InternalHom.obj.{u + 1, u, u + 1}
        (commAssociatedStructureSheafLift X .fppf)
        ((commAssociatedModulesLiftFunctor X .fppf).obj ((toCommFppfModules X).obj F.obj))
        ((commAssociatedModulesLiftFunctor X .fppf).obj ((toCommFppfModules X).obj G.obj)) :=
  QCoh.internalHomComparison .fppf F G H ev

/-- The direct fppf comparison is the general comparison for the same objects
and evaluation, specialized to the fppf topology. -/
theorem internalHomComparison_eq_fppf [AlgebraicStack X] (F G H : QCoh X)
    (ev : tensor F H ⟶ G) :
    internalHomComparison F G H ev = QCoh.internalHomComparison .fppf F G H ev :=
  rfl

/-- `internalHomComparison` is the currying of the lifted tensor comparison
followed by evaluation. -/
theorem internalHomComparison_eq [AlgebraicStack X] (F G H : QCoh X)
    (ev : tensor F H ⟶ G) :
    internalHomComparison F G H ev =
      SheafOfModules.RingedSite.InternalHom.homEquiv.{u + 1, u}
          (commAssociatedStructureSheafLift X .fppf)
          ((commAssociatedModulesLiftFunctor X .fppf).obj ((toCommFppfModules X).obj F.obj))
          ((commAssociatedModulesLiftFunctor X .fppf).obj ((toCommFppfModules X).obj H.obj))
          ((commAssociatedModulesLiftFunctor X .fppf).obj ((toCommFppfModules X).obj G.obj))
        (moduleTensorLiftComparison
            ((toCommFppfModules X).obj F.obj)
            ((toCommFppfModules X).obj H.obj) ≫
          (commAssociatedModulesLiftFunctor X .fppf).map
            (tensorComparison F H ≫ (toCommFppfModules X).map ev.hom)) :=
  rfl

/-- If `F` is finite locally free, there is a quasi-coherent internal Hom from
`F` to `G` in `Mod(𝒪_𝒳)`, witnessed by an evaluation whose currying is an
isomorphism on the universe-lifted commutative fppf site. -/
theorem internalHom [AlgebraicStack X] (F G : QCoh X)
    [SheafOfModules.IsFiniteLocallyFree F.obj] :
    ∃ (H : QCoh X) (ev : tensor F H ⟶ G),
      IsIso (internalHomComparison F G H ev) := by
  obtain ⟨H, ev, h⟩ := QCoh.internalHom F G
  refine ⟨H, ev, ?_⟩
  rw [internalHomComparison_eq_fppf]
  exact h .fppf (by simp)

end AlgebraicGeometry.GroupoidsOver.QCoh.Fppf

