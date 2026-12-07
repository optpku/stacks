module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.PullbackComparisonBasic

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Structure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Extension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.SectionTensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Inverse
public import ReasLib.CategoryTheory.Monoidal.Invertible.Duality
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Restriction of kernels, tensors, and inverse modules to schemes -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalCategory.isInvertibleObject
open CategoryTheory.ExactPairing

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}}

/-- A section of a restricted scheme module, viewed on its corresponding étale chart. -/
def ofRestrictSection {U : Over S} (A : (ofOver U).Modules)
    {V : U.left.Opensᵒᵖ} (s : ((restrictToScheme U).obj A).val.obj V) :
    A.val.obj (op (RestrictToScheme.siteObject U V.unop)) :=
  RestrictToScheme.sectionEquiv U A V.unop s

/-- A section on an open étale chart, viewed as a section of the restricted scheme module. -/
def toRestrictSection {U : Over S} (A : (ofOver U).Modules)
    {V : U.left.Opensᵒᵖ} (s : A.val.obj (op (RestrictToScheme.siteObject U V.unop))) :
    ((restrictToScheme U).obj A).val.obj V :=
  (RestrictToScheme.sectionEquiv U A V.unop).symm s

theorem ofRestrictSection_add {U : Over S} (A : (ofOver U).Modules)
    {V : U.left.Opensᵒᵖ} (x y : ((restrictToScheme U).obj A).val.obj V) :
    ofRestrictSection A (x + y) = ofRestrictSection A x + ofRestrictSection A y := rfl

theorem toRestrictSection_add {U : Over S} (A : (ofOver U).Modules)
    {V : U.left.Opensᵒᵖ} (x y : A.val.obj (op (RestrictToScheme.siteObject U V.unop))) :
    toRestrictSection A (x + y) = toRestrictSection A x + toRestrictSection A y := rfl

theorem asCommSection_add {X : AlgebraicSpace S} (A : X.Modules)
    {V : (smallEtaleSite X)ᵒᵖ} (x y : A.val.obj V) :
    RelativeProj.asCommSection A (x + y) =
      RelativeProj.asCommSection A x + RelativeProj.asCommSection A y := rfl

theorem ofCommSection_add {X : AlgebraicSpace S} (A : X.Modules)
    {V : (smallEtaleSite X)ᵒᵖ} (x y : ((toCommModules X).obj A).val.obj V) :
    RelativeProj.ofCommSection A (x + y) =
      RelativeProj.ofCommSection A x + RelativeProj.ofCommSection A y := rfl

theorem ofRestrictSection_smul {U : Over S} (A : (ofOver U).Modules)
    {V : U.left.Opensᵒᵖ} (r : U.left.sheaf.obj.obj V)
    (x : ((restrictToScheme U).obj A).val.obj V) :
    ofRestrictSection A (r • x) =
      (((RestrictToScheme.unitMap U).val.app V).hom r) • ofRestrictSection A x := rfl

theorem toRestrictSection_smul {U : Over S} (A : (ofOver U).Modules)
    {V : U.left.Opensᵒᵖ} (r : U.left.sheaf.obj.obj V)
    (x : A.val.obj (op (RestrictToScheme.siteObject U V.unop))) :
    toRestrictSection A ((((RestrictToScheme.unitMap U).val.app V).hom r) • x) =
      r • toRestrictSection A x := rfl

theorem asCommSection_smul {X : AlgebraicSpace S} (A : X.Modules)
    {V : (smallEtaleSite X)ᵒᵖ} (r : (commStructureSheaf X).obj.obj V) (x : A.val.obj V) :
    RelativeProj.asCommSection A (r • x) = r • RelativeProj.asCommSection A x := rfl

theorem ofCommSection_smul {X : AlgebraicSpace S} (A : X.Modules)
    {V : (smallEtaleSite X)ᵒᵖ} (r : (commStructureSheaf X).obj.obj V)
    (x : ((toCommModules X).obj A).val.obj V) :
    RelativeProj.ofCommSection A (r • x) = r • RelativeProj.ofCommSection A x := rfl

theorem ofRestrictSection_map {U : Over S} (A : (ofOver U).Modules)
    {V W : U.left.Opensᵒᵖ} (i : V ⟶ W) (x : ((restrictToScheme U).obj A).val.obj V) :
    ofRestrictSection A (((((restrictToScheme U).obj A).val.map i).hom) x) =
      (A.val.map ((SmallEtale.openChart (tautologicalChart U) ⋙
        SmallEtale.toPresentation (ofOver U)).op.map i)).hom (ofRestrictSection A x) := rfl

theorem toRestrictSection_map {U : Over S} (A : (ofOver U).Modules)
    {V W : U.left.Opensᵒᵖ} (i : V ⟶ W)
    (x : A.val.obj (op (RestrictToScheme.siteObject U V.unop))) :
    ((((restrictToScheme U).obj A).val.map i).hom) (toRestrictSection A x) =
      toRestrictSection A (V := W) ((A.val.map
        ((SmallEtale.openChart (tautologicalChart U) ⋙
          SmallEtale.toPresentation (ofOver U)).op.map i)).hom x) := rfl

/-! The canonical section restriction is the map of the restricted presheaf.
This interface keeps the underlying section map visible to downstream chart
comparisons instead of replacing it by an arbitrary function. -/
def restrictSectionMap {U : Over S} (A : (ofOver U).Modules)
    {V W : U.left.Opensᵒᵖ} (i : V ⟶ W) :
    ((restrictToScheme U).obj A).val.obj V →
      ((restrictToScheme U).obj A).val.obj W :=
  fun x ↦ (((restrictToScheme U).obj A).val.map i).hom x

theorem restrictSectionMap_apply {U : Over S} (A : (ofOver U).Modules)
    {V W : U.left.Opensᵒᵖ} (i : V ⟶ W)
    (x : ((restrictToScheme U).obj A).val.obj V) :
    restrictSectionMap A i x =
      ((((restrictToScheme U).obj A).val.map i).hom x) := rfl

theorem asCommSection_map {X : AlgebraicSpace S} (A : X.Modules)
    {V W : (smallEtaleSite X)ᵒᵖ} (i : V ⟶ W) (x : A.val.obj V) :
    RelativeProj.asCommSection A (U := W) ((A.val.map i).hom x) =
      ((((toCommModules X).obj A).val.map i).hom) (RelativeProj.asCommSection A x) := rfl

theorem ofCommSection_map {X : AlgebraicSpace S} (A : X.Modules)
    {V W : (smallEtaleSite X)ᵒᵖ} (i : V ⟶ W)
    (x : ((toCommModules X).obj A).val.obj V) :
    (A.val.map i).hom (RelativeProj.ofCommSection A x) =
      RelativeProj.ofCommSection A (((((toCommModules X).obj A).val.map i).hom) x) := rfl

/-- Kernel comparison for restriction of modules from `ofOver U` to the underlying scheme. -/
def restrictKernelComparison {U : Over S} {A B : (ofOver U).Modules} (f : A ⟶ B) :
    (restrictToScheme U).obj (kernel f) ⟶ kernel ((restrictToScheme U).map f) :=
  kernelComparison f (restrictToScheme U)

/-- Restriction of modules preserves kernels of module morphisms. -/
instance instIsIso_restrictKernelComparison {U : Over S} {A B : (ofOver U).Modules}
    (f : A ⟶ B) :
    IsIso (restrictKernelComparison f) := by
  letI := (RestrictToScheme.extensionAdjunction U).isRightAdjoint
  change IsIso (kernelComparison f (restrictToScheme U))
  infer_instance

theorem commTensorSection_add_right {X : AlgebraicSpace S} (A B : X.Modules)
    {V : (smallEtaleSite X)ᵒᵖ}
    (x : ((toCommModules X).obj A).val.obj V)
    (y y' : ((toCommModules X).obj B).val.obj V) :
    RelativeProj.commTensorSection A B x (y + y') =
      RelativeProj.commTensorSection A B x y + RelativeProj.commTensorSection A B x y' := by
  unfold RelativeProj.commTensorSection RelativeProj.commPointwiseTensor
  erw [TensorProduct.tmul_add, map_add, map_add]

theorem commTensorSection_add_left {X : AlgebraicSpace S} (A B : X.Modules)
    {V : (smallEtaleSite X)ᵒᵖ}
    (x x' : ((toCommModules X).obj A).val.obj V)
    (y : ((toCommModules X).obj B).val.obj V) :
    RelativeProj.commTensorSection A B (x + x') y =
      RelativeProj.commTensorSection A B x y + RelativeProj.commTensorSection A B x' y := by
  unfold RelativeProj.commTensorSection RelativeProj.commPointwiseTensor
  erw [TensorProduct.add_tmul, map_add, map_add]

theorem commTensorSection_smul_right {X : AlgebraicSpace S} (A B : X.Modules)
    {V : (smallEtaleSite X)ᵒᵖ}
    (x : ((toCommModules X).obj A).val.obj V) (r : (commStructureSheaf X).obj.obj V)
    (y : ((toCommModules X).obj B).val.obj V) :
    RelativeProj.commTensorSection A B x (r • y) =
      r • RelativeProj.commTensorSection A B x y := by
  unfold RelativeProj.commTensorSection RelativeProj.commPointwiseTensor
  erw [TensorProduct.tmul_smul (R := (commStructureSheaf X).obj.obj V) r x y,
    map_smul, map_smul]
  rfl

theorem commTensorSection_smul_left {X : AlgebraicSpace S} (A B : X.Modules)
    {V : (smallEtaleSite X)ᵒᵖ} (r : (commStructureSheaf X).obj.obj V)
    (x : ((toCommModules X).obj A).val.obj V)
    (y : ((toCommModules X).obj B).val.obj V) :
    RelativeProj.commTensorSection A B (r • x) y =
      r • RelativeProj.commTensorSection A B x y := by
  unfold RelativeProj.commTensorSection RelativeProj.commPointwiseTensor
  erw [← TensorProduct.smul_tmul' (R := (commStructureSheaf X).obj.obj V) r x y,
    map_smul, map_smul]
  rfl

theorem commTensorSection_map {X : AlgebraicSpace S} (A B : X.Modules)
    {V W : (smallEtaleSite X)ᵒᵖ} (i : V ⟶ W)
    (x : ((toCommModules X).obj A).val.obj V)
    (y : ((toCommModules X).obj B).val.obj V) :
    (((toCommModules X).obj (A ⊗ B)).val.map i).hom
        (RelativeProj.commTensorSection A B x y) =
      RelativeProj.commTensorSection A B
        ((((toCommModules X).obj A).val.map i).hom x)
        ((((toCommModules X).obj B).val.map i).hom y) := by
  unfold RelativeProj.commTensorSection RelativeProj.commPointwiseTensor
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  erw [PresheafOfModules.Monoidal.tensorObj_map_tmul]
  rfl

set_option maxHeartbeats 400000 in
theorem restrictTensorSection_map {U : Over S} (A B : (ofOver U).Modules)
    {V W : U.left.Opensᵒᵖ} (i : V ⟶ W)
    (x : ((restrictToScheme U).obj A).val.obj V)
    (y : ((restrictToScheme U).obj B).val.obj V) :
    ((((restrictToScheme U).obj (A ⊗ B)).val.map i).hom)
        (toRestrictSection (A ⊗ B)
          (RelativeProj.ofCommSection (A ⊗ B)
            (RelativeProj.commTensorSection A B
              (RelativeProj.asCommSection A (ofRestrictSection A x))
              (RelativeProj.asCommSection B (ofRestrictSection B y))))) =
      toRestrictSection (A ⊗ B)
        (RelativeProj.ofCommSection (A ⊗ B)
          (RelativeProj.commTensorSection A B
            (RelativeProj.asCommSection A
              (ofRestrictSection A (((((restrictToScheme U).obj A).val.map i).hom) x)))
            (RelativeProj.asCommSection B
              (ofRestrictSection B (((((restrictToScheme U).obj B).val.map i).hom) y))))) := by
  let j := (SmallEtale.openChart (tautologicalChart U) ⋙
    SmallEtale.toPresentation (ofOver U)).op.map i
  erw [toRestrictSection_map (A ⊗ B) i, ofCommSection_map (A ⊗ B) j,
    commTensorSection_map A B j, ofRestrictSection_map A i, ofRestrictSection_map B i,
    asCommSection_map A j, asCommSection_map B j]
  rfl

/-- The sectionwise bilinear map presenting restriction of a tensor product. -/
def restrictTensorBilinear {U : Over S} (A B : (ofOver U).Modules) :
    SheafOfModules.RingedSite.SectionBilinearMap.{u, u} U.left.sheaf
      ((restrictToScheme U).obj A) ((restrictToScheme U).obj B)
      ((restrictToScheme U).obj (A ⊗ B)) where
  app V :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            toRestrictSection (A ⊗ B)
              (RelativeProj.ofCommSection (A ⊗ B)
                (RelativeProj.commTensorSection A B
                  (RelativeProj.asCommSection A (ofRestrictSection A x))
                  (RelativeProj.asCommSection B (ofRestrictSection B y))))
          map_add' := fun y y' ↦ by
            simp only [ofRestrictSection_add, asCommSection_add,
              commTensorSection_add_right, ofCommSection_add, toRestrictSection_add]
          map_smul' := fun r y ↦ by
            simp only [ofRestrictSection_smul, RingHom.id_apply]
            erw [asCommSection_smul, commTensorSection_smul_right,
              ofCommSection_smul, toRestrictSection_smul] }
      map_add' := fun x x' ↦ LinearMap.ext fun y ↦ by
        simp only [ofRestrictSection_add, asCommSection_add,
          commTensorSection_add_left, ofCommSection_add, toRestrictSection_add,
          LinearMap.add_apply]
        rfl
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        simp only [ofRestrictSection_smul, RingHom.id_apply, LinearMap.smul_apply]
        erw [asCommSection_smul, commTensorSection_smul_left,
          ofCommSection_smul, toRestrictSection_smul]
        rfl }
  naturality i x y := restrictTensorSection_map A B i x y

/-- The lax comparison `restrict A ⊗ restrict B ⟶ restrict(A ⊗ B)`. -/
def restrictTensorLax {U : Over S} (A B : (ofOver U).Modules) :
    ((restrictToScheme U).obj A ⊗ (restrictToScheme U).obj B : U.left.Modules) ⟶
      (restrictToScheme U).obj (A ⊗ B) :=
  (restrictTensorBilinear A B).hom

section TensorLaws

open SheafOfModules.RingedSite

set_option backward.isDefEq.respectTransparency false

/-- The existing commutative section pairing is the canonical pure tensor followed by
the unit of the specified coefficient equivalence. -/
theorem commTensorSection_eq_unit_tensorSection {X : AlgebraicSpace S} (A B : X.Modules)
    (V : (smallEtaleSite X)ᵒᵖ)
    (x : ((toCommModules X).obj A).val.obj V)
    (y : ((toCommModules X).obj B).val.obj V) :
    RelativeProj.commTensorSection A B x y =
      (((commModulesEquivalence X).unit.app
        ((toCommModules X).obj A ⊗ (toCommModules X).obj B)).val.app V).hom
          (tensorSection (commStructureSheaf X) V x y) := by
  rfl

/-- The original section pairing commutes with the actual tensor of module maps. -/
theorem commTensorSection_naturality {X : AlgebraicSpace S}
    {A B A' B' : X.Modules} (f : A ⟶ B) (g : A' ⟶ B')
    (V : (smallEtaleSite X)ᵒᵖ)
    (x : ((toCommModules X).obj A).val.obj V)
    (y : ((toCommModules X).obj A').val.obj V) :
    ((((toCommModules X).map (f ⊗ₘ g)).val.app V).hom)
      (RelativeProj.commTensorSection A A' x y) =
    RelativeProj.commTensorSection B B'
      ((((toCommModules X).map f).val.app V).hom x)
      ((((toCommModules X).map g).val.app V).hom y) := by
  rw [commTensorSection_eq_unit_tensorSection, commTensorSection_eq_unit_tensorSection]
  let e := commModulesEquivalence X
  have h := congrArg (fun k ↦ (k.val.app V).hom
      (tensorSection (commStructureSheaf X) V x y))
    (e.unit.naturality ((toCommModules X).map f ⊗ₘ (toCommModules X).map g))
  exact h.symm.trans (congrArg
    (fun s ↦ (((commModulesEquivalence X).unit.app
      ((toCommModules X).obj B ⊗ (toCommModules X).obj B')).val.app V).hom s)
    (tensorSection_naturality (commStructureSheaf X)
      ((toCommModules X).map f) ((toCommModules X).map g) V x y))

/-- The specified comparison sends a pure tensor section to the original étale pairing.
This computation does not require quasi-coherence. -/
@[simp]
theorem restrictTensorLax_tensorSection {U : Over S} (A B : (ofOver U).Modules)
    (V : U.left.Opensᵒᵖ)
    (x : ((restrictToScheme U).obj A).val.obj V)
    (y : ((restrictToScheme U).obj B).val.obj V) :
    ((restrictTensorLax A B).val.app V).hom
        (SheafOfModules.RingedSite.tensorSection U.left.sheaf V x y) =
      toRestrictSection (A ⊗ B)
        (RelativeProj.moduleTensorSection A B
          (ofRestrictSection A x) (ofRestrictSection B y)) := by
  exact SheafOfModules.RingedSite.SectionBilinearMap.hom_tensorSection.{u, u, u}
    (restrictTensorBilinear A B) V x y

/-- Before sheafification, the comparison is exactly the linear map induced by the
specified sectionwise bilinear map. In particular, checking its formula on pure
tensors identifies the whole map from the pointwise tensor presheaf. -/
theorem restrictTensorLax_presheafComparison {U : Over S}
    (A B : (ofOver U).Modules) :
    SheafOfModules.RingedSite.tensorSectionComparison U.left.sheaf
        ((restrictToScheme U).obj A) ((restrictToScheme U).obj B) ≫
        (restrictTensorLax A B).val = (restrictTensorBilinear A B).toHom := by
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  exact restrictTensorLax_tensorSection A B V x y

/-- A morphism with the specified formula on pure tensor sections is the original
restriction comparison. This uses sheaf tensor extensionality, without asserting
that arbitrary global sections are sums of pure tensors. -/
theorem restrictTensorLax_eq_of_tensorSection {U : Over S}
    (A B : (ofOver U).Modules)
    (f : ((restrictToScheme U).obj A ⊗ (restrictToScheme U).obj B : U.left.Modules) ⟶
      (restrictToScheme U).obj (A ⊗ B))
    (hf : ∀ (V : U.left.Opensᵒᵖ)
      (x : ((restrictToScheme U).obj A).val.obj V)
      (y : ((restrictToScheme U).obj B).val.obj V),
      (f.val.app V).hom
          (SheafOfModules.RingedSite.tensorSection U.left.sheaf V x y) =
        toRestrictSection (A ⊗ B)
          (RelativeProj.moduleTensorSection A B
            (ofRestrictSection A x) (ofRestrictSection B y))) :
    f = restrictTensorLax A B := by
  apply SheafOfModules.RingedSite.SectionBilinearMap.tensorHom_ext.{u, u, u}
  intro V x y
  exact (hf V x y).trans (restrictTensorLax_tensorSection A B V x y).symm

/-- The original space-module pairing commutes with every small étale
restriction, including arrows which are not open immersions. -/
theorem moduleTensorSection_map {X : AlgebraicSpace S} (A B : X.Modules)
    {V W : (smallEtaleSite X)ᵒᵖ} (g : V ⟶ W)
    (x : A.val.obj V) (y : B.val.obj V) :
    ((A ⊗ B).val.map g).hom (RelativeProj.moduleTensorSection A B x y) =
      RelativeProj.moduleTensorSection A B (U := W)
        ((A.val.map g).hom x) ((B.val.map g).hom y) := by
  unfold RelativeProj.moduleTensorSection
  rw [ofCommSection_map, commTensorSection_map, asCommSection_map, asCommSection_map]

/-- The square for the specified comparison on all tensor sections under
restriction of scheme opens. This is an equality on arbitrary sections of the
sheaf tensor, not merely on pure tensors. -/
theorem restrictTensorLax_restriction {U : Over S} (A B : (ofOver U).Modules)
    {V W : U.left.Opensᵒᵖ} (g : V ⟶ W)
    (t : (((restrictToScheme U).obj A ⊗ (restrictToScheme U).obj B : U.left.Modules)).val.obj V) :
    ((((restrictToScheme U).obj (A ⊗ B)).val.map g).hom
      (((restrictTensorLax A B).val.app V).hom t)) =
    ((restrictTensorLax A B).val.app W).hom
      (((((restrictToScheme U).obj A ⊗ (restrictToScheme U).obj B : U.left.Modules)).val.map g).hom t) :=
  (PresheafOfModules.naturality_apply (restrictTensorLax A B).val g t).symm

/-- Restrict the actual value of the original comparison to an arbitrary
further étale chart. The right hand side is the native pairing on that chart;
no Zariski assumption on `g` is made. Together with
`restrictTensorLax_presheafComparison`, this specifies the chart square before
sheafification, where pure tensors determine the entire comparison. -/
theorem restrictTensorLax_etale_refinement {U : Over S} (A B : (ofOver U).Modules)
    (V : U.left.Opensᵒᵖ) {W : smallEtaleSite (ofOver U)}
    (g : W ⟶ RestrictToScheme.siteObject U V.unop)
    (x : ((restrictToScheme U).obj A).val.obj V)
    (y : ((restrictToScheme U).obj B).val.obj V) :
    ((A ⊗ B).val.map g.op).hom
      (ofRestrictSection (A ⊗ B)
        (((restrictTensorLax A B).val.app V).hom
          (tensorSection U.left.sheaf V x y))) =
      RelativeProj.moduleTensorSection A B (U := op W)
        ((A.val.map g.op).hom (ofRestrictSection A x))
        ((B.val.map g.op).hom (ofRestrictSection B y)) := by
  rw [restrictTensorLax_tensorSection]
  exact moduleTensorSection_map A B g.op (ofRestrictSection A x) (ofRestrictSection B y)

/-- Naturality of the specified lax comparison, without quasi-coherence assumptions. -/
theorem restrictTensorLax_naturality {U : Over S}
    {A B A' B' : (ofOver U).Modules} (f : A ⟶ B) (g : A' ⟶ B') :
    ((restrictToScheme U).map f ⊗ₘ (restrictToScheme U).map g) ≫ restrictTensorLax B B' =
      restrictTensorLax A A' ≫ (restrictToScheme U).map (f ⊗ₘ g) := by
  apply tensorSection_hom_ext U.left.sheaf
  intro V x y
  change ((restrictTensorLax B B').val.app V).hom
      (((((restrictToScheme U).map f ⊗ₘ (restrictToScheme U).map g).val.app V).hom)
        (tensorSection U.left.sheaf V x y)) =
    ((((restrictToScheme U).map (f ⊗ₘ g)).val.app V).hom)
      (((restrictTensorLax A A').val.app V).hom (tensorSection U.left.sheaf V x y))
  have ht := tensorSection_naturality U.left.sheaf
    ((restrictToScheme U).map f) ((restrictToScheme U).map g) V x y
  rw [ht, restrictTensorLax_tensorSection, restrictTensorLax_tensorSection]
  exact congrArg (fun s ↦ toRestrictSection (B ⊗ B')
    (RelativeProj.ofCommSection (B ⊗ B') s))
    (commTensorSection_naturality f g
      (op (RestrictToScheme.siteObject U V.unop))
      (RelativeProj.asCommSection A (ofRestrictSection A x))
      (RelativeProj.asCommSection A' (ofRestrictSection A' y))).symm


/-- On every further étale chart, the specified comparison commutes with
 the actual composition isomorphisms of chart restriction. No affineness or
quasi-coherence is needed for this forward square. -/
theorem restrictTensorLax_chartRestriction {X : AlgebraicSpace S}
    (M N : X.Modules) {V W : smallEtaleSite X} (a : W ⟶ V) :
    let A := (Modules.restrictFunctor (ofOverMap a.left)).obj
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
    let B := (Modules.restrictFunctor (ofOverMap a.left)).obj
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)
    (((restrictToScheme W.left).map ((RestrictToScheme.chartRestrictionIso a).hom.app M)) ⊗ₘ
      ((restrictToScheme W.left).map ((RestrictToScheme.chartRestrictionIso a).hom.app N))) ≫
        restrictTensorLax
          ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M)
          ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj N) =
      restrictTensorLax A B ≫ (restrictToScheme W.left).map
        (((RestrictToScheme.chartRestrictionIso a).hom.app M) ⊗ₘ
          ((RestrictToScheme.chartRestrictionIso a).hom.app N)) :=
  restrictTensorLax_naturality ((RestrictToScheme.chartRestrictionIso a).hom.app M)
    ((RestrictToScheme.chartRestrictionIso a).hom.app N)

/-- Naturality of the original bilinear pairing on actual sections. -/
theorem restrictTensorBilinear_naturality {U : Over S}
    {A B A' B' : (ofOver U).Modules} (f : A ⟶ B) (g : A' ⟶ B')
    (V : U.left.Opensᵒᵖ)
    (x : ((restrictToScheme U).obj A).val.obj V)
    (y : ((restrictToScheme U).obj A').val.obj V) :
    ((((restrictToScheme U).map (f ⊗ₘ g)).val.app V).hom)
        ((restrictTensorBilinear A A').app V x y) =
      (restrictTensorBilinear B B').app V
        ((((restrictToScheme U).map f).val.app V).hom x)
        ((((restrictToScheme U).map g).val.app V).hom y) := by
  exact congrArg (fun s ↦ toRestrictSection (B ⊗ B')
    (RelativeProj.ofCommSection (B ⊗ B') s))
    (commTensorSection_naturality f g
      (op (RestrictToScheme.siteObject U V.unop))
      (RelativeProj.asCommSection A (ofRestrictSection A x))
      (RelativeProj.asCommSection A' (ofRestrictSection A' y)))


set_option maxHeartbeats 400000 in
/-- The transported associator identifies the two iterated original section pairings. -/
theorem commTensorSection_assoc {X : AlgebraicSpace S} (A B C : X.Modules)
    (V : (smallEtaleSite X)ᵒᵖ)
    (x : ((toCommModules X).obj A).val.obj V)
    (y : ((toCommModules X).obj B).val.obj V)
    (z : ((toCommModules X).obj C).val.obj V) :
    ((((toCommModules X).map (α_ A B C).hom).val.app V).hom)
      (RelativeProj.commTensorSection (A ⊗ B) C
        (RelativeProj.commTensorSection A B x y) z) =
      RelativeProj.commTensorSection A (B ⊗ C) x
        (RelativeProj.commTensorSection B C y z) := by
  let T := toCommModules X
  letI : T.Monoidal :=
    inferInstanceAs ((CategoryTheory.Monoidal.equivalenceTransported
      (commModulesEquivalence X)).inverse.Monoidal)
  have h := congrArg (fun k ↦ (k.val.app V).hom
      (tensorSection (commStructureSheaf X) V
        (tensorSection (commStructureSheaf X) V x y) z))
    (Functor.LaxMonoidal.associativity T A B C)
  simp only [← tensorHom_id, ← id_tensorHom, SheafOfModules.comp_val,
    PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  have hL := tensorSection_naturality (commStructureSheaf X)
    (Functor.LaxMonoidal.μ T A B) (𝟙 (T.obj C)) V
    (tensorSection (commStructureSheaf X) V x y) z
  have hR := tensorSection_naturality (commStructureSheaf X)
    (𝟙 (T.obj A)) (Functor.LaxMonoidal.μ T B C) V x
    (tensorSection (commStructureSheaf X) V y z)
  have hα := tensorSection_assoc (commStructureSheaf X) V x y z
  have hL' := congrArg (fun s ↦ ((T.map (α_ A B C).hom).val.app V).hom
    (((Functor.LaxMonoidal.μ T (A ⊗ B) C).val.app V).hom s)) hL
  have hR₁ := congrArg (fun s ↦
    ((Functor.LaxMonoidal.μ T A (B ⊗ C)).val.app V).hom
      (((𝟙 (T.obj A) ⊗ₘ Functor.LaxMonoidal.μ T B C).val.app V).hom s)) hα
  have hR₂ := congrArg
    (fun s ↦ ((Functor.LaxMonoidal.μ T A (B ⊗ C)).val.app V).hom s) hR
  exact hL'.symm.trans (h.trans (hR₁.trans hR₂))

end TensorLaws


section ChartSections

set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- The top-open chart, postcomposed into `X`, is canonically the original chart. -/
def chartTopIso {X : AlgebraicSpace S} (V : smallEtaleSite X) :
    (restrictPostcompose V.hom).obj (RestrictToScheme.siteObject V.left ⊤) ≅ V :=
  MorphismProperty.CostructuredArrow.isoMk
    (Over.isoMk V.left.left.topIso (by rfl)) trivial trivial (by
      change ofOverMap _ ≫ V.hom = _
      simp only [restrictPostcompose, RestrictToScheme.siteObject]
      rfl)

/-- Top-open evaluation of the module restricted to a chart. -/
abbrev chartSectionModule {X : AlgebraicSpace S} (M : X.Modules)
    (V : smallEtaleSite X) :=
  ((restrictToScheme V.left).obj
    ((@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)).val.obj (op ⊤)

/-- Forward top-open coordinates use the inverse top-open inclusion. -/
def chartSectionToNative {X : AlgebraicSpace S} (M : X.Modules)
    (V : smallEtaleSite X) (x : chartSectionModule M V) : M.val.obj (op V) :=
  (M.val.map (chartTopIso V).inv.op).hom
    (ofRestrictSection ((@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
      (V := op ⊤) x)

/-- Reverse top-open coordinates use the top-open inclusion itself. -/
def chartSectionFromNative {X : AlgebraicSpace S} (M : X.Modules)
    (V : smallEtaleSite X) (x : M.val.obj (op V)) : chartSectionModule M V :=
  toRestrictSection ((@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
    (V := op ⊤) ((M.val.map (chartTopIso V).hom.op).hom x)

theorem chartSectionFromNative_toNative {X : AlgebraicSpace S} (M : X.Modules)
    (V : smallEtaleSite X) (x : chartSectionModule M V) :
    chartSectionFromNative M V (chartSectionToNative M V x) = x := by
  let e := (M.val.presheaf.mapIso (chartTopIso V).op)
  have h := ConcreteCategory.congr_hom e.inv_hom_id
    (RestrictToScheme.sectionEquiv V.left
      ((@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) ⊤ x)
  exact (congrArg (RestrictToScheme.sectionEquiv V.left
    ((@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) ⊤).symm h).trans
      ((RestrictToScheme.sectionEquiv V.left
        ((@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) ⊤).symm_apply_apply x)

theorem chartSectionToNative_fromNative {X : AlgebraicSpace S} (M : X.Modules)
    (V : smallEtaleSite X) (x : M.val.obj (op V)) :
    chartSectionToNative M V (chartSectionFromNative M V x) = x := by
  exact ConcreteCategory.congr_hom (M.val.presheaf.mapIso (chartTopIso V).op).hom_inv_id x

/-- Actual top-open coordinates, before bundling their coefficient compatibility. -/
def chartSectionEquiv {X : AlgebraicSpace S} (M : X.Modules)
    (V : smallEtaleSite X) : chartSectionModule M V ≃ M.val.obj (op V) where
  toFun := chartSectionToNative M V
  invFun := chartSectionFromNative M V
  left_inv := chartSectionFromNative_toNative M V
  right_inv := chartSectionToNative_fromNative M V

/-- The underlying restriction is the actual presheaf map `M.val.map h.op`. -/
def chartSectionRestrictionFun {X : AlgebraicSpace S} (M : X.Modules)
    {V W : smallEtaleSite X} (h : W ⟶ V) :
    chartSectionModule M V → chartSectionModule M W :=
  fun x ↦ (chartSectionEquiv M W).symm
    ((M.val.map h.op).hom (chartSectionEquiv M V x))

theorem chartSectionToNative_add {X : AlgebraicSpace S} (M : X.Modules)
    (V : smallEtaleSite X) (x y : chartSectionModule M V) :
    chartSectionToNative M V (x + y) = chartSectionToNative M V x + chartSectionToNative M V y := by
  unfold chartSectionToNative
  rw [ofRestrictSection_add]
  exact map_add _ _ _

theorem chartSectionFromNative_add {X : AlgebraicSpace S} (M : X.Modules)
    (V : smallEtaleSite X) (x y : M.val.obj (op V)) :
    chartSectionFromNative M V (x + y) = chartSectionFromNative M V x + chartSectionFromNative M V y := by
  unfold chartSectionFromNative
  rw [map_add, toRestrictSection_add]

theorem chartSectionRestrictionFun_add {X : AlgebraicSpace S} (M : X.Modules)
    {V W : smallEtaleSite X} (h : W ⟶ V) (x y : chartSectionModule M V) :
    chartSectionRestrictionFun M h (x + y) =
      chartSectionRestrictionFun M h x + chartSectionRestrictionFun M h y := by
  change chartSectionFromNative M W ((M.val.map h.op).hom (chartSectionToNative M V (x + y))) =
    chartSectionFromNative M W ((M.val.map h.op).hom (chartSectionToNative M V x)) +
      chartSectionFromNative M W ((M.val.map h.op).hom (chartSectionToNative M V y))
  rw [chartSectionToNative_add, map_add, chartSectionFromNative_add]

/-- Coefficient compatibility includes both top-open coefficient comparisons. -/
theorem chartSectionRestrictionFun_smul {X : AlgebraicSpace S} (M : X.Modules)
    {V W : smallEtaleSite X} (h : W ⟶ V)
    (r : (commStructurePresheaf X).obj (op V)) (x : chartSectionModule M V) :
    chartSectionRestrictionFun M h (r • x) =
      ((commStructurePresheaf X).map h.op).hom r • chartSectionRestrictionFun M h x := by
  sorry

/-- Canonical cross-chart restriction, linear into restriction of scalars.
No affineness or quasicoherence is needed for this construction. -/
def chartSectionRestriction {X : AlgebraicSpace S} (M : X.Modules)
    {V W : smallEtaleSite X} (h : W ⟶ V) :
    chartSectionModule M V ⟶
      (ModuleCat.restrictScalars ((commStructurePresheaf X).map h.op).hom).obj
        (chartSectionModule M W) :=
  ModuleCat.ofHom (R := (commStructurePresheaf X).obj (op V))
    (X := chartSectionModule M V)
    (Y := (ModuleCat.restrictScalars ((commStructurePresheaf X).map h.op).hom).obj
      (chartSectionModule M W))
    { toFun := chartSectionRestrictionFun M h
      map_add' := chartSectionRestrictionFun_add M h
      map_smul' := chartSectionRestrictionFun_smul M h }

@[simp]
theorem chartSectionRestriction_native {X : AlgebraicSpace S} (M : X.Modules)
    {V W : smallEtaleSite X} (h : W ⟶ V) (x : chartSectionModule M V) :
    chartSectionEquiv M W (chartSectionRestriction M h x) =
      (M.val.map h.op).hom (chartSectionEquiv M V x) :=
  (chartSectionEquiv M W).apply_symm_apply _

@[simp]
theorem chartSectionRestriction_id {X : AlgebraicSpace S} (M : X.Modules)
    (V : smallEtaleSite X) (x : chartSectionModule M V) :
    chartSectionRestriction M (𝟙 V) x = x := by
  change (chartSectionEquiv M V).symm
    ((M.val.map (𝟙 V).op).hom (chartSectionEquiv M V x)) = x
  simp

theorem chartSectionRestriction_comp {X : AlgebraicSpace S} (M : X.Modules)
    {V W Z : smallEtaleSite X} (h : W ⟶ V) (k : Z ⟶ W)
    (x : chartSectionModule M V) :
    chartSectionRestriction M (k ≫ h) x =
      chartSectionRestriction M k (chartSectionRestriction M h x) := by
  apply (chartSectionEquiv M Z).injective
  calc
    _ = (M.val.map (k ≫ h).op).hom (chartSectionEquiv M V x) :=
      chartSectionRestriction_native M (k ≫ h) x
    _ = (M.val.map k.op).hom ((M.val.map h.op).hom (chartSectionEquiv M V x)) :=
      ConcreteCategory.congr_hom (M.val.presheaf.map_comp h.op k.op) _
    _ = (M.val.map k.op).hom (chartSectionEquiv M W (chartSectionRestriction M h x)) :=
      congrArg (M.val.map k.op).hom (chartSectionRestriction_native M h x).symm
    _ = _ := (chartSectionRestriction_native M k (chartSectionRestriction M h x)).symm

/-- The tensor comparison on the represented étale chart, in the oplax direction. -/
def chartTensorIso {X : AlgebraicSpace S} (M N : X.Modules)
    (V : smallEtaleSite X) :
    (@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj (M ⊗ N) ≅
      (@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M ⊗
        (@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N := by
  -- Keep the specified oplax map, but use the existing explicit geometric
  -- reverse instead of selecting section preimages from bijectivity.
  let e : (pullback V.hom).obj (M ⊗ N) ≅
      (pullback V.hom).obj M ⊗ (pullback V.hom).obj N :=
    { hom := RelativeProj.pullbackTensorOplax V.hom M N
      inv := PullbackTensor.tensorInverse V.hom M N
      hom_inv_id := by
        rw [RelativeProj.pullbackTensorOplax_eq, DirectTensorComparison.tensorComparison_eq_geometric]
        exact (DirectTensorComparison.geometricScalarTensorIso V.hom M N).hom_inv_id
      inv_hom_id := by
        rw [RelativeProj.pullbackTensorOplax_eq, DirectTensorComparison.tensorComparison_eq_geometric]
        exact (DirectTensorComparison.geometricScalarTensorIso V.hom M N).inv_hom_id }
  exact (restrictFunctorIsoPullback V.hom).app (M ⊗ N) ≪≫ e ≪≫
    tensorIso ((restrictFunctorIsoPullback V.hom).app M).symm
      ((restrictFunctorIsoPullback V.hom).app N).symm

/-- Top-open sections of the tensor of the two chart restrictions. -/
abbrev chartTensorSectionModule {X : AlgebraicSpace S} (M N : X.Modules)
    (V : smallEtaleSite X) :=
  ((restrictToScheme V.left).obj
    ((@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M ⊗
      (@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)).val.obj (op ⊤)

/-- Tensor sections restrict through the actual `(M ⊗ N).val.map h.op`.
The two chart comparisons are the specified pullback tensor comparisons. -/
def chartTensorSectionRestriction {X : AlgebraicSpace S} (M N : X.Modules)
    {V W : smallEtaleSite X} (h : W ⟶ V) :
    chartTensorSectionModule M N V ⟶
      (ModuleCat.restrictScalars ((commStructurePresheaf X).map h.op).hom).obj
        (chartTensorSectionModule M N W) :=
  (((restrictToScheme V.left).map (chartTensorIso M N V).inv).val.app (op ⊤)) ≫
    chartSectionRestriction (M ⊗ N) h ≫
      (ModuleCat.restrictScalars ((commStructurePresheaf X).map h.op).hom).map
        (((restrictToScheme W.left).map (chartTensorIso M N W).hom).val.app (op ⊤))

@[simp]
theorem chartTensorSectionRestriction_id {X : AlgebraicSpace S} (M N : X.Modules)
    (V : smallEtaleSite X) (x : chartTensorSectionModule M N V) :
    chartTensorSectionRestriction M N (𝟙 V) x = x := by
  let e := (SheafOfModules.evaluation V.left.left.ringCatSheaf (op ⊤)).mapIso
    ((restrictToScheme V.left).mapIso (chartTensorIso M N V))
  change e.hom (chartSectionRestriction (M ⊗ N) (𝟙 V) (e.inv x)) = x
  rw [chartSectionRestriction_id]
  exact ConcreteCategory.congr_hom e.inv_hom_id x

theorem chartTensorSectionRestriction_comp {X : AlgebraicSpace S} (M N : X.Modules)
    {V W Z : smallEtaleSite X} (h : W ⟶ V) (k : Z ⟶ W)
    (x : chartTensorSectionModule M N V) :
    chartTensorSectionRestriction M N (k ≫ h) x =
      chartTensorSectionRestriction M N k (chartTensorSectionRestriction M N h x) := by
  let eV := (SheafOfModules.evaluation V.left.left.ringCatSheaf (op ⊤)).mapIso
    ((restrictToScheme V.left).mapIso (chartTensorIso M N V))
  let eW := (SheafOfModules.evaluation W.left.left.ringCatSheaf (op ⊤)).mapIso
    ((restrictToScheme W.left).mapIso (chartTensorIso M N W))
  let eZ := (SheafOfModules.evaluation Z.left.left.ringCatSheaf (op ⊤)).mapIso
    ((restrictToScheme Z.left).mapIso (chartTensorIso M N Z))
  change eZ.hom (chartSectionRestriction (M ⊗ N) (k ≫ h) (eV.inv x)) =
    eZ.hom (chartSectionRestriction (M ⊗ N) k
      (eW.inv (eW.hom (chartSectionRestriction (M ⊗ N) h (eV.inv x)))))
  exact (congrArg eZ.hom (chartSectionRestriction_comp (M ⊗ N) h k (eV.inv x))).trans
    (congrArg (fun y ↦ eZ.hom (chartSectionRestriction (M ⊗ N) k y))
      (ConcreteCategory.congr_hom eW.hom_inv_id
        (chartSectionRestriction (M ⊗ N) h (eV.inv x))).symm)

/-- Cross-chart restriction of the original section pairing. -/
theorem chartTensorSectionRestriction_pairing {X : AlgebraicSpace S} (M N : X.Modules)
    {V W : smallEtaleSite X} (h : W ⟶ V)
    (x : chartSectionModule M V) (y : chartSectionModule N V) :
    chartTensorSectionRestriction M N h
      ((restrictTensorBilinear
        ((@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
        ((@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)).app (op ⊤) x y) =
      (restrictTensorBilinear
        ((@restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M)
        ((@restrictFunctor S (ofOver W.left) X W.hom W.prop).obj N)).app (op ⊤)
          (chartSectionRestriction M h x) (chartSectionRestriction N h y) := by
  sorry

/-- Restriction on represented schemes, evaluated using the actual restriction
adjunction unit and direct-image section comparisons. The inverse image of the
top open is explicitly identified with the source top open. -/
def representedSectionRestriction {Z T : Over S} (t : T ⟶ Z)
    [Etale (ofOverMap t)] (A : (ofOver Z).Modules)
    (x : ((restrictToScheme Z).obj A).val.obj (op ⊤)) :
    ((restrictToScheme T).obj ((restrictFunctor (ofOverMap t)).obj A)).val.obj (op ⊤) := by
  let B := (restrictFunctor (ofOverMap t)).obj A
  let y := (((restrictToScheme Z).map
    ((restrictAdjunction (ofOverMap t)).unit.app A)).val.app (op ⊤)).hom x
  let z := SchemeRestriction.pushforwardComparisonSectionEquiv t B ⊤ y
  exact (SchemeRestriction.schemePushforwardSectionEquiv t
    ((restrictToScheme T).obj B) ⊤) z

/-- The direct presheaf construction agrees with restriction of the represented
module followed by the specified chart-composition comparison. -/
theorem chartSectionRestriction_eq_represented {X : AlgebraicSpace S} (M : X.Modules)
    {V W : smallEtaleSite X} (h : W ⟶ V) (x : chartSectionModule M V) :
    chartSectionRestriction M h x =
      (((restrictToScheme W.left).map
        ((RestrictToScheme.chartRestrictionIso h).hom.app M)).val.app (op ⊤)).hom
          (representedSectionRestriction h.left
            ((@restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) x) := by
  sorry

/-- Pure tensors respect equality transport of the two module objects. -/
theorem restrictionTensorTransport_tmul {R : CommRingCat.{u}}
    {P Q P' Q' : ModuleCat R} (e : P = P') (d : Q = Q') (p : P) (q : Q) :
    TensorProduct.tmul R ((eqToHom e) p) ((eqToHom d) q) =
      (eqToHom (congrArg₂ (fun (A B : ModuleCat R) ↦ A ⊗ B) e d) :
        (P ⊗ Q : ModuleCat R) ⟶ (P' ⊗ Q' : ModuleCat R))
        (TensorProduct.tmul R p q) := by
  cases e
  cases d
  rfl

/-- The tensor of two linear maps with the same coefficient change, as a
bilinear map into restriction of scalars of the target tensor. -/
def restrictionTensorBilinear {R T : CommRingCat.{u}} (σ : R ⟶ T)
    {P Q : ModuleCat R} {P' Q' : ModuleCat T}
    (a : P ⟶ (ModuleCat.restrictScalars σ.hom).obj P')
    (b : Q ⟶ (ModuleCat.restrictScalars σ.hom).obj Q') :
    P →ₗ[R] Q →ₗ[R] (ModuleCat.restrictScalars σ.hom).obj (P' ⊗ Q') where
  toFun p :=
    { toFun := fun q ↦ TensorProduct.tmul T (a p) (b q)
      map_add' := fun q q' ↦ by
        rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun r q ↦ by
        rw [map_smul]
        exact TensorProduct.tmul_smul (R := T) (σ.hom r) (a p) (b q) }
  map_add' p p' := by
    ext q
    change TensorProduct.tmul T (a (p + p')) (b q) = _
    rw [map_add, TensorProduct.add_tmul]
    rfl
  map_smul' r p := by
    ext q
    change TensorProduct.tmul T (a (r • p)) (b q) = _
    rw [map_smul]
    exact (TensorProduct.smul_tmul' (R := T) (σ.hom r) (a p) (b q)).symm

end ChartSections

end AlgebraicGeometry.AlgebraicSpace.Modules
