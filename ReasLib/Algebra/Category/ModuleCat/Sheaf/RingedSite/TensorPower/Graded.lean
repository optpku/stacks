module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.TensorPower.Monoid
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The graded tensor algebra on a ringed site

The tensor-power sheaves, concatenation morphisms, and degree-zero section assemble into an
`ℕ`-graded algebra sheaf.  This is the sectionwise presentation used by local-section APIs;
`TensorPower.Monoid` owns the canonical Mathlib `Mon (GradedObject ...)` presentation.  The
construction is topology-independent and does not install any local monoidal or module instances.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.TensorPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (𝒪 : Sheaf J CommRingCat.{max u v})

/-- The degree-zero unit as a local section of the zeroth tensor-power sheaf. -/
@[stacks 01CF "degree-zero section of the graded tensor algebra"]
noncomputable def oneSection
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) :
    (sheaf 𝒪 F 0).val.obj U :=
  ((one 𝒪 F).val.app U).hom (1 : 𝒪.obj.obj U)

/-- The product of homogeneous tensor-power sections. -/
@[stacks 01CF "homogeneous tensor-power section multiplication"]
noncomputable def mulSection
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (x : (sheaf 𝒪 F n).val.obj U) (y : (sheaf 𝒪 F m).val.obj U) :
    (sheaf 𝒪 F (n + m)).val.obj U :=
  ((mul 𝒪 F n m).val.app U).hom (tensorSection 𝒪 U x y)

/-- Tensor-power multiplication on sections is additive in the right argument. -/
@[stacks 01CF "additivity of homogeneous tensor multiplication"]
theorem mulSection_add_right
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (x : (sheaf 𝒪 F n).val.obj U)
    (y y' : (sheaf 𝒪 F m).val.obj U) :
    mulSection 𝒪 F U n m x (y + y') =
      mulSection 𝒪 F U n m x y + mulSection 𝒪 F U n m x y' := by
  unfold mulSection
  rw [tensorSection_add_right, map_add]

/-- Tensor-power multiplication on sections is linear in the right argument. -/
@[stacks 01CF "linearity of homogeneous tensor multiplication"]
theorem mulSection_smul_right
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (x : (sheaf 𝒪 F n).val.obj U) (r : 𝒪.obj.obj U)
    (y : (sheaf 𝒪 F m).val.obj U) :
    mulSection 𝒪 F U n m x (r • y) =
      (RingHom.id (𝒪.obj.obj U)) r • mulSection 𝒪 F U n m x y := by
  unfold mulSection
  rw [tensorSection_smul_right, map_smul]

/-- Right-linear multiplication by a fixed homogeneous tensor-power section. -/
@[stacks 01CF "right-linear homogeneous tensor multiplication"]
noncomputable def mulSectionRight
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (x : (sheaf 𝒪 F n).val.obj U) :
    (sheaf 𝒪 F m).val.obj U →ₗ[𝒪.obj.obj U]
      (sheaf 𝒪 F (n + m)).val.obj U where
  toFun := mulSection 𝒪 F U n m x
  map_add' := mulSection_add_right 𝒪 F U n m x
  map_smul' := mulSection_smul_right 𝒪 F U n m x

/-- Right-linear tensor-power multiplication is additive in its fixed left argument. -/
@[stacks 01CF "left additivity of homogeneous tensor multiplication"]
theorem mulSectionRight_add
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (x x' : (sheaf 𝒪 F n).val.obj U) :
    mulSectionRight 𝒪 F U n m (x + x') =
      mulSectionRight 𝒪 F U n m x + mulSectionRight 𝒪 F U n m x' := by
  apply LinearMap.ext
  intro y
  change ((mul 𝒪 F n m).val.app U).hom
      ((tensorSectionLinear 𝒪 (sheaf 𝒪 F n) (sheaf 𝒪 F m) U) (x + x') y) = _
  rw [map_add, LinearMap.add_apply, map_add]
  rfl

/-- Right-linear tensor-power multiplication is linear in its fixed left argument. -/
@[stacks 01CF "left linearity of homogeneous tensor multiplication"]
theorem mulSectionRight_smul
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (r : 𝒪.obj.obj U) (x : (sheaf 𝒪 F n).val.obj U) :
    mulSectionRight 𝒪 F U n m (r • x) =
      r • mulSectionRight 𝒪 F U n m x := by
  apply LinearMap.ext
  intro y
  change ((mul 𝒪 F n m).val.app U).hom
      ((tensorSectionLinear 𝒪 (sheaf 𝒪 F n) (sheaf 𝒪 F m) U) (r • x) y) = _
  rw [map_smul, LinearMap.smul_apply, map_smul]
  rfl

/-- The bilinear multiplication on local sections of homogeneous tensor powers. -/
@[stacks 01CF "bilinear homogeneous tensor multiplication"]
noncomputable def mulSectionLinear
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ) :
    (sheaf 𝒪 F n).val.obj U →ₗ[𝒪.obj.obj U]
      (sheaf 𝒪 F m).val.obj U →ₗ[𝒪.obj.obj U]
        (sheaf 𝒪 F (n + m)).val.obj U where
  toFun := mulSectionRight 𝒪 F U n m
  map_add' := mulSectionRight_add 𝒪 F U n m
  map_smul' := mulSectionRight_smul 𝒪 F U n m

/-- The degree-zero tensor-power section commutes with restriction maps. -/
@[stacks 01CF "restriction of the graded tensor unit section"]
theorem oneSection_map
    (F : ringedSiteModuleCategory J 𝒪) {U V : Cᵒᵖ} (i : U ⟶ V) :
    ((sheaf 𝒪 F 0).val.map i).hom (oneSection 𝒪 F U) = oneSection 𝒪 F V := by
  have h := PresheafOfModules.naturality_apply (one 𝒪 F).val i (1 : 𝒪.obj.obj U)
  change ((one 𝒪 F).val.app V).hom ((𝒪.obj.map i).hom (1 : 𝒪.obj.obj U)) =
    ((sheaf 𝒪 F 0).val.map i).hom
      (((one 𝒪 F).val.app U).hom (1 : 𝒪.obj.obj U)) at h
  rw [map_one] at h
  exact h.symm

/-- Homogeneous tensor-power multiplication commutes with restriction maps. -/
@[stacks 01CF "restriction of homogeneous tensor multiplication"]
theorem mulSection_map
    (F : ringedSiteModuleCategory J 𝒪) {U V : Cᵒᵖ} (i : U ⟶ V)
    (n m : ℕ) (x : (sheaf 𝒪 F n).val.obj U)
    (y : (sheaf 𝒪 F m).val.obj U) :
    ((sheaf 𝒪 F (n + m)).val.map i).hom (mulSection 𝒪 F U n m x y) =
      mulSection 𝒪 F V n m (((sheaf 𝒪 F n).val.map i).hom x)
        (((sheaf 𝒪 F m).val.map i).hom y) := by
  unfold mulSection
  rw [← PresheafOfModules.naturality_apply, tensorSection_map]

/-- Homogeneous tensor-power multiplication is associative on local sections. -/
@[stacks 01CF "sectionwise associativity of tensor multiplication"]
theorem mulSection_assoc
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (i j k : ℕ)
    (a : (sheaf 𝒪 F i).val.obj U) (b : (sheaf 𝒪 F j).val.obj U)
    (c : (sheaf 𝒪 F k).val.obj U) :
    HEq (mulSection 𝒪 F U (i + j) k (mulSection 𝒪 F U i j a b) c)
      (mulSection 𝒪 F U i (j + k) a (mulSection 𝒪 F U j k b c)) := by
  have h := congrArg
    (fun f ↦ (f.val.app U).hom (tensorSection 𝒪 U (tensorSection 𝒪 U a b) c))
    (mul_assoc 𝒪 F i j k)
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply, ← id_tensorHom, ← tensorHom_id] at h
  rw [tensorSection_assoc, tensorSection_naturality, tensorSection_naturality] at h
  simp only [SheafOfModules.id_val, PresheafOfModules.id_app,
    ModuleCat.hom_id, LinearMap.id_apply] at h
  have hcast {G H : ringedSiteModuleCategory J 𝒪} (e : G = H)
      (x : G.val.obj U) : HEq (((eqToHom e).val.app U).hom x) x := by
    cases e
    rfl
  exact (hcast (congrArg (sheaf 𝒪 F) (Nat.add_assoc i j k))
    (mulSection 𝒪 F U (i + j) k (mulSection 𝒪 F U i j a b) c)).symm.trans
      (heq_of_eq h.symm)

/-- The degree-zero tensor-power section is a left unit. -/
@[stacks 01CF "sectionwise left unit law"]
theorem oneSection_mul
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n : ℕ)
    (a : (sheaf 𝒪 F n).val.obj U) :
    HEq (mulSection 𝒪 F U 0 n (oneSection 𝒪 F U) a) a := by
  let e := unitIsoTensorUnit (J := J) (𝒪 := 𝒪)
  have h := congrArg
    (fun f ↦ (f.val.app U).hom
      (tensorSection 𝒪 U (e.hom.val.app U (1 : 𝒪.obj.obj U)) a))
    (one_mul 𝒪 F n)
  change (λ_ (sheaf 𝒪 F n)).hom.val.app U
      (tensorSection 𝒪 U (e.hom.val.app U (1 : 𝒪.obj.obj U)) a) =
    (eqToHom (congrArg (sheaf 𝒪 F) (Nat.zero_add n))).val.app U
      ((mul 𝒪 F 0 n).val.app U
        (((one 𝒪 F ▷ sheaf 𝒪 F n).val.app U)
          (((e.inv ▷ sheaf 𝒪 F n).val.app U)
            (tensorSection 𝒪 U (e.hom.val.app U (1 : 𝒪.obj.obj U)) a)))) at h
  simp only [← tensorHom_id, ← id_tensorHom] at h
  have he : e.inv.val.app U (e.hom.val.app U (1 : 𝒪.obj.obj U)) =
      (1 : 𝒪.obj.obj U) := congrArg (fun q ↦ q.val.app U (1 : 𝒪.obj.obj U)) e.hom_inv_id
  rw [tensorSection_naturality, he, tensorSection_naturality,
    tensorSection_leftUnitor] at h
  simp only [map_smul, LinearMap.smul_apply, one_smul] at h
  have hcast {G H : ringedSiteModuleCategory J 𝒪} (e' : G = H)
      (x : G.val.obj U) : HEq (((eqToHom e').val.app U).hom x) x := by
    cases e'
    rfl
  exact (hcast (congrArg (sheaf 𝒪 F) (Nat.zero_add n))
    (mulSection 𝒪 F U 0 n (oneSection 𝒪 F U) a)).symm.trans (heq_of_eq h.symm)

/-- The degree-zero tensor-power section is a right unit. -/
@[stacks 01CF "sectionwise right unit law"]
theorem mulSection_one
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n : ℕ)
    (a : (sheaf 𝒪 F n).val.obj U) :
    HEq (mulSection 𝒪 F U n 0 a (oneSection 𝒪 F U)) a := by
  let e := unitIsoTensorUnit (J := J) (𝒪 := 𝒪)
  have h := congrArg
    (fun f ↦ (f.val.app U).hom
      (tensorSection 𝒪 U a (e.hom.val.app U (1 : 𝒪.obj.obj U))))
    (mul_one 𝒪 F n)
  change (ρ_ (sheaf 𝒪 F n)).hom.val.app U
      (tensorSection 𝒪 U a (e.hom.val.app U (1 : 𝒪.obj.obj U))) =
    (eqToHom (congrArg (sheaf 𝒪 F) (Nat.add_zero n))).val.app U
      ((mul 𝒪 F n 0).val.app U
        (((sheaf 𝒪 F n ◁ one 𝒪 F).val.app U)
          (((sheaf 𝒪 F n ◁ e.inv).val.app U)
            (tensorSection 𝒪 U a (e.hom.val.app U (1 : 𝒪.obj.obj U)))))) at h
  simp only [← tensorHom_id, ← id_tensorHom] at h
  have he : e.inv.val.app U (e.hom.val.app U (1 : 𝒪.obj.obj U)) =
      (1 : 𝒪.obj.obj U) := congrArg (fun q ↦ q.val.app U (1 : 𝒪.obj.obj U)) e.hom_inv_id
  rw [tensorSection_naturality, he, tensorSection_naturality,
    tensorSection_rightUnitor] at h
  simp only [map_smul, one_smul] at h
  have hcast {G H : ringedSiteModuleCategory J 𝒪} (e' : G = H)
      (x : G.val.obj U) : HEq (((eqToHom e').val.app U).hom x) x := by
    cases e'
    rfl
  exact (hcast (congrArg (sheaf 𝒪 F) (Nat.add_zero n))
    (mulSection 𝒪 F U n 0 a (oneSection 𝒪 F U))).symm.trans (heq_of_eq h.symm)

/-- The tensor powers of `F` form their canonical naturally graded tensor algebra sheaf. -/
@[stacks 01CF "graded tensor algebra on a ringed site"]
noncomputable def graded
    (F : ringedSiteModuleCategory J 𝒪) : GradedAlgebraSheaf 𝒪 ℕ where
  obj := sheaf 𝒪 F
  one := oneSection 𝒪 F
  mul := mulSectionLinear 𝒪 F
  map_one := oneSection_map 𝒪 F
  map_mul := mulSection_map 𝒪 F
  mul_assoc := mulSection_assoc 𝒪 F
  one_mul := oneSection_mul 𝒪 F
  mul_one := mulSection_one 𝒪 F

/-- The degree-`n` object of the graded tensor algebra is the degree-`n` tensor-power sheaf. -/
@[simp, stacks 01CF "graded tensor algebra component"]
theorem graded_obj
    (F : ringedSiteModuleCategory J 𝒪) (n : ℕ) :
    (graded 𝒪 F).obj n = sheaf 𝒪 F n := rfl

/-- The Mathlib monoid-object and sectionwise presentations have the same underlying graded
module sheaf. -/
@[stacks 01CF "comparison of graded tensor-algebra presentations"]
theorem mon_X_eq_graded
    (F : ringedSiteModuleCategory J 𝒪) :
    (mon 𝒪 F).X = (graded 𝒪 F).toGradedObject := rfl

end SheafOfModules.RingedSite.TensorPower
