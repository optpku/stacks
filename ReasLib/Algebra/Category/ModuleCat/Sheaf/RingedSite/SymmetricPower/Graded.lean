module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Properties
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The graded symmetric algebra on a ringed site

The degreewise symmetric-power sheaves, their fixed-degree multiplication morphisms, and the
degree-zero unit assemble into a naturally graded algebra sheaf.  Its multiplication is ordinarily
commutative; unlike exterior multiplication, it does not obey a Koszul sign rule in general.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.SymmetricPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (𝒪 : Sheaf J CommRingCat.{max u v})

/-- The degree-zero unit as a local section of `sheaf 𝒪 F 0`. -/
noncomputable def oneSection
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) :
    (sheaf 𝒪 F 0).val.obj U :=
  ((one 𝒪 F).val.app U).hom (1 : 𝒪.obj.obj U)

/-- The local product of homogeneous symmetric-power sections, induced by the canonical tensor
section and fixed-degree multiplication morphism. -/
noncomputable def mulSection
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (x : (sheaf 𝒪 F n).val.obj U) (y : (sheaf 𝒪 F m).val.obj U) :
    (sheaf 𝒪 F (n + m)).val.obj U :=
  ((mul 𝒪 F n m).val.app U).hom (tensorSection 𝒪 U x y)

/-- Symmetric multiplication on local sections is additive in the right argument. -/
theorem mulSection_add_right
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (x : (sheaf 𝒪 F n).val.obj U)
    (y y' : (sheaf 𝒪 F m).val.obj U) :
    mulSection 𝒪 F U n m x (y + y') =
      mulSection 𝒪 F U n m x y + mulSection 𝒪 F U n m x y' := by
  unfold mulSection
  rw [tensorSection_add_right, map_add]

/-- Symmetric multiplication on local sections is linear in the right argument. -/
theorem mulSection_smul_right
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (x : (sheaf 𝒪 F n).val.obj U) (r : 𝒪.obj.obj U)
    (y : (sheaf 𝒪 F m).val.obj U) :
    mulSection 𝒪 F U n m x (r • y) =
      (RingHom.id (𝒪.obj.obj U)) r • mulSection 𝒪 F U n m x y := by
  unfold mulSection
  rw [tensorSection_smul_right, map_smul]

/-- Right-linear multiplication by a fixed homogeneous symmetric-power section. -/
noncomputable def mulSectionRight
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (x : (sheaf 𝒪 F n).val.obj U) :
    (sheaf 𝒪 F m).val.obj U →ₗ[𝒪.obj.obj U]
      (sheaf 𝒪 F (n + m)).val.obj U where
  toFun := mulSection 𝒪 F U n m x
  map_add' := mulSection_add_right 𝒪 F U n m x
  map_smul' := mulSection_smul_right 𝒪 F U n m x

/-- Right-linear symmetric multiplication is additive in its fixed left argument. -/
theorem mulSectionRight_add
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (x x' : (sheaf 𝒪 F n).val.obj U) :
    mulSectionRight 𝒪 F U n m (x + x') =
      mulSectionRight 𝒪 F U n m x + mulSectionRight 𝒪 F U n m x' := by
  apply LinearMap.ext
  intro y
  change ((mul 𝒪 F n m).val.app U).hom
      ((tensorSectionLinear 𝒪 _ _ U) (x + x') y) = _
  rw [map_add, LinearMap.add_apply, map_add]
  rfl

/-- Right-linear symmetric multiplication is linear in its fixed left argument. -/
theorem mulSectionRight_smul
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (r : 𝒪.obj.obj U) (x : (sheaf 𝒪 F n).val.obj U) :
    mulSectionRight 𝒪 F U n m (r • x) =
      r • mulSectionRight 𝒪 F U n m x := by
  apply LinearMap.ext
  intro y
  change ((mul 𝒪 F n m).val.app U).hom
      ((tensorSectionLinear 𝒪 _ _ U) (r • x) y) = _
  rw [map_smul, LinearMap.smul_apply, map_smul]
  rfl

/-- The bilinear multiplication on local sections of two homogeneous symmetric powers. -/
noncomputable def mulSectionLinear
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ) :
    (sheaf 𝒪 F n).val.obj U →ₗ[𝒪.obj.obj U]
      (sheaf 𝒪 F m).val.obj U →ₗ[𝒪.obj.obj U]
        (sheaf 𝒪 F (n + m)).val.obj U where
  toFun := mulSectionRight 𝒪 F U n m
  map_add' := mulSectionRight_add 𝒪 F U n m
  map_smul' := mulSectionRight_smul 𝒪 F U n m

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero symmetric unit section commutes with restriction maps. -/
theorem oneSection_map
    (F : ringedSiteModuleCategory J 𝒪) {U V : Cᵒᵖ} (i : U ⟶ V) :
    ((sheaf 𝒪 F 0).val.map i).hom (oneSection 𝒪 F U) =
      oneSection 𝒪 F V := by
  have h := PresheafOfModules.naturality_apply (one 𝒪 F).val i (1 : 𝒪.obj.obj U)
  change ((one 𝒪 F).val.app V).hom ((𝒪.obj.map i).hom (1 : 𝒪.obj.obj U)) =
    ((sheaf 𝒪 F 0).val.map i).hom
      (((one 𝒪 F).val.app U).hom (1 : 𝒪.obj.obj U)) at h
  rw [map_one] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Homogeneous symmetric multiplication commutes with restriction maps. -/
theorem mulSection_map
    (F : ringedSiteModuleCategory J 𝒪) {U V : Cᵒᵖ} (i : U ⟶ V)
    (n m : ℕ) (x : (sheaf 𝒪 F n).val.obj U)
    (y : (sheaf 𝒪 F m).val.obj U) :
    ((sheaf 𝒪 F (n + m)).val.map i).hom (mulSection 𝒪 F U n m x y) =
      mulSection 𝒪 F V n m
        (((sheaf 𝒪 F n).val.map i).hom x)
        (((sheaf 𝒪 F m).val.map i).hom y) := by
  unfold mulSection
  rw [← PresheafOfModules.naturality_apply, tensorSection_map]

/-- Degree transport of a local section changes only its type. -/
private theorem section_eqToHom_heq {G H : ringedSiteModuleCategory J 𝒪}
    (e : G = H) (U : Cᵒᵖ) (x : G.val.obj U) :
    HEq (((eqToHom e).val.app U).hom x) x := by
  cases e
  rfl

/-- Homogeneous symmetric multiplication is associative on local sections. -/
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
  exact (section_eqToHom_heq 𝒪
    (congrArg (sheaf 𝒪 F) (Nat.add_assoc i j k)) U
    (mulSection 𝒪 F U (i + j) k (mulSection 𝒪 F U i j a b) c)).symm.trans
      (heq_of_eq h.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero symmetric section is a left unit. -/
theorem oneSection_mul
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n : ℕ)
    (a : (sheaf 𝒪 F n).val.obj U) :
    HEq (mulSection 𝒪 F U 0 n (oneSection 𝒪 F U) a) a := by
  let e := unitIsoTensorUnit (J := J) (𝒪 := 𝒪)
  have hu : e.inv.val.app U (e.hom.val.app U (1 : 𝒪.obj.obj U)) =
      (1 : 𝒪.obj.obj U) := by
    have h := congrArg (fun f ↦ (f.val.app U).hom (1 : 𝒪.obj.obj U)) e.hom_inv_id
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      ModuleCat.hom_comp, LinearMap.comp_apply, SheafOfModules.id_val,
      PresheafOfModules.id_app, ModuleCat.hom_id, LinearMap.id_apply] using h
  have h := congrArg
    (fun f ↦ f.val.app U (tensorSection 𝒪 U
      (e.hom.val.app U (1 : 𝒪.obj.obj U)) a)) (one_mul 𝒪 F n)
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply, ← tensorHom_id] at h
  rw [tensorSection_leftUnitor, tensorSection_naturality] at h
  simp only [SheafOfModules.id_val, PresheafOfModules.id_app,
    ModuleCat.hom_id, LinearMap.id_apply] at h
  rw [hu, tensorSection_naturality] at h
  simp only [SheafOfModules.id_val, PresheafOfModules.id_app,
    ModuleCat.hom_id, LinearMap.id_apply, one_smul] at h
  exact (section_eqToHom_heq 𝒪 (congrArg (sheaf 𝒪 F) (Nat.zero_add n)) U
    (mulSection 𝒪 F U 0 n (oneSection 𝒪 F U) a)).symm.trans (heq_of_eq h.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero symmetric section is a right unit. -/
theorem mulSection_one
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n : ℕ)
    (a : (sheaf 𝒪 F n).val.obj U) :
    HEq (mulSection 𝒪 F U n 0 a (oneSection 𝒪 F U)) a := by
  let e := unitIsoTensorUnit (J := J) (𝒪 := 𝒪)
  have hu : e.inv.val.app U (e.hom.val.app U (1 : 𝒪.obj.obj U)) =
      (1 : 𝒪.obj.obj U) := by
    have h := congrArg (fun f ↦ (f.val.app U).hom (1 : 𝒪.obj.obj U)) e.hom_inv_id
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      ModuleCat.hom_comp, LinearMap.comp_apply, SheafOfModules.id_val,
      PresheafOfModules.id_app, ModuleCat.hom_id, LinearMap.id_apply] using h
  have h := congrArg
    (fun f ↦ f.val.app U (tensorSection 𝒪 U a
      (e.hom.val.app U (1 : 𝒪.obj.obj U)))) (mul_one 𝒪 F n)
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply, ← id_tensorHom] at h
  rw [tensorSection_rightUnitor, tensorSection_naturality] at h
  simp only [SheafOfModules.id_val, PresheafOfModules.id_app,
    ModuleCat.hom_id, LinearMap.id_apply] at h
  rw [hu, tensorSection_naturality] at h
  simp only [SheafOfModules.id_val, PresheafOfModules.id_app,
    ModuleCat.hom_id, LinearMap.id_apply, one_smul] at h
  exact (section_eqToHom_heq 𝒪 (congrArg (sheaf 𝒪 F) (Nat.add_zero n)) U
    (mulSection 𝒪 F U n 0 a (oneSection 𝒪 F U))).symm.trans (heq_of_eq h.symm)

/-- The symmetric powers of `F`, with their canonical unit and multiplication, form a naturally
graded algebra sheaf. -/
@[stacks 01CF "graded symmetric algebra on a ringed site"]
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

/-- The degree-`n` object of the graded symmetric algebra is the degree-`n` symmetric-power
sheaf. -/
@[simp]
theorem graded_obj
    (F : ringedSiteModuleCategory J 𝒪) (n : ℕ) :
    (graded 𝒪 F).obj n = sheaf 𝒪 F n := rfl

/-- The unit projection of the graded symmetric algebra is its canonical degree-zero section. -/
@[simp]
theorem graded_one
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) :
    (graded 𝒪 F).one U = oneSection 𝒪 F U := rfl

/-- The multiplication projection of the graded symmetric algebra is fixed-degree symmetric
multiplication on local sections. -/
@[simp]
theorem graded_mul
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (a : (sheaf 𝒪 F n).val.obj U) (b : (sheaf 𝒪 F m).val.obj U) :
    (graded 𝒪 F).mul U n m a b = mulSection 𝒪 F U n m a b := rfl

/-- Homogeneous symmetric multiplication is ordinarily commutative. -/
theorem mulSection_comm
    (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (n m : ℕ)
    (a : (sheaf 𝒪 F n).val.obj U) (b : (sheaf 𝒪 F m).val.obj U) :
    HEq (mulSection 𝒪 F U n m a b)
      (mulSection 𝒪 F U m n b a) := by
  have h := congrArg (fun f ↦ f.val.app U (tensorSection 𝒪 U a b))
    (mul_braiding 𝒪 F n m)
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [tensorSection_braiding] at h
  exact (section_eqToHom_heq 𝒪 (congrArg (sheaf 𝒪 F) (Nat.add_comm n m)) U
    (mulSection 𝒪 F U n m a b)).symm.trans (heq_of_eq h.symm)

/-- The graded symmetric algebra is ordinarily commutative. -/
@[stacks 01CF "commutativity of the symmetric algebra"]
theorem graded_isCommutative
    (F : ringedSiteModuleCategory J 𝒪) :
    (graded 𝒪 F).IsCommutative :=
  ⟨mulSection_comm 𝒪 F⟩

/-! ### Quasi-coherence

The quasi-coherence statement is kept explicit here because the local-over hypotheses used by
the sheafification proof are part of the theorem's actual interface.  In particular, this avoids
turning a site-dependent fact into an unconditional global instance.
-/

theorem isQuasicoherent_degree
    (F : ringedSiteModuleCategory J 𝒪) (n : ℕ)
    (hF : F.IsQuasicoherent)
    [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}] :
    (sheaf 𝒪 F n).IsQuasicoherent := by
  letI : F.IsQuasicoherent := hF
  exact SymmetricPower.isQuasicoherent F n

theorem graded_isQuasicoherent
    (F : ringedSiteModuleCategory J 𝒪)
    (hF : F.IsQuasicoherent)
    [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{max u v}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{max u v}] :
    (graded 𝒪 F).IsQuasicoherent := by
  intro n
  rw [graded_obj]
  exact isQuasicoherent_degree 𝒪 F n hF

/-! ### Scalar extension of homogeneous sections

The forward comparison is defined on every arrow of the site, before imposing any
quasi-coherence hypothesis.  Invertibility is a separate affine-geometric assertion.
-/

section SectionBaseChange

set_option backward.isDefEq.respectTransparency false

/-- The coefficient algebra specified by the actual structure-sheaf restriction. -/
abbrev sectionRestrictionAlgebra {U V : Cᵒᵖ} (i : U ⟶ V) :
    Algebra (𝒪.obj.obj U) (𝒪.obj.obj V) :=
  (𝒪.obj.map i).hom.toAlgebra

/-- Restriction of an actual homogeneous section, with its target module explicit. -/
def sectionRestriction (F : ringedSiteModuleCategory J 𝒪)
    {U V : Cᵒᵖ} (i : U ⟶ V) (n : ℕ)
    (x : (sheaf 𝒪 F n).val.obj U) : (sheaf 𝒪 F n).val.obj V :=
  ((sheaf 𝒪 F n).val.map i).hom x

/-- The canonical degreewise tensor comparison, obtained by transposing restriction.
On a pure tensor it is `r ⊗ x ↦ r • x|V`. -/
def sectionBaseChange (F : ringedSiteModuleCategory J 𝒪)
    {U V : Cᵒᵖ} (i : U ⟶ V) (n : ℕ) :
    letI := sectionRestrictionAlgebra 𝒪 i
    (𝒪.obj.obj V) ⊗[𝒪.obj.obj U] ((sheaf 𝒪 F n).val.obj U) →ₗ[𝒪.obj.obj V]
      (sheaf 𝒪 F n).val.obj V := by
  letI := sectionRestrictionAlgebra 𝒪 i
  letI : Module (𝒪.obj.obj U) ((sheaf 𝒪 F n).val.obj V) :=
    Module.compHom _ (𝒪.obj.map i).hom
  letI : IsScalarTower (𝒪.obj.obj U) (𝒪.obj.obj V)
      ((sheaf 𝒪 F n).val.obj V) := IsScalarTower.of_compHom _ _ _
  exact (((sheaf 𝒪 F n).val.map i).hom).liftBaseChange _

@[simp]
theorem sectionBaseChange_tmul (F : ringedSiteModuleCategory J 𝒪)
    {U V : Cᵒᵖ} (i : U ⟶ V) (n : ℕ) (r : 𝒪.obj.obj V)
    (x : (sheaf 𝒪 F n).val.obj U) :
    letI := sectionRestrictionAlgebra 𝒪 i
    sectionBaseChange 𝒪 F i n (r ⊗ₜ x) =
      r • sectionRestriction 𝒪 F i n x := rfl

/-- The base-changed degree-zero unit is the actual symmetric unit. -/
@[simp]
theorem sectionBaseChange_one (F : ringedSiteModuleCategory J 𝒪)
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    letI := sectionRestrictionAlgebra 𝒪 i
    sectionBaseChange 𝒪 F i 0 (1 ⊗ₜ oneSection 𝒪 F U) = oneSection 𝒪 F V := by
  letI := sectionRestrictionAlgebra 𝒪 i
  simp only [sectionBaseChange_tmul, sectionRestriction, oneSection_map, one_smul]

/-- The tensor comparison preserves homogeneous multiplication on pure tensors.
Bilinearity then determines the compatibility on all tensor sections. -/
theorem sectionBaseChange_mul_tmul (F : ringedSiteModuleCategory J 𝒪)
    {U V : Cᵒᵖ} (i : U ⟶ V) (n m : ℕ) (r s : 𝒪.obj.obj V)
    (x : (sheaf 𝒪 F n).val.obj U) (y : (sheaf 𝒪 F m).val.obj U) :
    letI := sectionRestrictionAlgebra 𝒪 i
    sectionBaseChange 𝒪 F i (n + m)
        ((r * s) ⊗ₜ mulSection 𝒪 F U n m x y) =
      mulSection 𝒪 F V n m
        (sectionBaseChange 𝒪 F i n (r ⊗ₜ x))
        (sectionBaseChange 𝒪 F i m (s ⊗ₜ y)) := by
  letI := sectionRestrictionAlgebra 𝒪 i
  simp only [sectionBaseChange_tmul, sectionRestriction, mulSection_map]
  change (r * s) • _ = mulSectionLinear 𝒪 F V n m (r • _) (s • _)
  rw [LinearMap.map_smul₂, map_smul, smul_smul]
  rfl

/-- The direct comparison agrees with successive restrictions, on the generators of its
tensor source.  No localization representatives or chosen preimages enter this equality. -/
theorem sectionBaseChange_comp_tmul (F : ringedSiteModuleCategory J 𝒪)
    {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) (n : ℕ) (r : 𝒪.obj.obj W)
    (x : (sheaf 𝒪 F n).val.obj U) :
    letI := sectionRestrictionAlgebra 𝒪 i
    letI := sectionRestrictionAlgebra 𝒪 (i ≫ j)
    sectionBaseChange 𝒪 F (i ≫ j) n (r ⊗ₜ x) =
      r • sectionRestriction 𝒪 F j n
        (sectionBaseChange 𝒪 F i n (1 ⊗ₜ x)) := by
  letI := sectionRestrictionAlgebra 𝒪 i
  letI := sectionRestrictionAlgebra 𝒪 (i ≫ j)
  simp only [sectionBaseChange_tmul, one_smul, sectionRestriction]
  congr 1
  exact (sheaf 𝒪 F n).val.map_comp_apply i j x

/-- The unit-coefficient comparison is precisely the original restriction map. -/
@[simp]
theorem sectionBaseChange_one_tmul (F : ringedSiteModuleCategory J 𝒪)
    {U V : Cᵒᵖ} (i : U ⟶ V) (n : ℕ) (x : (sheaf 𝒪 F n).val.obj U) :
    letI := sectionRestrictionAlgebra 𝒪 i
    sectionBaseChange 𝒪 F i n (1 ⊗ₜ x) = ((sheaf 𝒪 F n).val.map i).hom x := by
  letI := sectionRestrictionAlgebra 𝒪 i
  rw [sectionBaseChange_tmul, one_smul]
  rfl

/-- Homogeneous multiplication in the scalar-extended modules, obtained from the
universal bilinear map rather than transported through an unspecified equivalence. -/
def sectionBaseChangeMul (F : ringedSiteModuleCategory J 𝒪)
    {U V : Cᵒᵖ} (i : U ⟶ V) (n m : ℕ) :
    letI := sectionRestrictionAlgebra 𝒪 i
    (𝒪.obj.obj V) ⊗[𝒪.obj.obj U] ((sheaf 𝒪 F n).val.obj U) →ₗ[𝒪.obj.obj V]
      (𝒪.obj.obj V) ⊗[𝒪.obj.obj U] ((sheaf 𝒪 F m).val.obj U) →ₗ[𝒪.obj.obj V]
        (𝒪.obj.obj V) ⊗[𝒪.obj.obj U] ((sheaf 𝒪 F (n + m)).val.obj U) := by
  letI := sectionRestrictionAlgebra 𝒪 i
  exact (mulSectionLinear 𝒪 F U n m).baseChange₂

@[simp]
theorem sectionBaseChangeMul_tmul (F : ringedSiteModuleCategory J 𝒪)
    {U V : Cᵒᵖ} (i : U ⟶ V) (n m : ℕ) (r s : 𝒪.obj.obj V)
    (x : (sheaf 𝒪 F n).val.obj U) (y : (sheaf 𝒪 F m).val.obj U) :
    letI := sectionRestrictionAlgebra 𝒪 i
    sectionBaseChangeMul 𝒪 F i n m (r ⊗ₜ x) (s ⊗ₜ y) =
      (r * s) ⊗ₜ mulSection 𝒪 F U n m x y := by
  letI := sectionRestrictionAlgebra 𝒪 i
  exact LinearMap.baseChange₂_tmul (mulSectionLinear 𝒪 F U n m) r s x y

/-- Multiplication compatibility for arbitrary tensor sections, not only their generators. -/
theorem sectionBaseChange_mul (F : ringedSiteModuleCategory J 𝒪)
    {U V : Cᵒᵖ} (i : U ⟶ V) (n m : ℕ) :
    letI := sectionRestrictionAlgebra 𝒪 i
    ∀ (x : (𝒪.obj.obj V) ⊗[𝒪.obj.obj U] ((sheaf 𝒪 F n).val.obj U))
      (y : (𝒪.obj.obj V) ⊗[𝒪.obj.obj U] ((sheaf 𝒪 F m).val.obj U)),
      sectionBaseChange 𝒪 F i (n + m) (sectionBaseChangeMul 𝒪 F i n m x y) =
        mulSection 𝒪 F V n m (sectionBaseChange 𝒪 F i n x)
          (sectionBaseChange 𝒪 F i m y) := by
  letI := sectionRestrictionAlgebra 𝒪 i
  intro x y
  change _ = mulSectionLinear 𝒪 F V n m _ _
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul r a =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul s b =>
          rw [sectionBaseChangeMul_tmul]
          exact sectionBaseChange_mul_tmul 𝒪 F i n m r s a b
      | add y y' hy hy' => simp only [map_add, hy, hy']
  | add x x' hx hx' =>
      simp only [map_add, LinearMap.add_apply, hx, hx']

/-- Restriction of the coefficient factor, viewed over the original coefficient ring. -/
def sectionScalarRestriction {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) :
    letI := sectionRestrictionAlgebra 𝒪 i
    letI := sectionRestrictionAlgebra 𝒪 (i ≫ j)
    (𝒪.obj.obj V) →ₗ[𝒪.obj.obj U] (𝒪.obj.obj W) := by
  letI := sectionRestrictionAlgebra 𝒪 i
  letI := sectionRestrictionAlgebra 𝒪 (i ≫ j)
  exact
    { toFun := (𝒪.obj.map j).hom
      map_add' := map_add _
      map_smul' := by
        intro r s
        change (𝒪.obj.map j).hom ((𝒪.obj.map i).hom r * s) =
          (𝒪.obj.map (i ≫ j)).hom r * (𝒪.obj.map j).hom s
        rw [map_mul, Functor.map_comp]
        rfl }

/-- The actual map on tensor sources for three nested restrictions: it restricts
the coefficient and leaves the original homogeneous section in place. -/
def sectionBaseChangeSourceRestriction (F : ringedSiteModuleCategory J 𝒪)
    {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) (n : ℕ) :
    letI := sectionRestrictionAlgebra 𝒪 i
    letI := sectionRestrictionAlgebra 𝒪 (i ≫ j)
    (𝒪.obj.obj V) ⊗[𝒪.obj.obj U] ((sheaf 𝒪 F n).val.obj U) →ₗ[𝒪.obj.obj U]
      (𝒪.obj.obj W) ⊗[𝒪.obj.obj U] ((sheaf 𝒪 F n).val.obj U) := by
  letI := sectionRestrictionAlgebra 𝒪 i
  letI := sectionRestrictionAlgebra 𝒪 (i ≫ j)
  exact TensorProduct.map (sectionScalarRestriction 𝒪 i j) LinearMap.id

@[simp]
theorem sectionBaseChangeSourceRestriction_tmul (F : ringedSiteModuleCategory J 𝒪)
    {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) (n : ℕ)
    (r : 𝒪.obj.obj V) (x : (sheaf 𝒪 F n).val.obj U) :
    letI := sectionRestrictionAlgebra 𝒪 i
    letI := sectionRestrictionAlgebra 𝒪 (i ≫ j)
    sectionBaseChangeSourceRestriction 𝒪 F i j n (r ⊗ₜ x) =
      (𝒪.obj.map j).hom r ⊗ₜ x := rfl

/-- Naturality of the comparison under further restriction, for every tensor section. -/
theorem sectionBaseChange_restrict (F : ringedSiteModuleCategory J 𝒪)
    {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) (n : ℕ) :
    letI := sectionRestrictionAlgebra 𝒪 i
    letI := sectionRestrictionAlgebra 𝒪 (i ≫ j)
    ∀ x : (𝒪.obj.obj V) ⊗[𝒪.obj.obj U] ((sheaf 𝒪 F n).val.obj U),
      sectionBaseChange 𝒪 F (i ≫ j) n
          (sectionBaseChangeSourceRestriction 𝒪 F i j n x) =
        ((sheaf 𝒪 F n).val.map j).hom (sectionBaseChange 𝒪 F i n x) := by
  letI := sectionRestrictionAlgebra 𝒪 i
  letI := sectionRestrictionAlgebra 𝒪 (i ≫ j)
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r a =>
      rw [sectionBaseChangeSourceRestriction_tmul, sectionBaseChange_tmul,
        sectionBaseChange_tmul]
      change _ = ((sheaf 𝒪 F n).val.map j).hom
        (r • ((sheaf 𝒪 F n).val.map i).hom a)
      rw [map_smulₛₗ]
      congr 1
      exact (sheaf 𝒪 F n).val.map_comp_apply i j a
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Transitivity on all tensor sections, with an arbitrary final coefficient.
This is the scalar-extension associativity diagram written without choosing inverses. -/
theorem sectionBaseChange_comp (F : ringedSiteModuleCategory J 𝒪)
    {U V W : Cᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) (n : ℕ) :
    letI := sectionRestrictionAlgebra 𝒪 i
    letI := sectionRestrictionAlgebra 𝒪 j
    letI := sectionRestrictionAlgebra 𝒪 (i ≫ j)
    ∀ (r : 𝒪.obj.obj W)
      (x : (𝒪.obj.obj V) ⊗[𝒪.obj.obj U] ((sheaf 𝒪 F n).val.obj U)),
      sectionBaseChange 𝒪 F j n (r ⊗ₜ sectionBaseChange 𝒪 F i n x) =
        sectionBaseChange 𝒪 F (i ≫ j) n
          (r • sectionBaseChangeSourceRestriction 𝒪 F i j n x) := by
  letI := sectionRestrictionAlgebra 𝒪 i
  letI := sectionRestrictionAlgebra 𝒪 j
  letI := sectionRestrictionAlgebra 𝒪 (i ≫ j)
  intro r x
  rw [sectionBaseChange_tmul, map_smul, sectionBaseChange_restrict]
  rfl

end SectionBaseChange

set_option backward.isDefEq.respectTransparency false in
/-- Degree one sends a local section to its one-input pure symmetric tensor. -/
theorem degreeOneIso_hom_app (F : ringedSiteModuleCategory J 𝒪) (U : Cᵒᵖ) (x : F.val.obj U) :
    (degreeOneIso 𝒪 F).hom.val.app U x =
      (moduleSheafificationUnitToVal 𝒪
        (presheaf 𝒪 F 1)).app U
          (ModuleCat.symmetricPower.mk (R := 𝒪.obj.obj U)
            (fun _ : SymmetricPower.UFin 1 => x)) := by
  have hη : moduleSheafificationUnitToVal 𝒪 F.val =
      (moduleSheafificationValIso 𝒪 F).inv.val := by
    let e := moduleSheafificationValIso 𝒪 F
    have h : (moduleSheafificationHomEquiv 𝒪 F.val F) e.hom = 𝟙 F.val := by
      change ((moduleSheafificationAdjunction 𝒪).homEquiv _ _
        ((moduleSheafification 𝒪).map (valRestrictionIso 𝒪 F).hom ≫
          (moduleSheafificationCounit 𝒪).app F)) ≫
        (valRestrictionIso 𝒪 F).inv = _
      rw [Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_symm_id]
      simp
    haveI : IsIso e.hom.val :=
      ((SheafOfModules.forget _).mapIso e).isIso_hom
    apply (cancel_mono e.hom.val).1
    change _ = (e.inv ≫ e.hom).val
    rw [e.inv_hom_id]
    exact h
  let d := (PresheafOfModules.SymmetricPower.degreeOneIso 𝒪.obj F.val).hom
  have h := congrArg (fun f => f.app U x)
    ((moduleSheafificationUnit 𝒪).naturality d)
  change (moduleSheafificationUnitToVal 𝒪
      (presheaf 𝒪 F 1)).app U (d.app U x) =
    ((moduleSheafification 𝒪).map d).val.app U
      ((moduleSheafificationUnitToVal 𝒪 F.val).app U x) at h
  change ((moduleSheafification 𝒪).map d).val.app U
    ((moduleSheafificationValIso 𝒪 F).inv.val.app U x) = _
  rw [← hη]
  exact h.symm

end SheafOfModules.RingedSite.SymmetricPower
