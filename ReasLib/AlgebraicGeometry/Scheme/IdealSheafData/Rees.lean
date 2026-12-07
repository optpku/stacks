module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace
public import ReasLib.RingTheory.ReesAlgebra.Grading.Structure
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Rees algebra of a quasi-coherent ideal sheaf on a scheme

The Rees algebra of a quasi-coherent ideal sheaf `I` on a scheme `Y` is the `ℤ`-graded
`𝒪_Y`-algebra with nonnegative pieces `I ^ n` and vanishing negative pieces, with homogeneous
multiplication induced by the ideal-power action.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {Y : Scheme.{u}}

/-- The degree-`n` piece of the Rees algebra of `I`, extended by zero in negative degrees. -/
noncomputable def reesAlgebraObj (I : Y.IdealSheafData) (n : ℤ) : Y.Modules :=
  match n with
  | Int.ofNat k => Scheme.Modules.fromRingedSpaceObj Y (I ^ k).toModule
  | Int.negSucc _ => Scheme.Modules.fromRingedSpaceObj Y (⊥ : Y.IdealSheafData).toModule

/-- Nonnegative Rees-algebra pieces are the corresponding ideal powers. -/
theorem reesAlgebraObj_ofNat (I : Y.IdealSheafData) (n : ℕ) :
    reesAlgebraObj I n = Scheme.Modules.fromRingedSpaceObj Y (I ^ n).toModule :=
  rfl

/-- Negative Rees-algebra pieces are the zero ideal. -/
theorem reesAlgebraObj_negSucc (I : Y.IdealSheafData) (n : ℕ) :
    reesAlgebraObj I (Int.negSucc n) =
      Scheme.Modules.fromRingedSpaceObj Y (⊥ : Y.IdealSheafData).toModule :=
  rfl



/-- The inclusion of an ideal power into the structure module, in the scheme-module
presentation. -/
noncomputable def reesArrow (I : Y.IdealSheafData) (n : ℕ) :
    reesAlgebraObj I n ⟶ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) :=
  Scheme.Modules.fromRingedSpaceMap Y (I ^ n).toSubobject.arrow

/-- On an arbitrary open, the section ideal of the `n`th power is the kernel of
its defining closed-subscheme quotient. This need not be the power of the section ideal
of `I` unless the open is affine. -/
abbrev reesSectionIdeal (I : Y.IdealSheafData) (n : ℕ) (U : (Opens Y)ᵒᵖ) :
    Ideal (Y.sheaf.obj.obj U) :=
  KernelIdeal.sectionIdeal
    (RingedSpace.Hom.commRingSheafPushforwardMap (I ^ n).subschemeι.toShHom) U

/-- The canonical kernel-sections model, with both maps supplied by the existing
categorical-kernel comparison, rather than by a factorization existence statement. -/
noncomputable def reesSectionsKernelEquiv (I : Y.IdealSheafData) (n : ℕ)
    (U : (Opens Y)ᵒᵖ) :
    (reesAlgebraObj I n).val.obj U ≃ₗ[Y.sheaf.obj.obj U] reesSectionIdeal I n U :=
  (KernelIdeal.sectionsIso
    (RingedSpace.Hom.commRingSheafPushforwardMap (I ^ n).subschemeι.toShHom) U).toLinearEquiv

/-- On an affine open, sections of the degree-`n` Rees piece are canonically `I(U)^n`.
No quasi-coherence hypothesis on the module presentation is needed for this comparison:
`IdealSheafData` already encodes the affine localization condition. -/
noncomputable def reesSectionsEquiv (I : Y.IdealSheafData) (n : ℕ) (U : Y.affineOpens) :
    (reesAlgebraObj I n).val.obj (Opposite.op U.1) ≃ₗ[Γ(Y, U)] ↥((I.ideal U) ^ n) := by
  let e := reesSectionsKernelEquiv I n (Opposite.op U.1)
  have h : reesSectionIdeal I n (Opposite.op U.1) = (I.ideal U) ^ n :=
    (I ^ n).ker_subschemeι_app U
  exact
    { toFun := fun a => ⟨(e a).val, h ▸ (e a).property⟩
      invFun := fun a => e.symm ⟨a.val, h.symm ▸ a.property⟩
      left_inv := fun a => by
        change e.symm (e a) = a
        exact e.symm_apply_apply a
      right_inv := fun a => by
        apply Subtype.ext
        change (e (e.symm _)).val = a.val
        rw [e.apply_symm_apply]
      map_add' := fun a b => by
        apply Subtype.ext
        change (e (a + b)).val = (e a).val + (e b).val
        rw [map_add]; rfl
      map_smul' := fun r a => by
        apply Subtype.ext
        exact congrArg (fun x : reesSectionIdeal I n (Opposite.op U.1) => x.val)
          (e.map_smul r a) }

/-- The kernel-sections model reads a section as its original structure-sheaf value. -/
@[simp]
theorem reesSectionsKernelEquiv_coe (I : Y.IdealSheafData) (n : ℕ)
    (U : (Opens Y)ᵒᵖ) (a : (reesAlgebraObj I n).val.obj U) :
    (reesSectionsKernelEquiv I n U a : Y.sheaf.obj.obj U) =
      (reesArrow I n).val.app U a := by
  let π := RingedSpace.Hom.commRingSheafPushforwardMap (I ^ n).subschemeι.toShHom
  let F := SheafOfModules.evaluation Y.ringCatSheaf U
  have h : (KernelIdeal.sectionsIso π U).hom ≫
      ModuleCat.ofHom (Submodule.subtype (reesSectionIdeal I n U)) =
      F.map (KernelIdeal.ι π) := by
    change F.map (kernelSubobjectIso (KernelIdeal.map π)).hom ≫
      (PreservesKernel.iso F (KernelIdeal.map π)).hom ≫
      (ModuleCat.kernelIsoKer (F.map (KernelIdeal.map π))).hom ≫
      ModuleCat.ofHom (F.map (KernelIdeal.map π)).hom.ker.subtype = F.map (KernelIdeal.ι π)
    simp only [ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
    rw [← F.map_comp]
    exact congrArg F.map (kernelSubobject_arrow (KernelIdeal.map π))
  exact ConcreteCategory.congr_hom h a

/-- The affine comparison has the canonical ideal inclusion as its underlying map. -/
@[simp]
theorem reesSectionsEquiv_coe (I : Y.IdealSheafData) (n : ℕ) (U : Y.affineOpens)
    (a : (reesAlgebraObj I n).val.obj (Opposite.op U.1)) :
    (reesSectionsEquiv I n U a : Γ(Y, U)) = (reesArrow I n).val.app _ a :=
  reesSectionsKernelEquiv_coe I n _ a

/-- The kernel-sections comparison commutes with restriction on arbitrary opens. -/
theorem reesSectionsKernelEquiv_map (I : Y.IdealSheafData) (n : ℕ)
    {U V : (Opens Y)ᵒᵖ} (f : U ⟶ V) (a : (reesAlgebraObj I n).val.obj U) :
    (reesSectionsKernelEquiv I n V (((reesAlgebraObj I n).val.map f).hom a)).val =
      Y.presheaf.map f (reesSectionsKernelEquiv I n U a).val := by
  simp only [reesSectionsKernelEquiv_coe]
  exact PresheafOfModules.naturality_apply (reesArrow I n).val f a

/-- The affine section identification commutes with every restriction between affine opens. -/
theorem reesSectionsEquiv_map (I : Y.IdealSheafData) (n : ℕ)
    {U V : Y.affineOpens} (f : Opposite.op U.1 ⟶ Opposite.op V.1)
    (a : (reesAlgebraObj I n).val.obj (Opposite.op U.1)) :
    (reesSectionsEquiv I n V (((reesAlgebraObj I n).val.map f).hom a) : Γ(Y, V)) =
      Y.presheaf.map f (reesSectionsEquiv I n U a : Γ(Y, U)) := by
  simp only [reesSectionsEquiv_coe]
  exact PresheafOfModules.naturality_apply (reesArrow I n).val f a

/-- Membership in the section ideal can be checked on affine opens contained in the open. -/
theorem reesSectionIdeal_mem_iff_affine (I : Y.IdealSheafData) (n : ℕ)
    (U : (Opens Y)ᵒᵖ) (a : Y.sheaf.obj.obj U) :
    a ∈ reesSectionIdeal I n U ↔ ∀ (V : Y.affineOpens) (h : V.1 ≤ U.unop),
      Y.presheaf.map (homOfLE h).op a ∈ (I.ideal V) ^ n := by
  constructor
  · intro ha V h
    change (I ^ n).subschemeι.app U.unop a = 0 at ha
    change Y.presheaf.map (homOfLE h).op a ∈ (I ^ n).ideal V
    rw [← (I ^ n).ker_subschemeι_app V]
    change (I ^ n).subschemeι.app V.1 (Y.presheaf.map (homOfLE h).op a) = 0
    have hn := ConcreteCategory.congr_hom
      ((I ^ n).subschemeι.naturality (homOfLE h).op) a
    simpa only [CommRingCat.comp_apply, ha, map_zero] using hn
  · intro ha
    change (I ^ n).subschemeι.app U.unop a = 0
    apply (I ^ n).subscheme.IsSheaf.section_ext
    intro x hx
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hx U.unop.isOpen
    refine ⟨(I ^ n).subschemeι ⁻¹ᵁ V, (fun z hz => hVU hz), hxV, ?_⟩
    have haV := ha ⟨V, hV⟩ hVU
    change Y.presheaf.map (homOfLE hVU).op a ∈ (I ^ n).ideal ⟨V, hV⟩ at haV
    rw [← (I ^ n).ker_subschemeι_app ⟨V, hV⟩] at haV
    change (I ^ n).subschemeι.app V (Y.presheaf.map (homOfLE hVU).op a) = 0 at haV
    have hn := ConcreteCategory.congr_hom
      ((I ^ n).subschemeι.naturality (homOfLE hVU).op) a
    convert hn.symm.trans haV using 1 <;> simp only [CommRingCat.comp_apply, map_zero]
    congr 2

/-- Multiplication of local ideal-power sections lands in the sum of the degrees.
This is a membership proof, used only as the proof field of an explicit subtype value. -/
theorem reesSectionIdeal_mul_mem (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ)
    (n m : ℕ) (a : reesSectionIdeal I n U) (b : reesSectionIdeal I m U) :
    (a : Y.sheaf.obj.obj U) * (b : Y.sheaf.obj.obj U) ∈ reesSectionIdeal I (n + m) U := by
  rw [reesSectionIdeal_mem_iff_affine]
  intro V h
  change (Y.presheaf.map (homOfLE h).op).hom (a.val * b.val) ∈ (I.ideal V) ^ (n + m)
  rw (config := { transparency := .all }) [map_mul, pow_add]
  exact Ideal.mul_mem_mul
    ((reesSectionIdeal_mem_iff_affine I n U a).mp a.2 V h)
    ((reesSectionIdeal_mem_iff_affine I m U b).mp b.2 V h)

/-- Ordinary ring multiplication, with codomain the kernel ideal of the appropriate power. -/
noncomputable def reesKernelMul (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ) (n m : ℕ) :
    reesSectionIdeal I n U →ₗ[Y.sheaf.obj.obj U]
      reesSectionIdeal I m U →ₗ[Y.sheaf.obj.obj U] reesSectionIdeal I (n + m) U where
  toFun a :=
    { toFun := fun b => ⟨a.1 * b.1, reesSectionIdeal_mul_mem I U n m a b⟩
      map_add' := by intros; apply Subtype.ext; exact mul_add _ _ _
      map_smul' := by intros; apply Subtype.ext; simp [mul_left_comm] }
  map_add' := by intros; ext b; exact add_mul _ _ _
  map_smul' := by intros; ext b; simp [mul_assoc]

/-- Homogeneous multiplication on local sections, explicitly transported from ring
multiplication on the kernel ideals. -/
noncomputable def reesAlgebraMulOfNat (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ) (i j : ℕ) :
    (reesAlgebraObj I i).val.obj U →ₗ[Y.sheaf.obj.obj U]
      (reesAlgebraObj I j).val.obj U →ₗ[Y.sheaf.obj.obj U]
        (reesAlgebraObj I (i + j)).val.obj U :=
  ((reesKernelMul I U i j).compl₁₂
    (reesSectionsKernelEquiv I i U).toLinearMap
    (reesSectionsKernelEquiv I j U).toLinearMap).compr₂
      (reesSectionsKernelEquiv I (i + j) U).symm.toLinearMap

/-- The local product has the ordinary ring product as its underlying value. -/
@[simp]
theorem reesSectionsKernelEquiv_mul (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ) (i j : ℕ)
    (a : (reesAlgebraObj I i).val.obj U) (b : (reesAlgebraObj I j).val.obj U) :
    (reesSectionsKernelEquiv I (i + j) U (reesAlgebraMulOfNat I U i j a b)).val =
      (reesSectionsKernelEquiv I i U a).val * (reesSectionsKernelEquiv I j U b).val := by
  change ((reesSectionsKernelEquiv I (i + j) U)
    ((reesSectionsKernelEquiv I (i + j) U).symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Multiplication is ordinary multiplication under the affine section identification. -/
theorem reesSectionsEquiv_mul (I : Y.IdealSheafData) (U : Y.affineOpens) (i j : ℕ)
    (a : (reesAlgebraObj I i).val.obj (Opposite.op U.1))
    (b : (reesAlgebraObj I j).val.obj (Opposite.op U.1)) :
    (reesSectionsEquiv I (i + j) U (reesAlgebraMulOfNat I _ i j a b) : Γ(Y, U)) =
      (reesSectionsEquiv I i U a : Γ(Y, U)) * (reesSectionsEquiv I j U b : Γ(Y, U)) := by
  exact reesSectionsKernelEquiv_mul I _ i j a b

/-- Restriction compatibility of the explicitly specified local product. -/
theorem reesAlgebraMulOfNat_map (I : Y.IdealSheafData) {U V : (Opens Y)ᵒᵖ}
    (f : U ⟶ V) (i j : ℕ) (a : (reesAlgebraObj I i).val.obj U)
    (b : (reesAlgebraObj I j).val.obj U) :
    ((reesAlgebraObj I (i + j)).val.map f).hom (reesAlgebraMulOfNat I U i j a b) =
      reesAlgebraMulOfNat I V i j (((reesAlgebraObj I i).val.map f).hom a)
        (((reesAlgebraObj I j).val.map f).hom b) := by
  apply (reesSectionsKernelEquiv I (i + j) V).injective
  apply Subtype.ext
  calc
    _ = Y.presheaf.map f
        (reesSectionsKernelEquiv I (i + j) U (reesAlgebraMulOfNat I U i j a b)).val :=
      reesSectionsKernelEquiv_map I (i + j) f _
    _ = Y.presheaf.map f
        ((reesSectionsKernelEquiv I i U a).val * (reesSectionsKernelEquiv I j U b).val) :=
      congrArg (Y.presheaf.map f) (reesSectionsKernelEquiv_mul I U i j a b)
    _ = (Y.presheaf.map f (reesSectionsKernelEquiv I i U a).val) *
        (Y.presheaf.map f (reesSectionsKernelEquiv I j U b).val) :=
      (Y.presheaf.map f).hom.map_mul _ _
    _ = (reesSectionsKernelEquiv I i V (((reesAlgebraObj I i).val.map f).hom a)).val *
        (reesSectionsKernelEquiv I j V (((reesAlgebraObj I j).val.map f).hom b)).val :=
      congrArg₂ (fun (x y : Y.sheaf.obj.obj V) => x * y)
        (reesSectionsKernelEquiv_map I i f a).symm
        (reesSectionsKernelEquiv_map I j f b).symm
    _ = _ := (reesSectionsKernelEquiv_mul I V i j _ _).symm

/-- The restriction-compatible local multiplication as a bilinear sheaf map. -/
noncomputable def reesDegreeBilinear (I : Y.IdealSheafData) (n m : ℕ) :
    SheafOfModules.RingedSite.BilinearMap.{u, u, u} Y.sheaf (reesAlgebraObj I n) (reesAlgebraObj I m)
      (reesAlgebraObj I (n + m)) where
  app U := reesAlgebraMulOfNat I U n m
  naturality f a b := reesAlgebraMulOfNat_map I f n m a b

/-- The pointwise tensor lifts of the local multiplication commute with restriction. -/
theorem reesDegreeTensorApp_naturality (I : Y.IdealSheafData) (n m : ℕ)
    {U V : (Opens Y)ᵒᵖ} (f : U ⟶ V) :
    (PresheafOfModules.Monoidal.tensorObj
        (reesAlgebraObj I n).val (reesAlgebraObj I m).val).map f ≫
      (ModuleCat.restrictScalars _).map
        (ModuleCat.ofHom (TensorProduct.lift (reesAlgebraMulOfNat I V n m))) =
      ModuleCat.ofHom (TensorProduct.lift (reesAlgebraMulOfNat I U n m)) ≫
        (reesAlgebraObj I (n + m)).val.map f := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  change reesAlgebraMulOfNat I V n m
      (((reesAlgebraObj I n).val.map f).hom a)
      (((reesAlgebraObj I m).val.map f).hom b) =
    ((reesAlgebraObj I (n + m)).val.map f).hom (reesAlgebraMulOfNat I U n m a b)
  exact (reesAlgebraMulOfNat_map I f n m a b).symm

/-- Multiplication on the pointwise tensor presheaf, with its explicit tensor lift. -/
noncomputable def reesDegreeTensorHom (I : Y.IdealSheafData) (n m : ℕ) :
    PresheafOfModules.Monoidal.tensorObj
        (reesAlgebraObj I n).val (reesAlgebraObj I m).val ⟶
      (reesAlgebraObj I (n + m)).val where
  app U := ModuleCat.ofHom (TensorProduct.lift (reesAlgebraMulOfNat I U n m))
  naturality := reesDegreeTensorApp_naturality I n m

/-- Homogeneous multiplication descended explicitly from the local ring products. -/
noncomputable def reesDegreeMul (I : Y.IdealSheafData) (n m : ℕ) :
    (reesAlgebraObj I n ⊗ reesAlgebraObj I m : Y.Modules) ⟶ reesAlgebraObj I (n + m) :=
  (ModuleSheafification.tensorObjIso Y.sheaf (reesAlgebraObj I n) (reesAlgebraObj I m)).hom ≫
    (moduleSheafification Y.sheaf).map (reesDegreeTensorHom I n m) ≫
      (moduleSheafificationValIso Y.sheaf (reesAlgebraObj I (n + m))).hom

/-- The tensor-product morphism evaluates on pure tensors by the explicit local product. -/
theorem reesDegreeMul_tensorSection (I : Y.IdealSheafData) (n m : ℕ)
    (U : (Opens Y)ᵒᵖ) (a : (reesAlgebraObj I n).val.obj U)
    (b : (reesAlgebraObj I m).val.obj U) :
    ((reesDegreeMul I n m).val.app U).hom (tensorSection Y.sheaf U a b) =
      reesAlgebraMulOfNat I U n m a b := by
  have h : reesDegreeMul I n m = (reesDegreeBilinear I n m).hom := by
    exact (SectionBilinearMap.hom_eq_sheafification.{u, u, u}
      (reesDegreeBilinear I n m)).symm
  rw [h]
  exact SectionBilinearMap.hom_tensorSection.{u, u, u} (reesDegreeBilinear I n m) U a b

/-- Homogeneous multiplication of Rees-algebra pieces: the product of nonnegative pieces, and
zero if either degree is negative. -/
noncomputable def reesAlgebraMul (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ) (n m : ℤ) :
    (reesAlgebraObj I n).val.obj U →ₗ[Y.sheaf.obj.obj U]
      (reesAlgebraObj I m).val.obj U →ₗ[Y.sheaf.obj.obj U]
        (reesAlgebraObj I (n + m)).val.obj U :=
  match n, m with
  | Int.ofNat i, Int.ofNat j => reesAlgebraMulOfNat I U i j
  | Int.negSucc _, _ => 0
  | Int.ofNat _, Int.negSucc _ => 0

/-- Nonnegative homogeneous multiplication of the Rees algebra is the ideal-power product. -/
theorem reesAlgebraMul_ofNat (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ) (i j : ℕ) :
    reesAlgebraMul I U (Int.ofNat i) (Int.ofNat j) = reesAlgebraMulOfNat I U i j :=
  rfl

/-- A negative left degree makes `reesAlgebraMul` the zero map. -/
theorem reesAlgebraMul_negSucc_left (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ) (n : ℕ) (m : ℤ) :
    reesAlgebraMul I U (Int.negSucc n) m = 0 :=
  rfl

/-- Every structure-sheaf section lies in the zeroth ideal power. -/
theorem reesSectionIdeal_zero_mem (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ)
    (a : Y.sheaf.obj.obj U) : a ∈ reesSectionIdeal I 0 U := by
  change (I ^ 0).subschemeι.app U.unop a = 0
  have h : I ^ 0 = (⊤ : Y.IdealSheafData) := by
    simp [show (1 : Y.IdealSheafData) = ⊤ from rfl]
  letI : IsEmpty (I ^ 0).subscheme := h ▸ inferInstance
  exact Subsingleton.elim _ _

/-- The explicit linear identification of structure-sheaf sections with degree zero. -/
noncomputable def reesPowZeroApp (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ) :
    Y.sheaf.obj.obj U →ₗ[Y.sheaf.obj.obj U] (reesAlgebraObj I 0).val.obj U :=
  (reesSectionsKernelEquiv I 0 U).symm.toLinearMap.comp
    (show Y.sheaf.obj.obj U →ₗ[Y.sheaf.obj.obj U] reesSectionIdeal I 0 U from
      { toFun := fun a => ⟨a, reesSectionIdeal_zero_mem I U a⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl })

/-- The degree-zero map preserves the specified underlying section. -/
@[simp]
theorem reesSectionsKernelEquiv_zeroApp (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ)
    (a : Y.sheaf.obj.obj U) :
    (reesSectionsKernelEquiv I 0 U (reesPowZeroApp I U a)).val = a := by
  change ((reesSectionsKernelEquiv I 0 U) ((reesSectionsKernelEquiv I 0 U).symm _)).val = a
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The explicit degree-zero identification commutes with restriction. -/
theorem reesPowZeroApp_map (I : Y.IdealSheafData) {U V : (Opens Y)ᵒᵖ}
    (f : U ⟶ V) :
    (SheafOfModules.unit Y.ringCatSheaf).val.map f ≫
        (ModuleCat.restrictScalars _).map (ModuleCat.ofHom (reesPowZeroApp I V)) =
      ModuleCat.ofHom (reesPowZeroApp I U) ≫ (reesAlgebraObj I 0).val.map f := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply (reesSectionsKernelEquiv I 0 V).injective
  apply Subtype.ext
  change (reesSectionsKernelEquiv I 0 V (reesPowZeroApp I V (Y.presheaf.map f a))).val =
    (reesSectionsKernelEquiv I 0 V
      (((reesAlgebraObj I 0).val.map f).hom (reesPowZeroApp I U a))).val
  calc
    _ = Y.presheaf.map f a := reesSectionsKernelEquiv_zeroApp I V _
    _ = Y.presheaf.map f (reesSectionsKernelEquiv I 0 U (reesPowZeroApp I U a)).val :=
      congrArg (Y.presheaf.map f) (reesSectionsKernelEquiv_zeroApp I U a).symm
    _ = _ := (reesSectionsKernelEquiv_map I 0 f (reesPowZeroApp I U a)).symm

/-- The canonical identification of the structure module with `I ^ 0`, constructed
sectionwise, with no subobject factorization or choice of a morphism. -/
noncomputable def reesPowZeroHom (I : Y.IdealSheafData) :
    (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ reesAlgebraObj I 0 where
  val :=
    { app U := ModuleCat.ofHom (reesPowZeroApp I U)
      naturality := reesPowZeroApp_map I }

/-- The degree-zero unit section of the Rees algebra, obtained from the structure-sheaf unit
along the explicit degree-zero kernel comparison. -/
noncomputable def reesAlgebraOne (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ) :
    (reesAlgebraObj I 0).val.obj U :=
  reesPowZeroApp I U (1 : Y.sheaf.obj.obj U)


/-- The degree-zero unit corresponds to `1` in `I(U)^0`. -/
@[simp]
theorem reesSectionsEquiv_one (I : Y.IdealSheafData) (U : Y.affineOpens) :
    (reesSectionsEquiv I 0 U (reesAlgebraOne I (Opposite.op U.1)) : Γ(Y, U)) = 1 := by
  change ((reesSectionsKernelEquiv I 0 (Opposite.op U.1))
    ((reesSectionsKernelEquiv I 0 (Opposite.op U.1)).symm _)).val = 1
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- On an affine open, the nonnegative sheaf degree is the actual homogeneous
piece of the polynomial Rees algebra. The inverse is the explicit coefficient map
followed by the inverse kernel-sections comparison. -/
noncomputable def reesSectionsGradeEquiv (I : Y.IdealSheafData) (n : ℕ)
    (U : Y.affineOpens) :
    (reesAlgebraObj I n).val.obj (Opposite.op U.1) ≃ₗ[Γ(Y, U)]
      ReesAlgebra.Grading.grade (I.ideal U) n :=
  (reesSectionsEquiv I n U).trans
    (ReesAlgebra.Grading.coefficientEquiv (I.ideal U) n).symm

/-- Coefficient extraction recovers the original affine section comparison. -/
@[simp]
theorem reesSectionsGradeEquiv_coefficient (I : Y.IdealSheafData) (n : ℕ)
    (U : Y.affineOpens) (a : (reesAlgebraObj I n).val.obj (Opposite.op U.1)) :
    ReesAlgebra.Grading.coefficient (I.ideal U) n (reesSectionsGradeEquiv I n U a) =
      reesSectionsEquiv I n U a :=
  ReesAlgebra.Grading.coefficient_toGrade (I.ideal U) n _

/-- The comparison sends a section with value `a` to the monomial `a t^n`. -/
theorem reesSectionsGradeEquiv_polynomial (I : Y.IdealSheafData) (n : ℕ)
    (U : Y.affineOpens) (a : (reesAlgebraObj I n).val.obj (Opposite.op U.1)) :
    (((reesSectionsGradeEquiv I n U a : _root_.reesAlgebra (I.ideal U)) :
      Polynomial Γ(Y, U))) =
        Polynomial.monomial n (reesSectionsEquiv I n U a : Γ(Y, U)) := rfl

/-- The sheaf unit maps to the unit in the degree-zero homogeneous piece. -/
@[simp]
theorem reesSectionsGradeEquiv_one (I : Y.IdealSheafData) (U : Y.affineOpens) :
    reesSectionsGradeEquiv I 0 U (reesAlgebraOne I (Opposite.op U.1)) = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  change Polynomial.monomial 0
    (reesSectionsEquiv I 0 U (reesAlgebraOne I (Opposite.op U.1)) : Γ(Y, U)) = 1
  rw [reesSectionsEquiv_one]
  exact Polynomial.monomial_zero_one

/-- The sheaf product agrees with multiplication in the polynomial Rees algebra. -/
theorem reesSectionsGradeEquiv_mul (I : Y.IdealSheafData) (U : Y.affineOpens)
    (i j : ℕ) (a : (reesAlgebraObj I i).val.obj (Opposite.op U.1))
    (b : (reesAlgebraObj I j).val.obj (Opposite.op U.1)) :
    (reesSectionsGradeEquiv I (i + j) U (reesAlgebraMulOfNat I _ i j a b) :
      _root_.reesAlgebra (I.ideal U)) =
      (reesSectionsGradeEquiv I i U a : _root_.reesAlgebra (I.ideal U)) *
        (reesSectionsGradeEquiv I j U b : _root_.reesAlgebra (I.ideal U)) := by
  apply Subtype.ext
  change Polynomial.monomial (i + j)
    (reesSectionsEquiv I (i + j) U (reesAlgebraMulOfNat I _ i j a b) : Γ(Y, U)) =
      Polynomial.monomial i (reesSectionsEquiv I i U a : Γ(Y, U)) *
        Polynomial.monomial j (reesSectionsEquiv I j U b : Γ(Y, U))
  rw [reesSectionsEquiv_mul, Polynomial.monomial_mul_monomial]

/-- Affine restriction carries the center ideal into the target center ideal. -/
theorem reesIdeal_restriction_le (I : Y.IdealSheafData) {U V : Y.affineOpens}
    (f : Opposite.op U.1 ⟶ Opposite.op V.1) :
    I.ideal U ≤ Ideal.comap (Y.presheaf.map f).hom (I.ideal V) := by
  rw [← Ideal.map_le_iff_le_comap, I.map_ideal' f]

/-- The affine comparison commutes with the existing graded Rees map induced by
restriction of functions. This is an equality in the target Rees algebra. -/
theorem reesSectionsGradeEquiv_map (I : Y.IdealSheafData) (n : ℕ)
    {U V : Y.affineOpens} (f : Opposite.op U.1 ⟶ Opposite.op V.1)
    (a : (reesAlgebraObj I n).val.obj (Opposite.op U.1)) :
    (reesSectionsGradeEquiv I n V (((reesAlgebraObj I n).val.map f).hom a) :
      _root_.reesAlgebra (I.ideal V)) =
      ReesAlgebra.Grading.gradedMap (Y.presheaf.map f).hom (I.ideal U) (I.ideal V)
        (reesIdeal_restriction_le I f) (reesSectionsGradeEquiv I n U a) := by
  apply Subtype.ext
  change Polynomial.monomial n
    (reesSectionsEquiv I n V (((reesAlgebraObj I n).val.map f).hom a) : Γ(Y, V)) =
      Polynomial.map (Y.presheaf.map f).hom
        (Polynomial.monomial n (reesSectionsEquiv I n U a : Γ(Y, U)))
  rw [reesSectionsEquiv_map, Polynomial.map_monomial]

/-- Restriction of the Rees-algebra unit section. -/
theorem reesAlgebra_map_one (I : Y.IdealSheafData) {U V : (Opens Y)ᵒᵖ} (f : U ⟶ V) :
    ((reesAlgebraObj I 0).val.map f).hom (reesAlgebraOne I U) = reesAlgebraOne I V := by
  apply (reesSectionsKernelEquiv I 0 V).injective
  apply Subtype.ext
  change (reesSectionsKernelEquiv I 0 V
      (((reesAlgebraObj I 0).val.map f).hom (reesPowZeroApp I U 1))).val =
    (reesSectionsKernelEquiv I 0 V (reesPowZeroApp I V 1)).val
  calc
    _ = Y.presheaf.map f (reesSectionsKernelEquiv I 0 U (reesPowZeroApp I U 1)).val :=
      reesSectionsKernelEquiv_map I 0 f (reesPowZeroApp I U 1)
    _ = Y.presheaf.map f 1 :=
      congrArg (Y.presheaf.map f) (reesSectionsKernelEquiv_zeroApp I U 1)
    _ = 1 := (Y.presheaf.map f).hom.map_one
    _ = _ := (reesSectionsKernelEquiv_zeroApp I V 1).symm

/-- Restriction of homogeneous Rees multiplication. -/
theorem reesAlgebra_map_mul (I : Y.IdealSheafData) {U V : (Opens Y)ᵒᵖ} (f : U ⟶ V)
    (n m : ℤ) (a : (reesAlgebraObj I n).val.obj U) (b : (reesAlgebraObj I m).val.obj U) :
    ((reesAlgebraObj I (n + m)).val.map f).hom (reesAlgebraMul I U n m a b) =
      reesAlgebraMul I V n m (((reesAlgebraObj I n).val.map f).hom a)
        (((reesAlgebraObj I m).val.map f).hom b) := by
  cases n <;> cases m
  · exact reesAlgebraMulOfNat_map I f _ _ a b
  all_goals exact map_zero _

/-- Associativity of homogeneous Rees multiplication. -/
theorem reesAlgebra_mul_assoc (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ) (i j k : ℤ)
    (a : (reesAlgebraObj I i).val.obj U) (b : (reesAlgebraObj I j).val.obj U)
    (c : (reesAlgebraObj I k).val.obj U) :
    HEq (reesAlgebraMul I U (i + j) k (reesAlgebraMul I U i j a b) c)
      (reesAlgebraMul I U i (j + k) a (reesAlgebraMul I U j k b c)) :=
  sorry

/-- The degree-zero unit is a left identity for Rees multiplication. -/
theorem reesAlgebra_one_mul (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ) (n : ℤ)
    (a : (reesAlgebraObj I n).val.obj U) :
    HEq (reesAlgebraMul I U 0 n (reesAlgebraOne I U) a) a :=
  sorry

/-- The degree-zero unit is a right identity for Rees multiplication. -/
theorem reesAlgebra_mul_one (I : Y.IdealSheafData) (U : (Opens Y)ᵒᵖ) (n : ℤ)
    (a : (reesAlgebraObj I n).val.obj U) :
    HEq (reesAlgebraMul I U n 0 a (reesAlgebraOne I U)) a :=
  sorry

/-- The Rees algebra of a quasi-coherent ideal sheaf `I`, as the `ℤ`-graded `𝒪_Y`-algebra with
nonnegative pieces `I ^ n`. -/
noncomputable def reesAlgebra (I : Y.IdealSheafData) [I.toModule.IsQuasicoherent] :
    GradedAlgebraSheaf.{u, u} Y.sheaf ℤ where
  obj := reesAlgebraObj I
  one := reesAlgebraOne I
  mul := reesAlgebraMul I
  map_one := reesAlgebra_map_one I
  map_mul := reesAlgebra_map_mul I
  mul_assoc := reesAlgebra_mul_assoc I
  one_mul := reesAlgebra_one_mul I
  mul_one := reesAlgebra_mul_one I

/-- Nonnegative components of the Rees algebra are the corresponding ideal powers. -/
theorem reesAlgebra_obj_ofNat (I : Y.IdealSheafData) [I.toModule.IsQuasicoherent] (n : ℕ) :
    (reesAlgebra I).obj n = Scheme.Modules.fromRingedSpaceObj Y (I ^ n).toModule :=
  rfl

/-- Negative components of the Rees algebra are the zero ideal. -/
theorem reesAlgebra_obj_negSucc (I : Y.IdealSheafData) [I.toModule.IsQuasicoherent] (n : ℕ) :
    (reesAlgebra I).obj (Int.negSucc n) =
      Scheme.Modules.fromRingedSpaceObj Y (⊥ : Y.IdealSheafData).toModule :=
  rfl

/-- The canonical identification of the nonnegative ideal-power module with the
corresponding Rees-algebra degree. -/
noncomputable def reesAlgebraDegreePieceIso (I : Y.IdealSheafData)
    [I.toModule.IsQuasicoherent] (n : ℕ) :
    Scheme.Modules.fromRingedSpaceObj Y (I ^ n).toModule ≅
      (reesAlgebra I).obj (Int.ofNat n) :=
  Iso.refl _

/-- `reesAlgebraDegreePieceIso` is the definitional identification of `I ^ n` with
the corresponding Rees-algebra summand. -/
theorem reesAlgebraDegreePieceIso_eq (I : Y.IdealSheafData)
    [I.toModule.IsQuasicoherent] (n : ℕ) :
    reesAlgebraDegreePieceIso I n =
      Iso.refl (Scheme.Modules.fromRingedSpaceObj Y (I ^ n).toModule) :=
  rfl

/-- The canonical identification of the zero module with every negative Rees degree. -/
noncomputable def reesAlgebraNegSuccPieceIso (I : Y.IdealSheafData)
    [I.toModule.IsQuasicoherent] (n : ℕ) :
    Scheme.Modules.fromRingedSpaceObj Y (⊥ : Y.IdealSheafData).toModule ≅
      (reesAlgebra I).obj (Int.negSucc n) :=
  Iso.refl _

/-- `reesAlgebraNegSuccPieceIso` is the definitional identification of the zero
module with a negative Rees-algebra summand. -/
theorem reesAlgebraNegSuccPieceIso_eq (I : Y.IdealSheafData)
    [I.toModule.IsQuasicoherent] (n : ℕ) :
    reesAlgebraNegSuccPieceIso I n =
      Iso.refl (Scheme.Modules.fromRingedSpaceObj Y (⊥ : Y.IdealSheafData).toModule) :=
  rfl

/-- Every degree of the Rees algebra of a quasi-coherent ideal sheaf is quasi-coherent. -/
instance reesAlgebra_obj_isQuasicoherent (I : Y.IdealSheafData) [I.toModule.IsQuasicoherent]
    (n : ℤ) : ((reesAlgebra I).obj n).IsQuasicoherent :=
  sorry

end AlgebraicGeometry.Scheme.IdealSheafData
