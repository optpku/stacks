module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Solution

/-!
# Split square-zero solution of the identity ringed-topos diagram

The identity diagram 0 ⟶ 0 ⟶ O_B ⟶ O_B ⟶ 0 with zero kernel map 0 ⟶ G
admits the split solution whose middle ring sheaf is `trivSqZeroExt O G`,
with ring coordinate O and square-zero module coordinate G.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.TrivSqZeroExt (trivSqZeroExt fst inl snd inr)

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening
namespace Solution

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The identity morphism of a commutative ring sheaf is square-zero. -/
theorem isSquareZero_id (O : Sheaf J CommRingCat.{w}) :
    KernelIdeal.IsSquareZero (𝟙 O) :=
  (instIsFirstOrderThickeningId O).isSquareZero

/-- The unique map `Ker(id : O_B ⟶ O_B) ⟶ G` in the identity diagram. -/
def zeroKernelMap {O_B O : Sheaf J CommRingCat.{w}} (fSharp : O_B ⟶ O)
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    (isSquareZero_id O_B).targetModule (KernelIdeal.quotientComparison_isIso (𝟙 O_B)) ⟶
      (restrictionAlong fSharp).obj G :=
  0

/-- `zeroKernelMap` is the zero morphism of `O_B`-modules. -/
theorem zeroKernelMap_eq_zero {O_B O : Sheaf J CommRingCat.{w}} (fSharp : O_B ⟶ O)
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    zeroKernelMap fSharp G = 0 := rfl

/-- `zeroKernelMap` sends every kernel section to zero. -/
theorem zeroKernelMap_apply {O_B O : Sheaf J CommRingCat.{w}} (fSharp : O_B ⟶ O)
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ)
    (x : ((isSquareZero_id O_B).targetModule
      (KernelIdeal.quotientComparison_isIso (𝟙 O_B))).val.obj U) :
    (zeroKernelMap fSharp G).val.app U x = 0 := by rfl

/-- The projection `O ⊕ G ⟶ O` is locally surjective. -/
instance instIsLocallySurjective_fst (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    Sheaf.IsLocallySurjective (fst O G) := by
  apply Presheaf.isLocallySurjective_of_surjective J (fst O G).hom
  intro U
  intro r
  exact ⟨(inl O G).hom.app U r, by rfl⟩

/-- The projection `O ⊕ G ⟶ O` is a square-zero extension. -/
theorem isSquareZero_fst (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    KernelIdeal.IsSquareZero (fst O G) := by
  rw [KernelIdeal.isSquareZero_iff]
  intro U x y
  have hx := KernelIdeal.ιApp_mem_sectionIdeal (fst O G) U x
  have hy := KernelIdeal.ιApp_mem_sectionIdeal (fst O G) U y
  change (KernelIdeal.ιApp (fst O G) U x).1 = 0 at hx
  change (KernelIdeal.ιApp (fst O G) U y).1 = 0 at hy
  change (KernelIdeal.ιApp (fst O G) U x *
      KernelIdeal.ιApp (fst O G) U y) = 0
  apply Prod.ext
  · change (KernelIdeal.ιApp (fst O G) U x).1 *
      (KernelIdeal.ιApp (fst O G) U y).1 = 0
    rw [hx, hy, zero_mul]
  · change (KernelIdeal.ιApp (fst O G) U x).1 •
      (KernelIdeal.ιApp (fst O G) U y).2 +
      MulOpposite.op (KernelIdeal.ιApp (fst O G) U y).1 •
        (KernelIdeal.ιApp (fst O G) U x).2 = 0
    rw [hx, hy]
    simp

/-- The inclusion `inr : G ⟶ O ⊕ G` lands in the kernel of `fst`. -/
theorem inr_mem_sectionIdeal (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ) (m : G.val.obj U) :
    inr O G m ∈ KernelIdeal.sectionIdeal (fst O G) U := by
  change (fst O G).hom.app U (inr O G m) = 0
  rfl

set_option backward.privateInPublic true in
/-- The second coordinate of a section of the kernel of the split projection. -/
private def kernelFstHomApp (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ)
    (x : ((isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G))).val.obj U) : G.val.obj U :=
  snd O G (KernelIdeal.ιApp (fst O G) U
    (((isSquareZero_fst O G).targetModuleForgetIso
      (KernelIdeal.quotientComparison_isIso (fst O G))).hom.hom.app U x))

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The second-coordinate map on the kernel preserves addition. -/
private theorem kernelFstHom_add (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ)
    (x y : ((isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G))).val.obj U) :
    kernelFstHomApp O G U (x + y) =
      kernelFstHomApp O G U x + kernelFstHomApp O G U y := by
  unfold kernelFstHomApp
  rw [((isSquareZero_fst O G).targetModuleForgetIso
    (KernelIdeal.quotientComparison_isIso (fst O G))).hom.hom.app U |>.hom.map_add]
  exact congrArg (snd O G) (((KernelIdeal.ι (fst O G)).val.app U).hom.map_add _ _)

set_option backward.privateInPublic true in
/-- The additive second-coordinate map on a section of the split kernel. -/
private def kernelFstHomComponent (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ) :
    ((isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G))).val.presheaf.obj U ⟶
      G.val.presheaf.obj U :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (kernelFstHomApp O G U) (kernelFstHom_add O G U))

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The second-coordinate maps on the split kernel commute with restrictions. -/
private theorem kernelFstHom_naturality (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) {U V : Cᵒᵖ} (rho : U ⟶ V) :
    ((isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G))).val.presheaf.map rho ≫
        kernelFstHomComponent O G V =
      kernelFstHomComponent O G U ≫ G.val.presheaf.map rho := by
  ext x
  let e := (isSquareZero_fst O G).targetModuleForgetIso
    (KernelIdeal.quotientComparison_isIso (fst O G))
  change snd O G (KernelIdeal.ιApp (fst O G) V
      (e.hom.hom.app V (((isSquareZero_fst O G).targetModule
        (KernelIdeal.quotientComparison_isIso (fst O G))).val.map rho x))) =
    G.val.map rho (snd O G (KernelIdeal.ιApp (fst O G) U (e.hom.hom.app U x)))
  have he := CategoryTheory.congr_fun (e.hom.hom.naturality rho) x
  change e.hom.hom.app V (_) = (KernelIdeal.sheaf (fst O G)).val.map rho
    (e.hom.hom.app U x) at he
  erw [he]
  have hι := PresheafOfModules.naturality_apply (KernelIdeal.ι (fst O G)).val rho
    (e.hom.hom.app U x)
  exact (congrArg (snd O G) hι).trans (TrivSqZeroExt.snd_naturality O G rho _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The second-coordinate map on the split kernel is O-linear. -/
private theorem kernelFstHom_smul (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ) (r : O.obj.obj U)
    (x : ((isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G))).val.obj U) :
    kernelFstHomApp O G U (r • x) = r • kernelFstHomApp O G U x := by
  let e := (isSquareZero_fst O G).targetModuleForgetIso
    (KernelIdeal.quotientComparison_isIso (fst O G))
  have hs := (isSquareZero_fst O G).targetModuleRestrictHom_smul
    (KernelIdeal.quotientComparison_isIso (fst O G)) U
    ((inl O G).hom.app U r) x
  change e.hom.hom.app U (r • x) =
    ((KernelIdeal.sheaf (fst O G)).val.obj U).isModule.smul
      ((inl O G).hom.app U r) (e.hom.hom.app U x) at hs
  unfold kernelFstHomApp
  rw [hs]
  have hι := ((KernelIdeal.ι (fst O G)).val.app U).hom.map_smul
    ((inl O G).hom.app U r) (show (KernelIdeal.sheaf (fst O G)).val.obj U from
      e.hom.hom.app U x)
  refine (congrArg (snd O G) hι).trans ?_
  change r • _ + MulOpposite.op (_) • (0 : G.val.obj U) = r • _
  simp only [smul_zero, add_zero]
  rfl

set_option backward.privateInPublic true in
/-- Projection of the kernel of the split extension onto its module coordinate. -/
private def kernelFstHom (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    (isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G)) ⟶ G where
  val := PresheafOfModules.homMk
    { app := kernelFstHomComponent O G
      naturality {_ _} rho := kernelFstHom_naturality O G rho }
    (kernelFstHom_smul O G)

set_option backward.privateInPublic true in
/-- Inclusion of a module section into the descended kernel of the split projection. -/
private def kernelFstInvApp (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ) (n : G.val.obj U) :
    ((isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G))).val.obj U :=
  ((isSquareZero_fst O G).targetModuleForgetIso
    (KernelIdeal.quotientComparison_isIso (fst O G))).inv.hom.app U
      ((KernelIdeal.sectionsIso (fst O G) U).inv
        ⟨inr O G n, inr_mem_sectionIdeal O G U n⟩)

set_option backward.privateInPublic true in
/-- Including a module section and forgetting the descended action gives `(0, n)`. -/
private theorem kernelFstInvApp_ι (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ) (n : G.val.obj U) :
    KernelIdeal.ιApp (fst O G) U
      (((isSquareZero_fst O G).targetModuleForgetIso
        (KernelIdeal.quotientComparison_isIso (fst O G))).hom.hom.app U
          (kernelFstInvApp O G U n)) = inr O G n := by
  let e := (isSquareZero_fst O G).targetModuleForgetIso
    (KernelIdeal.quotientComparison_isIso (fst O G))
  have he (z : (KernelIdeal.sheaf (fst O G)).val.obj U) :
      e.hom.hom.app U (e.inv.hom.app U z) = z :=
    congrArg (fun f ↦ f.hom.app U z) e.inv_hom_id
  change KernelIdeal.ιApp (fst O G) U (e.hom.hom.app U (e.inv.hom.app U _)) = _
  rw [he, ← KernelIdeal.sectionsIso_hom_coe]
  exact congrArg Subtype.val (Iso.inv_hom_id_apply (KernelIdeal.sectionsIso (fst O G) U)
    ⟨inr O G n, inr_mem_sectionIdeal O G U n⟩)

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- Inclusion into the split kernel preserves addition. -/
private theorem kernelFstInv_add (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ) (x y : G.val.obj U) :
    kernelFstInvApp O G U (x + y) =
      kernelFstInvApp O G U x + kernelFstInvApp O G U y := by
  unfold kernelFstInvApp
  rw [show (⟨inr O G (x + y), inr_mem_sectionIdeal O G U (x + y)⟩ :
      KernelIdeal.sectionIdeal (fst O G) U) =
      ⟨inr O G x, inr_mem_sectionIdeal O G U x⟩ +
        ⟨inr O G y, inr_mem_sectionIdeal O G U y⟩ from
    Subtype.ext (_root_.TrivSqZeroExt.inr_add _ x y)]
  rw [map_add, map_add]

set_option backward.privateInPublic true in
/-- The additive inclusion of module sections into the split kernel. -/
private def kernelFstInvComponent (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ) :
    G.val.presheaf.obj U ⟶ ((isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G))).val.presheaf.obj U :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (kernelFstInvApp O G U) (kernelFstInv_add O G U))

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- Inclusion into the split kernel commutes with restrictions. -/
private theorem kernelFstInv_naturality (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) {U V : Cᵒᵖ} (rho : U ⟶ V) :
    G.val.presheaf.map rho ≫ kernelFstInvComponent O G V =
      kernelFstInvComponent O G U ≫ ((isSquareZero_fst O G).targetModule
        (KernelIdeal.quotientComparison_isIso (fst O G))).val.presheaf.map rho := by
  ext x
  let e := (isSquareZero_fst O G).targetModuleForgetIso
    (KernelIdeal.quotientComparison_isIso (fst O G))
  have he (z : ((isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G))).val.obj V) :
      e.inv.hom.app V (e.hom.hom.app V z) = z :=
    congrArg (fun f ↦ f.hom.app V z) e.hom_inv_id
  have hinj : Function.Injective (e.hom.hom.app V) := by
    intro a b h
    simpa only [he] using congrArg (e.inv.hom.app V) h
  apply hinj
  apply KernelIdeal.ιApp_injective (fst O G) V
  change KernelIdeal.ιApp (fst O G) V
      (e.hom.hom.app V (kernelFstInvApp O G V (G.val.map rho x))) =
    KernelIdeal.ιApp (fst O G) V (e.hom.hom.app V
      (((isSquareZero_fst O G).targetModule
        (KernelIdeal.quotientComparison_isIso (fst O G))).val.map rho
          (kernelFstInvApp O G U x)))
  have hn := CategoryTheory.congr_fun (e.hom.hom.naturality rho)
    (kernelFstInvApp O G U x)
  change e.hom.hom.app V (_) =
    (KernelIdeal.sheaf (fst O G)).val.map rho
      (e.hom.hom.app U (kernelFstInvApp O G U x)) at hn
  erw [kernelFstInvApp_ι, hn]
  have hι := PresheafOfModules.naturality_apply (KernelIdeal.ι (fst O G)).val rho
    (e.hom.hom.app U (kernelFstInvApp O G U x))
  have hc := hι.trans (congrArg ((trivSqZeroExt O G).obj.map rho)
    (kernelFstInvApp_ι O G U x))
  refine Eq.trans ?_ hc.symm
  apply Prod.ext
  · change 0 = O.obj.map rho 0
    simp
  · rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- Inclusion into the split kernel is O-linear. -/
private theorem kernelFstInv_smul (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ) (r : O.obj.obj U)
    (x : G.val.obj U) :
    kernelFstInvApp O G U (r • x) = r • kernelFstInvApp O G U x := by
  let e := (isSquareZero_fst O G).targetModuleForgetIso
    (KernelIdeal.quotientComparison_isIso (fst O G))
  have he (z : ((isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G))).val.obj U) :
      e.inv.hom.app U (e.hom.hom.app U z) = z :=
    congrArg (fun f ↦ f.hom.app U z) e.hom_inv_id
  have hinj : Function.Injective (e.hom.hom.app U) := by
    intro a b h
    simpa only [he] using congrArg (e.inv.hom.app U) h
  apply hinj
  apply KernelIdeal.ιApp_injective (fst O G) U
  have hs := (isSquareZero_fst O G).targetModuleRestrictHom_smul
    (KernelIdeal.quotientComparison_isIso (fst O G)) U
    ((inl O G).hom.app U r) (kernelFstInvApp O G U x)
  change e.hom.hom.app U (r • kernelFstInvApp O G U x) =
    ((KernelIdeal.sheaf (fst O G)).val.obj U).isModule.smul
      ((inl O G).hom.app U r) (e.hom.hom.app U (kernelFstInvApp O G U x)) at hs
  rw [kernelFstInvApp_ι, hs]
  have hι := ((KernelIdeal.ι (fst O G)).val.app U).hom.map_smul
    ((inl O G).hom.app U r) (show (KernelIdeal.sheaf (fst O G)).val.obj U from
      e.hom.hom.app U (kernelFstInvApp O G U x))
  have hc := hι.trans (congrArg (fun z ↦ (inl O G).hom.app U r * z)
    (kernelFstInvApp_ι O G U x))
  refine Eq.trans ?_ hc.symm
  apply Prod.ext
  · change 0 = r * 0
    simp
  · change r • x = r • x + MulOpposite.op (0 : O.obj.obj U) • (0 : G.val.obj U)
    simp

set_option backward.privateInPublic true in
/-- Inclusion of the module coordinate into the kernel of the split extension. -/
private def kernelFstInv (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    G ⟶ (isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G)) where
  val := PresheafOfModules.homMk
    { app := kernelFstInvComponent O G
      naturality {_ _} rho := kernelFstInv_naturality O G rho }
    (kernelFstInv_smul O G)

set_option backward.privateInPublic true in
/-- Projection followed by inclusion is the identity on the split kernel. -/
private theorem kernelFstHom_inv_id (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    kernelFstHom O G ≫ kernelFstInv O G = 𝟙 _ := by
  apply SheafOfModules.hom_ext
  ext U x
  change kernelFstInvApp O G U (kernelFstHomApp O G U x) = x
  let e := (isSquareZero_fst O G).targetModuleForgetIso
    (KernelIdeal.quotientComparison_isIso (fst O G))
  have he (z : ((isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G))).val.obj U) :
      e.inv.hom.app U (e.hom.hom.app U z) = z :=
    congrArg (fun f ↦ f.hom.app U z) e.hom_inv_id
  have hinj : Function.Injective (e.hom.hom.app U) := by
    intro a b h
    simpa only [he] using congrArg (e.inv.hom.app U) h
  apply hinj
  apply KernelIdeal.ιApp_injective (fst O G) U
  rw [kernelFstInvApp_ι]
  apply Prod.ext
  · have hx := KernelIdeal.ιApp_mem_sectionIdeal (fst O G) U (e.hom.hom.app U x)
    change 0 = (KernelIdeal.ιApp (fst O G) U (e.hom.hom.app U x)).1
    exact hx.symm
  · rfl

set_option backward.privateInPublic true in
/-- Inclusion followed by projection is the identity on the coefficient module. -/
private theorem kernelFstInv_hom_id (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    kernelFstInv O G ≫ kernelFstHom O G = 𝟙 G := by
  apply SheafOfModules.hom_ext
  ext U n
  change kernelFstHomApp O G U (kernelFstInvApp O G U n) = n
  unfold kernelFstHomApp
  rw [kernelFstInvApp_ι]
  rfl

set_option backward.privateInPublic true in
/-- The kernel of the split projection is O-linearly isomorphic to the coefficient module,
by second-coordinate projection and module-coordinate inclusion. -/
def kernelIso_fst (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    (isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G)) ≅ G where
  hom := kernelFstHom O G
  inv := kernelFstInv O G
  hom_inv_id := kernelFstHom_inv_id O G
  inv_hom_id := kernelFstInv_hom_id O G

/-- On a kernel section, `kernelIso_fst` is the second projection of `trivSqZeroExt`. -/
theorem kernelIso_fst_hom_apply (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ)
    (x : ((isSquareZero_fst O G).targetModule
      (KernelIdeal.quotientComparison_isIso (fst O G))).val.obj U) :
    (kernelIso_fst O G).hom.val.app U x =
      snd O G
        (KernelIdeal.ιApp (fst O G) U
          (((isSquareZero_fst O G).targetModuleForgetIso
              (KernelIdeal.quotientComparison_isIso (fst O G))).hom.hom.app U x)) := by
  rfl

/-- The inverse of `kernelIso_fst` is inclusion of `G` by `inr`. -/
theorem kernelIso_fst_inv_apply (O : Sheaf J CommRingCat.{w})
    (G : SheafOfModules.{w} (ringSheaf J O)) (U : Cᵒᵖ) (n : G.val.obj U) :
    (kernelIso_fst O G).inv.val.app U n =
      ((isSquareZero_fst O G).targetModuleForgetIso
            (KernelIdeal.quotientComparison_isIso (fst O G))).inv.hom.app
        U ((KernelIdeal.sectionsIso (fst O G) U).inv
          ⟨inr O G n, inr_mem_sectionIdeal O G U n⟩) := by
  rfl

set_option backward.privateInPublic true in
/-- The structure map of the split extension commutes with its projection. -/
private theorem trivialSolution_commutes {O_B O : Sheaf J CommRingCat.{w}}
    (fSharp : O_B ⟶ O) (G : SheafOfModules.{w} (ringSheaf J O)) :
    (fSharp ≫ inl O G) ≫ fst O G = 𝟙 O_B ≫ fSharp := by
  rw [Category.assoc, TrivSqZeroExt.fst_comp_inl, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The split structure map induces the zero map from the kernel of the identity. -/
private theorem trivialSolution_induces_c {O_B O : Sheaf J CommRingCat.{w}}
    (fSharp : O_B ⟶ O) (G : SheafOfModules.{w} (ringSheaf J O)) :
    kernelMapOf (𝟙 O_B) (isSquareZero_id O_B) fSharp (fst O G) (isSquareZero_fst O G)
        (KernelIdeal.quotientComparison_isIso (fst O G)) (fSharp ≫ inl O G)
        (trivialSolution_commutes fSharp G) ≫
      (restrictionAlong fSharp).map (kernelIso_fst O G).hom = zeroKernelMap fSharp G := by
  apply SheafOfModules.hom_ext
  ext U x
  let e := (isSquareZero_id O_B).targetModuleForgetIso
    (KernelIdeal.quotientComparison_isIso (𝟙 O_B))
  have hk := KernelIdeal.ιApp_mem_sectionIdeal (𝟙 O_B) U (e.hom.hom.app U x)
  change KernelIdeal.ιApp (𝟙 O_B) U (e.hom.hom.app U x) = 0 at hk
  have he : e.hom.hom.app U x = 0 :=
    KernelIdeal.ιApp_injective (𝟙 O_B) U
      (hk.trans (((KernelIdeal.ι (𝟙 O_B)).val.app U).hom.map_zero).symm)
  have hx := congrArg (e.inv.hom.app U) he
  have hi := congrArg (fun f ↦ f.hom.app U x) e.hom_inv_id
  change e.inv.hom.app U (e.hom.hom.app U x) = x at hi
  rw [hi, map_zero] at hx
  change ((kernelMapOf (𝟙 O_B) (isSquareZero_id O_B) fSharp (fst O G)
      (isSquareZero_fst O G) (KernelIdeal.quotientComparison_isIso (fst O G))
      (fSharp ≫ inl O G) (trivialSolution_commutes fSharp G) ≫
      (restrictionAlong fSharp).map (kernelIso_fst O G).hom).val.app U).hom x = 0
  rw [hx]
  exact map_zero _

set_option backward.privateInPublic true in
/-- The split solution of the identity diagram, with middle ring sheaf `trivSqZeroExt O G`. -/
def trivialSolution {O_B O : Sheaf J CommRingCat.{w}} (fSharp : O_B ⟶ O)
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    Solution (𝟙 O_B) (isSquareZero_id O_B) fSharp G (zeroKernelMap fSharp G) where
  middle := trivSqZeroExt O G
  proj := fst O G
  structureMap := fSharp ≫ inl O G
  proj_locallySurjective := instIsLocallySurjective_fst O G
  proj_squareZero := isSquareZero_fst O G
  proj_quotient_isIso := KernelIdeal.quotientComparison_isIso (fst O G)
  commutes := trivialSolution_commutes fSharp G
  kernelIso := kernelIso_fst O G
  induces_c := trivialSolution_induces_c fSharp G

/-- The carrier of the split solution is `trivSqZeroExt O G`. -/
theorem trivialSolution_middle {O_B O : Sheaf J CommRingCat.{w}} (fSharp : O_B ⟶ O)
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    (trivialSolution fSharp G).middle = trivSqZeroExt O G := rfl

/-- The projection of the split solution is `fst`. -/
theorem trivialSolution_proj {O_B O : Sheaf J CommRingCat.{w}} (fSharp : O_B ⟶ O)
    (G : SheafOfModules.{w} (ringSheaf J O)) :
    (trivialSolution fSharp G).proj = fst O G := rfl

/-- The structure map of the split solution is `inl` after `fSharp`. -/
theorem trivialSolution_structureMap {O_B O : Sheaf J CommRingCat.{w}}
    (fSharp : O_B ⟶ O) (G : SheafOfModules.{w} (ringSheaf J O)) :
    (trivialSolution fSharp G).structureMap = fSharp ≫ inl O G := rfl

end Solution
end SheafOfModules.RingedSite.FirstOrderThickening
