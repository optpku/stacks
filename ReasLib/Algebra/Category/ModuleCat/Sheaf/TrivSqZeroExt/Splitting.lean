module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt
import Mathlib.Tactic.LinearCombination

/-!
# Splitting a square-zero ring-sheaf surjection

A chosen section of a square-zero morphism of commutative ring sheaves identifies the source
with the trivial square-zero extension of the target by the kernel ideal, as sheaves of algebras.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite.TrivSqZeroExt

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.TrivSqZeroExt

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O O' : Sheaf J CommRingCat.{w}}

/-- The difference `x - s(proj x)` lies in the sectionwise kernel of `proj`. -/
theorem splittingHomSnd_mem (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (U : Cᵒᵖ) (x : O'.obj.obj U) :
    x - s.hom.app U (proj.hom.app U x) ∈ KernelIdeal.sectionIdeal proj U := by
  change proj.hom.app U (x - s.hom.app U (proj.hom.app U x)) = 0
  rw [map_sub]
  have h := congrArg (fun f : O ⟶ O => f.hom.app U (proj.hom.app U x)) hs
  change proj.hom.app U (s.hom.app U (proj.hom.app U x)) = proj.hom.app U x at h
  rw [h, sub_self]

/-- The kernel coordinate of a section of `O'` relative to a chosen splitting of `proj`. -/
def splittingHomSnd (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (U : Cᵒᵖ) (x : O'.obj.obj U) :
    (KernelIdeal.restrict proj s).val.obj U :=
  (KernelIdeal.sectionsIso proj U).inv
    ⟨x - s.hom.app U (proj.hom.app U x), splittingHomSnd_mem proj s hs U x⟩

/-- Inclusion of the kernel coordinate recovers the difference from the chosen section. -/
@[simp]
theorem splittingHomSnd_ιApp (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (U : Cᵒᵖ) (x : O'.obj.obj U) :
    KernelIdeal.ιApp proj U (splittingHomSnd proj s hs U x) =
      x - s.hom.app U (proj.hom.app U x) := by
  rw [← KernelIdeal.sectionsIso_hom_coe]
  exact congrArg Subtype.val (Iso.inv_hom_id_apply (KernelIdeal.sectionsIso proj U)
    ⟨_, splittingHomSnd_mem proj s hs U x⟩)

/-- The forward splitting map on sections: `x ↦ (proj x, x - s(proj x))`. -/
def splittingHomApply (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (U : Cᵒᵖ) (x : O'.obj.obj U) :
    (trivSqZeroExt O (KernelIdeal.restrict proj s)).obj.obj U :=
  (proj.hom.app U x, splittingHomSnd proj s hs U x)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forward splitting map preserves zero. -/
theorem splittingHomApply_zero (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (U : Cᵒᵖ) : splittingHomApply proj s hs U 0 = 0 := by
  apply Prod.ext
  · exact map_zero (proj.hom.app U).hom
  · apply KernelIdeal.ιApp_injective proj U
    change KernelIdeal.ιApp proj U (splittingHomSnd proj s hs U 0) =
      (KernelIdeal.ι proj).val.app U 0
    rw [splittingHomSnd_ιApp, map_zero, map_zero, sub_self]
    exact (((KernelIdeal.ι proj).val.app U).hom.map_zero).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forward splitting map preserves one. -/
theorem splittingHomApply_one (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (U : Cᵒᵖ) : splittingHomApply proj s hs U 1 = 1 := by
  apply Prod.ext
  · exact map_one (proj.hom.app U).hom
  · apply KernelIdeal.ιApp_injective proj U
    change KernelIdeal.ιApp proj U (splittingHomSnd proj s hs U 1) =
      (KernelIdeal.ι proj).val.app U 0
    rw [splittingHomSnd_ιApp, map_one, map_one, sub_self]
    exact (((KernelIdeal.ι proj).val.app U).hom.map_zero).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forward splitting map preserves addition. -/
theorem splittingHomApply_add (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (U : Cᵒᵖ) (x y : O'.obj.obj U) :
    splittingHomApply proj s hs U (x + y) =
      splittingHomApply proj s hs U x + splittingHomApply proj s hs U y := by
  apply Prod.ext
  · exact map_add (proj.hom.app U).hom x y
  · apply KernelIdeal.ιApp_injective proj U
    change KernelIdeal.ιApp proj U (splittingHomSnd proj s hs U (x + y)) =
      (KernelIdeal.ι proj).val.app U
        (splittingHomSnd proj s hs U x + splittingHomSnd proj s hs U y)
    rw [((KernelIdeal.ι proj).val.app U).hom.map_add]
    simp only [splittingHomSnd_ιApp, map_add]
    abel

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forward splitting map preserves multiplication when the kernel is square-zero. -/
theorem splittingHomApply_mul (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (hI : KernelIdeal.IsSquareZero proj) (U : Cᵒᵖ) (x y : O'.obj.obj U) :
    splittingHomApply proj s hs U (x * y) =
      splittingHomApply proj s hs U x * splittingHomApply proj s hs U y := by
  have hz := KernelIdeal.ιApp_mul_ιApp_eq_zero proj hI U
    (splittingHomSnd proj s hs U x) (splittingHomSnd proj s hs U y)
  simp only [splittingHomSnd_ιApp] at hz
  apply Prod.ext
  · exact map_mul (proj.hom.app U).hom x y
  · apply KernelIdeal.ιApp_injective proj U
    change KernelIdeal.ιApp proj U (splittingHomSnd proj s hs U (x * y)) =
      KernelIdeal.restrictedιApp proj s U
        (proj.hom.app U x • splittingHomSnd proj s hs U y +
          MulOpposite.op (proj.hom.app U y) • splittingHomSnd proj s hs U x)
    rw [opposite_smul_eq_smul]
    dsimp only [KernelIdeal.restrictedιApp]
    rw [((KernelIdeal.restrictedι proj s).val.app U).hom.map_add,
      ((KernelIdeal.restrictedι proj s).val.app U).hom.map_smul,
      ((KernelIdeal.restrictedι proj s).val.app U).hom.map_smul]
    change KernelIdeal.ιApp proj U (splittingHomSnd proj s hs U (x * y)) =
      s.hom.app U (proj.hom.app U x) *
          KernelIdeal.ιApp proj U (splittingHomSnd proj s hs U y) +
        s.hom.app U (proj.hom.app U y) *
          KernelIdeal.ιApp proj U (splittingHomSnd proj s hs U x)
    simp only [splittingHomSnd_ιApp, map_mul]
    linear_combination hz

/-- The component of the forward splitting algebra map over `U`. -/
def splittingHomApp (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (hI : KernelIdeal.IsSquareZero proj) (U : Cᵒᵖ) :
    O'.obj.obj U ⟶ (trivSqZeroExt O (KernelIdeal.restrict proj s)).obj.obj U :=
  CommRingCat.ofHom
    { toFun := splittingHomApply proj s hs U
      map_zero' := splittingHomApply_zero proj s hs U
      map_one' := splittingHomApply_one proj s hs U
      map_add' := splittingHomApply_add proj s hs U
      map_mul' := splittingHomApply_mul proj s hs hI U }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The components of the forward splitting map commute with restriction. -/
theorem splittingHomApp_naturality (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (hI : KernelIdeal.IsSquareZero proj) {U V : Cᵒᵖ} (rho : U ⟶ V) :
    O'.obj.map rho ≫ splittingHomApp proj s hs hI V =
      splittingHomApp proj s hs hI U ≫
        (trivSqZeroExt O (KernelIdeal.restrict proj s)).obj.map rho := by
  ext x
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (proj.hom.naturality rho) x
  · apply KernelIdeal.ιApp_injective proj V
    change KernelIdeal.ιApp proj V
        (splittingHomSnd proj s hs V (O'.obj.map rho x)) =
      KernelIdeal.ιApp proj V
        ((KernelIdeal.restrict proj s).val.map rho (splittingHomSnd proj s hs U x))
    have hι := PresheafOfModules.naturality_apply (KernelIdeal.restrictedι proj s).val
      rho (splittingHomSnd proj s hs U x)
    trans O'.obj.map rho (KernelIdeal.ιApp proj U (splittingHomSnd proj s hs U x))
    · simp only [splittingHomSnd_ιApp, map_sub]
      have hp : proj.hom.app V (O'.obj.map rho x) = O.obj.map rho (proj.hom.app U x) :=
        ConcreteCategory.congr_hom (proj.hom.naturality rho) x
      have hs' : s.hom.app V (O.obj.map rho (proj.hom.app U x)) =
          O'.obj.map rho (s.hom.app U (proj.hom.app U x)) :=
        ConcreteCategory.congr_hom (s.hom.naturality rho) (proj.hom.app U x)
      exact congrArg (fun z : O'.obj.obj V => O'.obj.map rho x - z)
        ((congrArg (fun a : O.obj.obj V => s.hom.app V a) hp).trans hs')
    · exact hι.symm

/-- The algebra map `O' ⟶ O ⊕ ℐ` sending `x` to `(proj x, x - s(proj x))`. -/
def splittingHom (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (hI : KernelIdeal.IsSquareZero proj) :
    O' ⟶ trivSqZeroExt O (KernelIdeal.restrict proj s) :=
  ObjectProperty.homMk
    { app U := splittingHomApp proj s hs hI U
      naturality {U V} rho := splittingHomApp_naturality proj s hs hI rho }

/-- The inverse splitting map on sections: `(a, i) ↦ s(a) + ι(i)`. -/
def splittingInvApply (proj : O' ⟶ O) (s : O ⟶ O') (U : Cᵒᵖ)
    (x : (trivSqZeroExt O (KernelIdeal.restrict proj s)).obj.obj U) : O'.obj.obj U :=
  s.hom.app U x.1 + KernelIdeal.restrictedιApp proj s U x.2

/-- The inverse splitting map preserves zero. -/
theorem splittingInvApply_zero (proj : O' ⟶ O) (s : O ⟶ O') (U : Cᵒᵖ) :
    splittingInvApply proj s U 0 = 0 := by
  dsimp [splittingInvApply]
  change s.hom.app U 0 + KernelIdeal.restrictedιApp proj s U 0 = 0
  rw [(s.hom.app U).hom.map_zero]
  have hι : KernelIdeal.restrictedιApp proj s U 0 = 0 :=
    ((KernelIdeal.restrictedι proj s).val.app U).hom.map_zero
  rw [hι, add_zero]

/-- The inverse splitting map preserves one. -/
theorem splittingInvApply_one (proj : O' ⟶ O) (s : O ⟶ O') (U : Cᵒᵖ) :
    splittingInvApply proj s U 1 = 1 := by
  dsimp [splittingInvApply]
  change s.hom.app U 1 + KernelIdeal.restrictedιApp proj s U 0 = 1
  rw [(s.hom.app U).hom.map_one]
  have hι : KernelIdeal.restrictedιApp proj s U 0 = 0 :=
    ((KernelIdeal.restrictedι proj s).val.app U).hom.map_zero
  rw [hι, add_zero]

/-- The inverse splitting map preserves addition. -/
theorem splittingInvApply_add (proj : O' ⟶ O) (s : O ⟶ O') (U : Cᵒᵖ)
    (x y : (trivSqZeroExt O (KernelIdeal.restrict proj s)).obj.obj U) :
    splittingInvApply proj s U (x + y) =
      splittingInvApply proj s U x + splittingInvApply proj s U y := by
  change s.hom.app U (x.1 + y.1) +
      KernelIdeal.restrictedιApp proj s U (x.2 + y.2) = _
  dsimp only [splittingInvApply, KernelIdeal.restrictedιApp]
  rw [(s.hom.app U).hom.map_add,
    ((KernelIdeal.restrictedι proj s).val.app U).hom.map_add]
  abel

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse splitting map preserves multiplication when the kernel is square-zero. -/
theorem splittingInvApply_mul (proj : O' ⟶ O) (s : O ⟶ O')
    (hI : KernelIdeal.IsSquareZero proj) (U : Cᵒᵖ)
    (x y : (trivSqZeroExt O (KernelIdeal.restrict proj s)).obj.obj U) :
    splittingInvApply proj s U (x * y) =
      splittingInvApply proj s U x * splittingInvApply proj s U y := by
  have hz := KernelIdeal.ιApp_mul_ιApp_eq_zero proj hI U x.2 y.2
  change KernelIdeal.restrictedιApp proj s U x.2 *
    KernelIdeal.restrictedιApp proj s U y.2 = 0 at hz
  change s.hom.app U (x.1 * y.1) + KernelIdeal.restrictedιApp proj s U
      (x.1 • y.2 + MulOpposite.op y.1 • x.2) = _
  rw [opposite_smul_eq_smul]
  dsimp only [splittingInvApply, KernelIdeal.restrictedιApp]
  rw [(s.hom.app U).hom.map_mul,
    ((KernelIdeal.restrictedι proj s).val.app U).hom.map_add,
    ((KernelIdeal.restrictedι proj s).val.app U).hom.map_smul,
    ((KernelIdeal.restrictedι proj s).val.app U).hom.map_smul]
  change s.hom.app U x.1 * s.hom.app U y.1 +
      (s.hom.app U x.1 * KernelIdeal.restrictedιApp proj s U y.2 +
        s.hom.app U y.1 * KernelIdeal.restrictedιApp proj s U x.2) = _
  rw [add_mul, mul_add, mul_add, hz]
  ring

/-- The component of the inverse splitting algebra map over `U`. -/
def splittingInvApp (proj : O' ⟶ O) (s : O ⟶ O') (hI : KernelIdeal.IsSquareZero proj)
    (U : Cᵒᵖ) :
    (trivSqZeroExt O (KernelIdeal.restrict proj s)).obj.obj U ⟶ O'.obj.obj U :=
  CommRingCat.ofHom
    { toFun := splittingInvApply proj s U
      map_zero' := splittingInvApply_zero proj s U
      map_one' := splittingInvApply_one proj s U
      map_add' := splittingInvApply_add proj s U
      map_mul' := splittingInvApply_mul proj s hI U }

/-- The components of the inverse splitting map commute with restriction. -/
theorem splittingInvApp_naturality (proj : O' ⟶ O) (s : O ⟶ O')
    (hI : KernelIdeal.IsSquareZero proj) {U V : Cᵒᵖ} (rho : U ⟶ V) :
    (trivSqZeroExt O (KernelIdeal.restrict proj s)).obj.map rho ≫
        splittingInvApp proj s hI V =
      splittingInvApp proj s hI U ≫ O'.obj.map rho := by
  ext x
  change s.hom.app V (O.obj.map rho x.1) +
      KernelIdeal.restrictedιApp proj s V ((KernelIdeal.restrict proj s).val.map rho x.2) =
    O'.obj.map rho (s.hom.app U x.1 + KernelIdeal.restrictedιApp proj s U x.2)
  rw [map_add]
  exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom (s.hom.naturality rho) x.1)
    (PresheafOfModules.naturality_apply (KernelIdeal.restrictedι proj s).val rho x.2)

/-- The algebra map `O ⊕ ℐ ⟶ O'` sending `(a, i)` to `s(a) + ι(i)`. -/
def splittingInv (proj : O' ⟶ O) (s : O ⟶ O')
    (hI : KernelIdeal.IsSquareZero proj) :
    trivSqZeroExt O (KernelIdeal.restrict proj s) ⟶ O' :=
  ObjectProperty.homMk
    { app U := splittingInvApp proj s hI U
      naturality {U V} rho := splittingInvApp_naturality proj s hI rho }

/-- The forward splitting map followed by `fst` recovers `proj`. -/
theorem splittingHom_comp_fst (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (hI : KernelIdeal.IsSquareZero proj) :
    splittingHom proj s hs hI ≫ fst O (KernelIdeal.restrict proj s) = proj := by
  ext U x
  rfl

/-- The algebra inclusion followed by the inverse splitting map recovers `s`. -/
theorem splittingInv_comp_inl (proj : O' ⟶ O) (s : O ⟶ O')
    (hI : KernelIdeal.IsSquareZero proj) :
    inl O (KernelIdeal.restrict proj s) ≫ splittingInv proj s hI = s := by
  ext U x
  dsimp [splittingInv, splittingInvApp, splittingInvApply]
  change s.hom.app U x + KernelIdeal.restrictedιApp proj s U 0 = s.hom.app U x
  have hι : KernelIdeal.restrictedιApp proj s U 0 = 0 :=
    ((KernelIdeal.restrictedι proj s).val.app U).hom.map_zero
  rw [hι, add_zero]

/-- The forward splitting map acts by `x ↦ (proj x, x - s(proj x))` on sections. -/
theorem splittingHom_apply (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (hI : KernelIdeal.IsSquareZero proj) (U : Cᵒᵖ) (x : O'.obj.obj U) :
    (splittingHom proj s hs hI).hom.app U x = splittingHomApply proj s hs U x := by
  rfl

/-- The inverse splitting map acts by `(a, i) ↦ s(a) + ι(i)` on sections. -/
theorem splittingInv_apply (proj : O' ⟶ O) (s : O ⟶ O')
    (hI : KernelIdeal.IsSquareZero proj) (U : Cᵒᵖ)
    (x : (trivSqZeroExt O (KernelIdeal.restrict proj s)).obj.obj U) :
    (splittingInv proj s hI).hom.app U x = splittingInvApply proj s U x := by
  rfl

/-- The forward and inverse splitting maps are inverse on the left. -/
theorem splittingHom_comp_splittingInv (proj : O' ⟶ O) (s : O ⟶ O')
    (hs : s ≫ proj = 𝟙 O) (hI : KernelIdeal.IsSquareZero proj) :
    splittingHom proj s hs hI ≫ splittingInv proj s hI = 𝟙 O' := by
  ext U x
  change s.hom.app U (proj.hom.app U x) +
    KernelIdeal.ιApp proj U (splittingHomSnd proj s hs U x) = x
  rw [splittingHomSnd_ιApp]
  abel

/-- The forward and inverse splitting maps are inverse on the right. -/
theorem splittingInv_comp_splittingHom (proj : O' ⟶ O) (s : O ⟶ O')
    (hs : s ≫ proj = 𝟙 O) (hI : KernelIdeal.IsSquareZero proj) :
    splittingInv proj s hI ≫ splittingHom proj s hs hI =
      𝟙 (trivSqZeroExt O (KernelIdeal.restrict proj s)) := by
  ext U x
  have hsec (a : O.obj.obj U) : proj.hom.app U (s.hom.app U a) = a := by
    exact congrArg (fun f : O ⟶ O => f.hom.app U a) hs
  have hz := KernelIdeal.ιApp_mem_sectionIdeal proj U x.2
  change proj.hom.app U (KernelIdeal.ιApp proj U x.2) = 0 at hz
  have hp : proj.hom.app U (splittingInvApply proj s U x) = x.1 := by
    change proj.hom.app U (s.hom.app U x.1 + KernelIdeal.ιApp proj U x.2) = x.1
    rw [map_add, hsec, hz, add_zero]
  apply Prod.ext
  · exact hp
  · apply KernelIdeal.ιApp_injective proj U
    change KernelIdeal.ιApp proj U
      (splittingHomSnd proj s hs U (splittingInvApply proj s U x)) =
        KernelIdeal.ιApp proj U x.2
    rw [splittingHomSnd_ιApp, hp]
    change s.hom.app U x.1 + KernelIdeal.ιApp proj U x.2 - s.hom.app U x.1 = _
    abel

/-- A section of a square-zero ring-sheaf surjection identifies the source with the trivial
square-zero extension of the target by the kernel ideal. -/
def splittingIso (proj : O' ⟶ O) (s : O ⟶ O') (hs : s ≫ proj = 𝟙 O)
    (hI : KernelIdeal.IsSquareZero proj) :
    O' ≅ trivSqZeroExt O (KernelIdeal.restrict proj s) where
  hom := splittingHom proj s hs hI
  inv := splittingInv proj s hI
  hom_inv_id := splittingHom_comp_splittingInv proj s hs hI
  inv_hom_id := splittingInv_comp_splittingHom proj s hs hI

end SheafOfModules.RingedSite.TrivSqZeroExt

export SheafOfModules.RingedSite.TrivSqZeroExt (splittingIso)
