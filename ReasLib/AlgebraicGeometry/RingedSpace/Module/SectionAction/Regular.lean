module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.SectionAction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Regular local-section actions on module sheaves

This file characterizes monicity of a local-section action by regularity of its germs on the
canonical stalk modules.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

/-- Monicity of a local action is detected by its prescribed sectionwise scalar maps. -/
theorem sectionAction_mono_iff_sectionwise
    (M : X.Modules) (U : Opens X) (s : X.presheaf.obj (op U)) :
    Mono (SheafOfModules.sectionAction X.sheaf M U s) ↔
      ∀ (W : Opens X) (j : W ⟶ U),
        Function.Injective (fun t : M.val.obj (op W) ↦ X.presheaf.map j.op s • t) := by
  constructor
  · intro h W j
    letI := h
    exact (ModuleCat.mono_iff_injective
      ((SheafOfModules.sectionAction X.sheaf M U s).val.app (op (Over.mk j)))).mp
        (inferInstanceAs (Mono ((SheafOfModules.evaluation _ (op (Over.mk j))).map
          (SheafOfModules.sectionAction X.sheaf M U s))))
  · intro h
    constructor
    intro N a b e
    ext V t
    apply h V.unop.left V.unop.hom
    exact congrArg (fun z ↦ (z.val.app V) t) e

set_option backward.isDefEq.respectTransparency false in
/-- Sectionwise regularity of a local scalar is equivalent to regularity of all its germs.
This proof uses additive stalks directly, without a stalkwise exactness certificate. -/
theorem sectionwise_smul_injective_iff_germ_regular
    (M : X.Modules) (U : Opens X) (s : X.presheaf.obj (op U)) :
    (∀ (W : Opens X) (j : W ⟶ U),
      Function.Injective (fun t : M.val.obj (op W) ↦ X.presheaf.map j.op s • t)) ↔
      ∀ (x : X) (hx : x ∈ U),
        IsSMulRegular ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.val.presheaf x)
          (X.presheaf.germ U x hx s) := by
  constructor
  · intro h x hx
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro m hm
    obtain ⟨W, hWU, hxW, t, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq M.val.presheaf m hx
    let t : M.val.obj (op W) := t
    have he : TopCat.Presheaf.germ M.val.presheaf W x hxW
        (X.presheaf.map (homOfLE hWU).op s • t) =
        TopCat.Presheaf.germ M.val.presheaf W x hxW 0 := by
      rw [PresheafOfModules.germ_smul (R := X.presheaf) M.val,
        TopCat.Presheaf.germ_res_apply, hm, map_zero]
    obtain ⟨V, hxV, j, k, he⟩ := TopCat.Presheaf.germ_eq M.val.presheaf x hxW hxW _ _ he
    have hz : M.val.map j.op t = 0 := by
      apply h V (j ≫ homOfLE hWU)
      calc
        X.presheaf.map (j ≫ homOfLE hWU).op s • M.val.map j.op t =
            X.presheaf.map j.op (X.presheaf.map (homOfLE hWU).op s) • M.val.map j.op t := by
          rw [op_comp, Functor.map_comp]
          rfl
        _ = M.val.map j.op (X.presheaf.map (homOfLE hWU).op s • t) :=
          (M.val.map_smul j.op _ t).symm
        _ = M.val.map k.op 0 := he
        _ = X.presheaf.map (j ≫ homOfLE hWU).op s • (0 : M.val.obj (op V)) := by
          rw [map_zero, smul_zero]
    calc
      TopCat.Presheaf.germ M.val.presheaf W x hxW t =
          TopCat.Presheaf.germ M.val.presheaf V x hxV (M.val.map j.op t) :=
        (TopCat.Presheaf.germ_res_apply M.val.presheaf j x hxV t).symm
      _ = 0 := by rw [hz, map_zero]
  · intro h W j a b e
    apply TopCat.Presheaf.section_ext ⟨M.val.presheaf, M.isSheaf⟩ W a b
    intro x hx
    have ha := PresheafOfModules.germ_smul (R := X.presheaf) M.val x W hx
      (X.presheaf.map j.op s) a
    have hb := PresheafOfModules.germ_smul (R := X.presheaf) M.val x W hx
      (X.presheaf.map j.op s) b
    rw [TopCat.Presheaf.germ_res_apply] at ha hb
    exact h x (j.le hx)
      (ha.symm.trans ((congrArg (fun t : M.val.obj (op W) ↦
        TopCat.Presheaf.germ M.val.presheaf W x hx t) e).trans hb))


/-- Multiplication by a local section is monic exactly when each of its germs acts regularly on
the corresponding stalk module. -/
@[stacks 0GT5 "local-section regularity"]
theorem sectionAction_mono_iff
    (M : X.Modules) (U : Opens X) (s : X.presheaf.obj (op U)) :
    Mono (SheafOfModules.sectionAction X.sheaf M U s) ↔
      ∀ (x : X) (hx : x ∈ U),
        IsSMulRegular (stalkModuleCat M x) (X.presheaf.germ U x hx s) :=
  (sectionAction_mono_iff_sectionwise M U s).trans
    (sectionwise_smul_injective_iff_germ_regular M U s)

end AlgebraicGeometry.RingedSpace
