module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection

/-!
# Stalkwise regularity of sections

This file defines pointwise regularity of module sections and characterizes regular global
functions on a ringed space by their germs in every stalk.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

/-- A section is regular at `x` when multiplication by its germ is injective on the stalk. -/
def IsRegularSectionAt (ℒ : X.Modules) (s : ℒ.sections) (x : X) : Prop :=
  Function.Injective ((moduleStalkHom x (regularSectionHom ℒ s)).hom)

/-- Regularity at a point is precisely injectivity of the induced stalk-module map. -/
theorem isRegularSectionAt_iff_injective (ℒ : X.Modules) (s : ℒ.sections) (x : X) :
    IsRegularSectionAt ℒ s x ↔
      Function.Injective ((moduleStalkHom x (regularSectionHom ℒ s)).hom) := Iff.rfl

/-- Regularity of a section of any module sheaf can be tested on stalks. -/
theorem isRegularSection_iff_forall_isRegularSectionAt
    (ℒ : X.Modules) (s : ℒ.sections) :
    IsRegularSection ℒ s ↔ ∀ x : X, IsRegularSectionAt ℒ s x := by
  rw [isRegularSection_iff_mono]
  constructor
  · intro h x
    letI := h
    letI : Limits.PreservesFiniteLimits (stalkModuleFunctor x) :=
      SheafOfModules.stalkFunctorOfCommRing_preservesFiniteLimits X.sheaf x
    exact (ModuleCat.mono_iff_injective _).mp
      (preserves_mono_of_preservesLimit (stalkModuleFunctor x)
        (regularSectionHom ℒ s))
  · intro h
    haveI : Mono ((SheafOfModules.toSheaf X.ringCatSheaf).map
        (regularSectionHom ℒ s)) := by
      apply (TopCat.Presheaf.mono_iff_stalk_mono _).mpr
      intro x
      exact (AddCommGrpCat.mono_iff_injective _).mpr (h x)
    exact (SheafOfModules.toSheaf X.ringCatSheaf).mono_of_mono_map inferInstance

/-- Multiplication by a global function is monic exactly when it is injective on every open. -/
theorem isRegularStructureSection_iff_forall_isSMulRegular
    (f : X.presheaf.obj (op ⊤)) :
    IsRegularSection (SheafOfModules.unit X.ringCatSheaf)
        ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
          (globalSectionMul f (SheafOfModules.unit X.ringCatSheaf))) ↔
      ∀ U : TopologicalSpace.Opens X,
        IsSMulRegular (X.presheaf.obj (op U))
          (X.presheaf.map (TopologicalSpace.Opens.leTop U).op f) := by
  change Mono ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.symm
    ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
      (globalSectionMul f (SheafOfModules.unit X.ringCatSheaf)))) ↔ _
  rw [Equiv.symm_apply_apply]
  constructor
  · intro h U
    letI := h
    exact (ModuleCat.mono_iff_injective _).mp
      (preserves_mono_of_preservesLimit
        (SheafOfModules.evaluation X.ringCatSheaf (op U))
        (globalSectionMul f (SheafOfModules.unit X.ringCatSheaf)))
  · intro h
    constructor
    intro M g k hgk
    ext U a
    apply h U.unop
    exact DFunLike.congr_fun
      (congrArg (fun t => (t.val.app U).hom) hgk) a

/-- A germ of a restricted global function is its global germ. -/
theorem germ_restrict_globalSection
    (f : X.presheaf.obj (op ⊤)) (U : TopologicalSpace.Opens X)
    (x : X) (hx : x ∈ U) :
    X.presheaf.germ U x hx
        (X.presheaf.map (TopologicalSpace.Opens.leTop U).op f) =
      X.presheaf.germ ⊤ x (Set.mem_univ x) f :=
  X.presheaf.germ_res_apply (TopologicalSpace.Opens.leTop U) x hx f

/-- A global function is a regular section of the structure module exactly when its germ acts
regularly on every stalk ring. -/
theorem isRegularStructureSection_iff_stalkwise
    (f : X.presheaf.obj (op ⊤)) :
    IsRegularSection (SheafOfModules.unit X.ringCatSheaf)
        ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
          (globalSectionMul f (SheafOfModules.unit X.ringCatSheaf))) ↔
      ∀ x : X,
        IsSMulRegular (X.presheaf.stalk x)
          (X.presheaf.germ ⊤ x (Set.mem_univ x) f) := by
  rw [isRegularStructureSection_iff_forall_isSMulRegular]
  constructor
  · intro h x a b hab
    obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq a
    obtain ⟨V, hxV, b, rfl⟩ := X.presheaf.exists_germ_eq b
    have hm (W : TopologicalSpace.Opens X) (hxW : x ∈ W)
        (c : X.presheaf.obj (op W)) :
        X.presheaf.germ ⊤ x (Set.mem_univ x) f * X.presheaf.germ W x hxW c =
          X.presheaf.germ W x hxW
            (X.presheaf.map (TopologicalSpace.Opens.leTop W).op f * c) := by
      rw [map_mul, germ_restrict_globalSection]
    simp only [smul_eq_mul] at hab
    rw [hm U hxU a, hm V hxV b] at hab
    obtain ⟨W, hxW, iU, iV, heq⟩ := X.presheaf.germ_eq x hxU hxV _ _ hab
    have hres (T : TopologicalSpace.Opens X) (i : W ⟶ T) :
        X.presheaf.map i.op
          (X.presheaf.map (TopologicalSpace.Opens.leTop T).op f) =
            X.presheaf.map (TopologicalSpace.Opens.leTop W).op f := by
      rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
      rfl
    simp only [map_mul, hres] at heq
    have heq' := h W heq
    simpa only [TopCat.Presheaf.germ_res_apply] using
      congrArg (X.presheaf.germ W x hxW) heq'
  · intro h U a b hab
    apply TopCat.Presheaf.section_ext X.sheaf U a b
    intro x hx
    change X.presheaf.germ U x hx a = X.presheaf.germ U x hx b
    apply h x
    simp only [smul_eq_mul]
    have heq := congrArg (X.presheaf.germ U x hx) hab
    simpa only [smul_eq_mul, map_mul, germ_restrict_globalSection] using heq

end AlgebraicGeometry.RingedSpace
