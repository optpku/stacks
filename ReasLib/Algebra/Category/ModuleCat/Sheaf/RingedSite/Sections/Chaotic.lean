module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sections.BaseChange
public import ReasLib.Algebra.Category.Ring.Presheaf.Flat
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre.NaturalTransformation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change on a chaotic ringed site

Evaluation is exact on a chaotic site.  Consequently the presheaf-owned base-change source is
exact along flat restriction maps, and the isomorphism locus of all base-change comparisons is a
weak Serre class.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Presheaf

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.Chaotic.BaseChange

variable {C : Type u} [Category.{v} C]
variable (O : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]

/-- On the chaotic topology, forgetting the sheaf condition has the explicit inverse
which equips every module presheaf with its automatic sheaf condition. -/
def presheafEquivalence :
    ringedSiteModuleCategory.{u, v, max w z, w} (⊥ : GrothendieckTopology C) O ≌
      PresheafOfModules.{max w z} (ringPresheafOfComm O.obj) where
  functor := SheafOfModules.RingedSite.BaseChange.forget O
  inverse :=
    { obj := fun M ↦ ⟨M, Presheaf.isSheaf_bot M.presheaf⟩
      map := fun f ↦ ⟨f⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- Lemma 18.24.3 (0GZN): evaluation at an object is exact for module sheaves on the chaotic
topology. -/
@[stacks 0GZN "exactness of evaluation on a chaotic site"]
theorem evaluation_exact (U : C) :
    exactFunctor
      (ringedSiteModuleCategory.{u, v, max w z, w}
        (⊥ : GrothendieckTopology C) O)
      (ModuleCat.{max w z} (O.obj.obj (Opposite.op U)))
      (SheafOfModules.RingedSite.BaseChange.evaluation O U) := by
  letI : (SheafOfModules.RingedSite.BaseChange.forget.{u, v, w, z} O).IsEquivalence :=
    (presheafEquivalence.{u, v, w, z} O).isEquivalence_functor
  rw [exactFunctor_iff]
  exact ⟨Limits.comp_preservesFiniteLimits
      (SheafOfModules.RingedSite.BaseChange.forget O)
      (PresheafOfModules.evaluation.{max w z} (ringPresheafOfComm O.obj) (Opposite.op U)),
    Limits.comp_preservesFiniteColimits
      (SheafOfModules.RingedSite.BaseChange.forget O)
      (PresheafOfModules.evaluation.{max w z} (ringPresheafOfComm O.obj) (Opposite.op U))⟩

-- The usual monoidal-category criterion fixes the module universe to the ring universe.
-- The elementwise flatness criterion instead works in the required larger module universe.
private theorem extendScalars_exact {A B : Type w} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.Flat) :
    exactFunctor (ModuleCat.{max w z} A) (ModuleCat.{max w z} B)
      (ModuleCat.extendScalars.{w, w, max w z} f) := by
  letI := f.toAlgebra
  letI : Module.Flat A B := hf
  apply ((Functor.exact_tfae (ModuleCat.extendScalars.{w, w, max w z} f)).out 1 3).mp
  intro S hS
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  change Function.Exact (S.f.hom.lTensor B) (S.g.hom.lTensor B)
  exact Module.Flat.lTensor_exact B hS

/-- Lemma 18.24.4 (0GZP): base change along a flat restriction map is exact on a chaotic
site. -/
@[stacks 0GZP "exact base change on sections"]
theorem functor_exact_of_flat {U V : C} (f : U ⟶ V)
    (hf : CommRingCat.flat (O.obj.map f.op)) :
    exactFunctor
      (ringedSiteModuleCategory.{u, v, max w z, w}
        (⊥ : GrothendieckTopology C) O)
      (ModuleCat.{max w z} (O.obj.obj (Opposite.op U)))
      (SheafOfModules.RingedSite.BaseChange.functor O f) := by
  letI : Limits.PreservesFiniteLimits
      (SheafOfModules.RingedSite.BaseChange.evaluation.{u, v, w, z} O V) :=
    (evaluation_exact.{u, v, w, z} O V).1
  letI : Limits.PreservesFiniteColimits
      (SheafOfModules.RingedSite.BaseChange.evaluation.{u, v, w, z} O V) :=
    (evaluation_exact.{u, v, w, z} O V).2
  let h := extendScalars_exact.{w, z} ((O.obj.map f.op).hom) hf
  letI : Limits.PreservesFiniteLimits
      (ModuleCat.extendScalars.{w, w, max w z} ((O.obj.map f.op).hom)) := h.1
  letI : Limits.PreservesFiniteColimits
      (ModuleCat.extendScalars.{w, w, max w z} ((O.obj.map f.op).hom)) := h.2
  change exactFunctor _ _ (SheafOfModules.RingedSite.BaseChange.evaluation O V ⋙
    ModuleCat.extendScalars.{w, w, max w z} ((O.obj.map f.op).hom))
  rw [exactFunctor_iff]
  exact ⟨Limits.comp_preservesFiniteLimits _ _, Limits.comp_preservesFiniteColimits _ _⟩

section WeakSerre

variable [HasSheafify (⊥ : GrothendieckTopology C) AddCommGrpCat.{max w z}]
variable [(⊥ : GrothendieckTopology C).WEqualsLocallyBijective
  AddCommGrpCat.{max w z}]

/-- Lemma 18.24.4 (0GZP): if the coefficient presheaf has flat restriction maps, its
base-change-compatible module sheaves form a weak Serre class on the chaotic topology. -/
@[stacks 0GZP "base-change-compatible weak Serre class"]
theorem compatible_isWeakSerreClass [Restriction.Flat O.obj] :
    ObjectProperty.IsWeakSerreClass
      (SheafOfModules.RingedSite.BaseChange.compatible O) := by
  have h (U V : C) (f : U ⟶ V) : ObjectProperty.IsWeakSerreClass
      (ObjectProperty.isIsoApp (SheafOfModules.RingedSite.BaseChange.natTrans.{u, v, w, z} O f)) :=
    ObjectProperty.isIsoApp_isWeakSerreClass _
      (functor_exact_of_flat O f (Restriction.Flat.map f.op)) (evaluation_exact O U)
  have heq : SheafOfModules.RingedSite.BaseChange.compatible.{u, v, w, z} O =
      ⨅ (U : C) (V : C) (f : U ⟶ V),
        ObjectProperty.isIsoApp (SheafOfModules.RingedSite.BaseChange.natTrans O f) := by
    funext M
    apply propext
    simp only [iInf_apply, iInf_Prop_eq]
    change (∀ ⦃X Y : Cᵒᵖ⦄ (f : X ⟶ Y),
      IsIso (PresheafOfModules.BaseChange.map O.obj M.val f)) ↔
      ∀ (U V : C) (f : U ⟶ V),
        IsIso (SheafOfModules.RingedSite.BaseChange.map O M f)
    exact ⟨fun h U V f ↦ h f.op, fun h X Y f ↦ h Y.unop X.unop f.unop⟩
  rw [heq]
  letI := h
  infer_instance

attribute [instance] compatible_isWeakSerreClass

end WeakSerre

end SheafOfModules.RingedSite.Chaotic.BaseChange
