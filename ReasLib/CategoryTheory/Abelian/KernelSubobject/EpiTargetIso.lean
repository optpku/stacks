module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Target isomorphisms of epimorphisms with the same kernel subobject

This file contains the general Abelian-category construction used when two
epimorphisms with a common source have the same kernel subobject.  The target
isomorphism is built from the native `Abelian.epiDesc` maps in both directions.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u v u' v'

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The canonical target isomorphism between epimorphisms with equal kernel
subobjects. -/
def epiTargetIso {X Y Z : C} (p₁ : X ⟶ Y) (p₂ : X ⟶ Z) [Epi p₁] [Epi p₂]
    (h : kernelSubobject p₁ = kernelSubobject p₂) : Y ≅ Z := by
  have h₁₂ : kernel.ι p₁ ≫ p₂ = 0 := by
    apply (kernelSubobject_factors_iff p₂ _).mp
    rw [← h]
    exact kernelSubobject_factors p₁ _ (kernel.condition _)
  have h₂₁ : kernel.ι p₂ ≫ p₁ = 0 := by
    apply (kernelSubobject_factors_iff p₁ _).mp
    rw [h]
    exact kernelSubobject_factors p₂ _ (kernel.condition _)
  refine
    { hom := Abelian.epiDesc p₁ p₂ h₁₂
      inv := Abelian.epiDesc p₂ p₁ h₂₁
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_epi p₁).mp
    simp only [← Category.assoc, Abelian.comp_epiDesc, Category.comp_id]
  · apply (cancel_epi p₂).mp
    simp only [← Category.assoc, Abelian.comp_epiDesc, Category.comp_id]

@[reassoc (attr := simp)]
theorem epi_comp_epiTargetIso {X Y Z : C} (p₁ : X ⟶ Y) (p₂ : X ⟶ Z) [Epi p₁]
    [Epi p₂] (h : kernelSubobject p₁ = kernelSubobject p₂) :
    p₁ ≫ (epiTargetIso p₁ p₂ h).hom = p₂ := by
  exact Abelian.comp_epiDesc p₁ p₂ (by
    apply (kernelSubobject_factors_iff p₂ _).mp
    rw [← h]
    exact kernelSubobject_factors p₁ _ (kernel.condition _))

/- A source-facing name for the comparison equation. -/
theorem epiTargetIso_spec {X Y Z : C} (p₁ : X ⟶ Y) (p₂ : X ⟶ Z) [Epi p₁]
    [Epi p₂] (h : kernelSubobject p₁ = kernelSubobject p₂) :
    p₁ ≫ (epiTargetIso p₁ p₂ h).hom = p₂ :=
  epi_comp_epiTargetIso p₁ p₂ h

theorem epiTargetIso_hom_eq {X Y Z : C} (p₁ : X ⟶ Y) (p₂ : X ⟶ Z) [Epi p₁]
    [Epi p₂] (h : kernelSubobject p₁ = kernelSubobject p₂) (f : Y ⟶ Z)
    (hf : p₁ ≫ f = p₂) : f = (epiTargetIso p₁ p₂ h).hom := by
  apply (cancel_epi p₁).mp
  rw [hf, epi_comp_epiTargetIso]

theorem epiTargetIso_unique {X Y Z : C} (p₁ : X ⟶ Y) (p₂ : X ⟶ Z) [Epi p₁]
    [Epi p₂] (h : kernelSubobject p₁ = kernelSubobject p₂) (e : Y ≅ Z)
    (he : p₁ ≫ e.hom = p₂) : e = epiTargetIso p₁ p₂ h := by
  apply Iso.ext
  exact epiTargetIso_hom_eq p₁ p₂ h e.hom he

theorem epiTargetIso_inv_eq {X Y Z : C} (p₁ : X ⟶ Y) (p₂ : X ⟶ Z) [Epi p₁]
    [Epi p₂] (h : kernelSubobject p₁ = kernelSubobject p₂) (f : Z ⟶ Y)
    (hf : p₂ ≫ f = p₁) : f = (epiTargetIso p₁ p₂ h).inv := by
  apply (cancel_epi p₂).mp
  rw [hf]
  calc
    p₁ = (p₁ ≫ (epiTargetIso p₁ p₂ h).hom) ≫ (epiTargetIso p₁ p₂ h).inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = p₂ ≫ (epiTargetIso p₁ p₂ h).inv :=
      congrArg (fun k => k ≫ (epiTargetIso p₁ p₂ h).inv)
        (epi_comp_epiTargetIso p₁ p₂ h)

theorem epiTargetIso_self {X Y : C} (p : X ⟶ Y) [Epi p] :
    epiTargetIso p p rfl = Iso.refl Y := by
  apply Iso.ext
  apply (cancel_epi p).mp
  rw [epi_comp_epiTargetIso]
  simp

theorem epiTargetIso_refl {X Y : C} (p : X ⟶ Y) [Epi p] :
    epiTargetIso p p rfl = Iso.refl Y :=
  epiTargetIso_self p

theorem epiTargetIso_symm {X Y Z : C} (p₁ : X ⟶ Y) (p₂ : X ⟶ Z) [Epi p₁]
    [Epi p₂] (h : kernelSubobject p₁ = kernelSubobject p₂) :
    epiTargetIso p₂ p₁ h.symm = (epiTargetIso p₁ p₂ h).symm := by
  apply Iso.ext
  apply (cancel_epi p₂).mp
  calc
    p₂ ≫ (epiTargetIso p₂ p₁ h.symm).hom = p₁ :=
      epi_comp_epiTargetIso p₂ p₁ h.symm
    _ = p₂ ≫ (epiTargetIso p₁ p₂ h).inv := by
      symm
      calc
        p₂ ≫ (epiTargetIso p₁ p₂ h).inv =
            (p₁ ≫ (epiTargetIso p₁ p₂ h).hom) ≫
              (epiTargetIso p₁ p₂ h).inv :=
          (congrArg (fun k => k ≫ (epiTargetIso p₁ p₂ h).inv)
            (epi_comp_epiTargetIso p₁ p₂ h)).symm
        _ = p₁ := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem epiTargetIso_comp {W X Y Z : C} (p₁ : W ⟶ X) (p₂ : W ⟶ Y) (p₃ : W ⟶ Z)
    [Epi p₁] [Epi p₂] [Epi p₃] (h₁₂ : kernelSubobject p₁ = kernelSubobject p₂)
    (h₂₃ : kernelSubobject p₂ = kernelSubobject p₃) :
    epiTargetIso p₁ p₃ (h₁₂.trans h₂₃) =
      epiTargetIso p₁ p₂ h₁₂ ≪≫ epiTargetIso p₂ p₃ h₂₃ := by
  apply Iso.ext
  apply (cancel_epi p₁).mp
  simp

theorem epiTargetIso_trans {W X Y Z : C} (p₁ : W ⟶ X) (p₂ : W ⟶ Y) (p₃ : W ⟶ Z)
    [Epi p₁] [Epi p₂] [Epi p₃] (h₁₂ : kernelSubobject p₁ = kernelSubobject p₂)
    (h₂₃ : kernelSubobject p₂ = kernelSubobject p₃) :
    epiTargetIso p₁ p₃ (h₁₂.trans h₂₃) =
      epiTargetIso p₁ p₂ h₁₂ ≪≫ epiTargetIso p₂ p₃ h₂₃ :=
  epiTargetIso_comp p₁ p₂ p₃ h₁₂ h₂₃

/- The following is the general functorial kernel-subobject lemma used by
base-change constructions.  Its target only has zero morphisms and kernels. -/
theorem kernelSubobject_map_precomp_eq
    {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [HasKernels D] (H : C ⥤ D)
    {M Q₁ Q₂ : C} {P : D} (e : P ⟶ H.obj M)
    (p₁ : M ⟶ Q₁) (p₂ : M ⟶ Q₂) [Epi p₁] [Epi p₂]
    (h : kernelSubobject p₁ = kernelSubobject p₂) :
    kernelSubobject (e ≫ H.map p₁) = kernelSubobject (e ≫ H.map p₂) := by
  have factor {Y Z : C} (p : M ⟶ Y) [Epi p] (q : M ⟶ Z)
      (hpq : kernelSubobject p = kernelSubobject q) :
      ∃ a : Y ⟶ Z, p ≫ a = q := by
    have hk : (kernelSubobject p).arrow ≫ q = 0 := by
      rw [hpq]
      exact kernelSubobject_arrow_comp q
    have hk' : kernel.ι p ≫ q = 0 := by
      rw [← kernelSubobject_arrow' p, Category.assoc, hk, comp_zero]
    exact ⟨Abelian.epiDesc p q hk', Abelian.comp_epiDesc p q hk'⟩
  obtain ⟨a, ha⟩ := factor p₁ p₂ h
  obtain ⟨b, hb⟩ := factor p₂ p₁ h.symm
  have ha' : (e ≫ H.map p₁) ≫ H.map a = e ≫ H.map p₂ := by
    rw [Category.assoc, ← H.map_comp, ha]
  have hb' : (e ≫ H.map p₂) ≫ H.map b = e ≫ H.map p₁ := by
    rw [Category.assoc, ← H.map_comp, hb]
  apply le_antisymm
  · apply le_kernelSubobject
    rw [← ha', ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]
  · apply le_kernelSubobject
    rw [← hb', ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]

end CategoryTheory.Abelian

