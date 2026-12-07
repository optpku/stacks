module

public import ReasLib.CategoryTheory.Abelian.Extension.BaerSum
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

@[expose] public section

/-!
# The Ext-One Class of a Fixed-Endpoint Extension

This module connects the endpoint-fixed quotient `ExtensionClass A B` with the canonical
degree-one derived-category object `Ext B A 1`.  Pullback and pushout are expressed as the
standard contravariant and covariant endpoint actions on `Ext`.
-/

namespace CategoryTheory

universe w v u

open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {A B : C}

namespace Extension

variable {S T : Extension A B}
variable {A' B' : C}

/-- The canonical degree-one `Ext` class of a fixed-endpoint short exact extension. -/
@[stacks 010L "Ext-one class of a fixed-endpoint extension"]
noncomputable abbrev extClass (S : Extension A B) : Ext B A 1 :=
  S.shortExact.extClass

/-- Isomorphic fixed-endpoint extensions determine equal canonical `Ext¹` classes. -/
theorem extClass_eq_of_isIsomorphic (h : IsIsomorphic S T) :
    S.extClass = T.extClass := by
  obtain ⟨e⟩ := h
  simpa only [Hom.toShortComplex, Ext.comp_mk₀_id, Ext.mk₀_id_comp] using
    S.shortExact.extClass_naturality T.shortExact e.hom.toShortComplex

/-- An extension whose quotient morphism has a section represents zero in `Ext¹`. -/
theorem extClass_eq_zero_of_section (S : Extension A B) (s : B ⟶ S.E)
    (hs : s ≫ S.g = 𝟙 B) : S.extClass = 0 := by
  have h := congrArg (fun e : Ext S.E A 1 => (Ext.mk₀ s).comp e (zero_add 1))
    S.shortExact.comp_extClass
  simpa [Ext.mk₀_comp_mk₀_assoc, hs] using h

/-- The `Ext¹` class of a pullback extension is precomposition in the first variable. -/
@[simp]
theorem pullback_extClass (u : B' ⟶ B) (S : Extension A B) :
    (pullback u S).shortExact.extClass =
      (Ext.mk₀ u).precomp A (zero_add 1) S.shortExact.extClass := by
  let φ : (pullback u S).toShortComplex ⟶ S.toShortComplex :=
    { τ₁ := 𝟙 A
      τ₂ := Limits.pullback.snd u S.g
      τ₃ := u
      comm₁₂ := by simpa only [pullback, toShortComplex, Category.id_comp] using
        (pullbackInclusion_comp_snd u S).symm
      comm₂₃ := Limits.pullback.condition.symm }
  simpa [φ] using (pullback u S).shortExact.extClass_naturality S.shortExact φ

/-- The `Ext¹` class of a pushout extension is postcomposition in the second variable. -/
@[simp]
theorem pushout_extClass (a : A ⟶ A') (S : Extension A B) :
    (pushout a S).shortExact.extClass =
      (Ext.mk₀ a).postcomp B (add_zero 1) S.shortExact.extClass := by
  let φ : S.toShortComplex ⟶ (pushout a S).toShortComplex :=
    { τ₁ := a
      τ₂ := Limits.pushout.inr a S.f
      τ₃ := 𝟙 B
      comm₁₂ := Limits.pushout.condition
      comm₂₃ := by simpa only [pushout, toShortComplex, Category.comp_id] using
        pushoutInr_comp_projection a S }
  simpa [φ] using (S.shortExact.extClass_naturality (pushout a S).shortExact φ).symm

/-- The `Ext¹` class of a Baer sum is the sum of the two extension classes. -/
@[simp]
theorem baerSum_extClass (S T : Extension A B) :
    (baerSum S T).shortExact.extClass = S.shortExact.extClass + T.shortExact.extClass := by
  let E := biprodExtension S T
  have hS : E.shortExact.extClass.comp (Ext.mk₀ Limits.biprod.fst) (add_zero 1) =
      (Ext.mk₀ Limits.biprod.fst).comp S.extClass (zero_add 1) := by
    apply E.shortExact.extClass_naturality S.shortExact
      { τ₁ := Limits.biprod.fst
        τ₂ := Limits.biprod.fst
        τ₃ := Limits.biprod.fst
        comm₁₂ := by simp [E, biprodExtension]
        comm₂₃ := by simp [E, biprodExtension] }
  have hT : E.shortExact.extClass.comp (Ext.mk₀ Limits.biprod.snd) (add_zero 1) =
      (Ext.mk₀ Limits.biprod.snd).comp T.extClass (zero_add 1) := by
    apply E.shortExact.extClass_naturality T.shortExact
      { τ₁ := Limits.biprod.snd
        τ₂ := Limits.biprod.snd
        τ₃ := Limits.biprod.snd
        comm₁₂ := by simp [E, biprodExtension]
        comm₂₃ := by simp [E, biprodExtension] }
  have hsum : Limits.biprod.desc (𝟙 A) (𝟙 A) =
      (Limits.biprod.fst + Limits.biprod.snd : Limits.biprod A A ⟶ A) := by
    ext <;> simp
  change (pushout _ (pullback _ E)).shortExact.extClass = _
  rw [pushout_extClass, pullback_extClass]
  change ((Ext.mk₀ (Limits.biprod.lift (𝟙 B) (𝟙 B))).comp E.shortExact.extClass
    (zero_add 1)).comp (Ext.mk₀ (Limits.biprod.desc (𝟙 A) (𝟙 A))) (add_zero 1) = _
  rw [hsum, Ext.mk₀_add, Ext.comp_add]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, hS, hT]
  simp

end Extension

namespace ExtensionClass

variable {A' B' : C}

/-- The canonical bridge from endpoint-fixed extension classes to `Ext¹(B, A)`. -/
@[stacks 010L "extension-class to Ext-one bridge"]
noncomputable def toExt : ExtensionClass A B → Ext B A 1 :=
  _root_.Quotient.lift (fun S ↦ S.extClass) fun _ _ h ↦
    Extension.extClass_eq_of_isIsomorphic h

/-- The canonical `Ext¹` bridge computes on an extension representative. -/
@[simp]
theorem toExt_mk (S : Extension A B) :
    toExt (⟦S⟧ : ExtensionClass A B) = S.extClass := by
  rfl

/-- Pullback of extension classes is precomposition in the first variable of `Ext¹`. -/
@[simp]
theorem toExt_pullback (u : B' ⟶ B) (xi : ExtensionClass A B) :
    toExt (pullback u xi) = (Ext.mk₀ u).precomp A (zero_add 1) (toExt xi) := by
  refine Quotient.inductionOn xi ?_
  intro S
  exact Extension.pullback_extClass u S

/-- Pushout of extension classes is postcomposition in the second variable of `Ext¹`. -/
@[simp]
theorem toExt_pushout (a : A ⟶ A') (xi : ExtensionClass A B) :
    toExt (pushout a xi) = (Ext.mk₀ a).postcomp B (add_zero 1) (toExt xi) := by
  refine Quotient.inductionOn xi ?_
  intro S
  exact Extension.pushout_extClass a S

/-- The split extension class maps to zero in `Ext¹`. -/
@[simp]
theorem toExt_zero : toExt (0 : ExtensionClass A B) = 0 := by
  exact Extension.extClass_eq_zero_of_section (Extension.split A B)
    Limits.biprod.inr (by simp [Extension.split])

/-- The canonical `Ext¹` bridge preserves negation. -/
@[simp]
theorem toExt_neg (xi : ExtensionClass A B) : toExt (-xi) = -toExt xi := by
  refine Quotient.inductionOn xi ?_
  intro S
  change (Extension.pushout (-𝟙 A) S).shortExact.extClass = -S.extClass
  rw [Extension.pushout_extClass]
  simp [Ext.postcomp]

/-- The canonical `Ext¹` bridge takes Baer sums to addition. -/
@[simp]
theorem toExt_baerSum (xi eta : ExtensionClass A B) :
    toExt (baerSum xi eta) = toExt xi + toExt eta := by
  refine Quotient.inductionOn₂ xi eta ?_
  intro S T
  exact Extension.baerSum_extClass S T

/-- The canonical `Ext¹` bridge preserves the chosen addition on extension classes. -/
@[simp]
theorem toExt_add (xi eta : ExtensionClass A B) :
    toExt (xi + eta) = toExt xi + toExt eta := by
  exact toExt_baerSum xi eta

end ExtensionClass

end

end CategoryTheory
