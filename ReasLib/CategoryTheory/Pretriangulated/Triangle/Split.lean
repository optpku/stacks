module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Split Distinguished Triangles

@stack 05QT

This leaf records the elementary split-triangle consequences that are not
already packaged by Mathlib's binary-biproduct triangle API.
-/

open CategoryTheory
open CategoryTheory.Limits

universe v u

namespace CategoryTheory.Pretriangulated.SplitTriangle

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [CategoryTheory.Pretriangulated D]

/-- Lemma 13.4.11 (1): the second morphism of a distinguished triangle is split epic when its
third morphism vanishes. -/
@[stacks 05QT]
theorem isSplitEpi₂_of_mor₃_eq_zero {T : CategoryTheory.Pretriangulated.Triangle D}
    (hT : T ∈ distTriang D) (hzero : T.mor₃ = 0) :
    IsSplitEpi T.mor₂ := by
  letI := T.epi₂ hT hzero
  exact isSplitEpi_of_epi T.mor₂

/-- Lemma 13.4.11 (2): a chosen right inverse to the second morphism of a distinguished triangle
gives the canonical biproduct isomorphism from its first and third vertices. -/
@[stacks 05QT]
theorem isIso_biprodDesc_of_rightInverse₂ {T : CategoryTheory.Pretriangulated.Triangle D}
    (hT : T ∈ distTriang D) (s : T.obj₃ ⟶ T.obj₂) (hs : s ≫ T.mor₂ = 𝟙 T.obj₃) :
    IsIso (biprod.desc T.mor₁ s) := by
  have hzero : T.mor₃ = 0 := by
    calc
      T.mor₃ = (s ≫ T.mor₂) ≫ T.mor₃ := by rw [hs, Category.id_comp]
      _ = 0 := by rw [Category.assoc, comp_distTriang_mor_zero₂₃ _ hT, comp_zero]
  let φ : binaryBiproductTriangle T.obj₁ T.obj₃ ⟶ T :=
    { hom₁ := 𝟙 _
      hom₂ := biprod.desc T.mor₁ s
      hom₃ := 𝟙 _
      comm₁ := by
        change biprod.inl ≫ biprod.desc T.mor₁ s = (𝟙 T.obj₁) ≫ T.mor₁
        rw [biprod.inl_desc, Category.id_comp]
      comm₂ := by
        change biprod.snd ≫ (𝟙 T.obj₃) = biprod.desc T.mor₁ s ≫ T.mor₂
        apply biprod.hom_ext'
        · simp only [Category.comp_id, ← Category.assoc, biprod.inl_snd,
            biprod.inl_desc, comp_distTriang_mor_zero₁₂ _ hT]
        · simp only [Category.comp_id, ← Category.assoc, biprod.inr_snd,
            biprod.inr_desc, hs]
      comm₃ := by
        change (0 : T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) ≫ (shiftFunctor D 1).map (𝟙 T.obj₁) =
          (𝟙 T.obj₃) ≫ T.mor₃
        rw [zero_comp, Category.id_comp, hzero] }
  exact isIso₂_of_isIso₁₃ φ
    (binaryBiproductTriangle_distinguished _ _) hT
    (by change IsIso (𝟙 T.obj₁); infer_instance)
    (by change IsIso (𝟙 T.obj₃); infer_instance)

/-- If the middle arrow vanishes, inverse rotation splits the first vertex as
the shifted third vertex and the second vertex. The shift is `-1`. -/
theorem nonempty_iso_biprod_of_mor₂_eq_zero
    {T : CategoryTheory.Pretriangulated.Triangle D}
    (hT : T ∈ distTriang D) (hzero : T.mor₂ = 0) :
    Nonempty (T.obj₁ ≅ T.obj₃⟦(-1 : ℤ)⟧ ⊞ T.obj₂) := by
  obtain ⟨e, _, _⟩ := exists_iso_binaryBiproduct_of_distTriang T.invRotate
    (inv_rot_of_distTriang _ hT) (by simp [Triangle.invRotate, hzero])
  exact ⟨e⟩

end CategoryTheory.Pretriangulated.SplitTriangle
