module

public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.Monoidal
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.QuasiIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor compatibility of K-flat quasi-isomorphisms

@stack 0FPB

This leaf adds the monoidal denominator-system condition to restricted quasi-isomorphisms of
K-flat homotopy objects. Clients that only need K-flat resolutions can import the lighter
`KFlat.QuasiIso` leaf.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.HomotopyCategory.KFlat

section Condition

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
variable [HasBinaryBiproducts C] [MonoidalCategory C] [SymmetricCategory C]
variable [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [CategoryWithHomology C]
variable [Koszul.TensorDescends (C := C)]

/-- The proposition that restricted quasi-isomorphisms of K-flat objects are stable under the
tensor product. -/
@[stacks 0FPB "tensor-descends condition"]
abbrev TensorDescends : Prop := (quasiIso (C := C)).IsMonoidal

end Condition

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C]
variable [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [Koszul.TensorDescends (C := C)]

/-- Restricted quasi-isomorphisms of K-flat objects are stable under tensor products.
The abelian hypothesis supplies the acyclic-cone criterion. This is a theorem rather than an
instance so the structural interface can still be used independently of that criterion. -/
@[stacks 0FPB "K-flat quasi-isomorphisms are monoidal"]
theorem quasiIsoIsMonoidal : TensorDescends (C := C) := by
  have right : ∀ {X₁ X₂ : HomotopyCategory C (up ℤ)} (f : X₁ ⟶ X₂),
      HomotopyCategory.quasiIso C (up ℤ) f →
      ∀ (Y : HomotopyCategory C (up ℤ)), HomotopyCategory.IsKFlat Y →
        HomotopyCategory.quasiIso C (up ℤ) (f ▷ Y) := by
    intro X₁ X₂ f hf Y hY
    obtain ⟨X₁, rfl⟩ := HomotopyCategory.quotient_obj_surjective X₁
    obtain ⟨X₂, rfl⟩ := HomotopyCategory.quotient_obj_surjective X₂
    obtain ⟨Y, rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient C (up ℤ)).map_surjective f
    haveI : QuasiIso f := (HomotopyCategory.quotient_map_mem_quasiIso_iff f).mp hf
    have ht := _root_.CochainComplex.IsKFlat.quasiIso_tensorHom_left hY f
    have hq := (HomotopyCategory.quotient_map_mem_quasiIso_iff
      (HomologicalComplex.tensorHom f (𝟙 Y))).mpr ht
    change HomotopyCategory.quasiIso C (up ℤ)
      ((HomotopyCategory.quotient C (up ℤ)).map (f ▷ Y)) at hq
    rw [Functor.Monoidal.map_whiskerRight] at hq
    simpa only [MorphismProperty.cancel_left_of_respectsIso,
      MorphismProperty.cancel_right_of_respectsIso] using hq
  refine { toIsMultiplicative := inferInstance, whiskerLeft := ?_, whiskerRight := ?_ }
  · intro X Y₁ Y₂ g hg
    change HomotopyCategory.quasiIso C (up ℤ) (X.obj ◁ g.hom)
    have h := right g.hom hg X.obj X.property
    have h' := MorphismProperty.RespectsIso.precomp
      (HomotopyCategory.quasiIso C (up ℤ)) (β_ X.obj Y₁.obj).hom _ h
    rw [← BraidedCategory.braiding_naturality_right] at h'
    simpa only [MorphismProperty.cancel_right_of_respectsIso] using h'
  · intro X₁ X₂ f hf Y
    exact right f.hom hf Y.obj Y.property

end CategoryTheory.HomotopyCategory.KFlat
