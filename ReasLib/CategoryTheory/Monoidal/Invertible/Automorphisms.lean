module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import ReasLib.CategoryTheory.Monoidal.Invertible

/-!
# Automorphisms of tensor-invertible objects

The comparison uses the specified `isInvertibleObject.inverse` and `tensorInverseIso`.
Its inverse is the usual left scalar action of automorphisms of the tensor unit.
No braiding or geometric hypotheses are needed.
-/

@[expose] public section

universe v u

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The left scalar action of automorphisms of the tensor unit on an object. -/
def autUnitToAut (X : C) : Aut (𝟙_ C) →* Aut X :=
  (λ_ X).conjAut.toMonoidHom.comp ((tensorRight X).mapAut (𝟙_ C))

/-- The scalar action is natural in the object. -/
@[reassoc]
theorem autUnitToAut_naturality {X Y : C} (f : X ⟶ Y) (β : Aut (𝟙_ C)) :
    f ≫ (autUnitToAut Y β).hom = (autUnitToAut X β).hom ≫ f := by
  change f ≫ (λ_ Y).inv ≫ β.hom ▷ Y ≫ (λ_ Y).hom =
    ((λ_ X).inv ≫ β.hom ▷ X ≫ (λ_ X).hom) ≫ f
  simp only [leftUnitor_inv_naturality_assoc, Category.assoc,
    whisker_exchange_assoc, leftUnitor_naturality]

/-- Tensoring a scalar action on the right gives the scalar action on the tensor product. -/
theorem autUnitToAut_tensor (X Y : C) (β : Aut (𝟙_ C)) :
    (autUnitToAut (X ⊗ Y) β).hom = (autUnitToAut X β).hom ▷ Y := by
  change (λ_ (X ⊗ Y)).inv ≫ β.hom ▷ (X ⊗ Y) ≫ (λ_ (X ⊗ Y)).hom =
    ((λ_ X).inv ≫ β.hom ▷ X ≫ (λ_ X).hom) ▷ Y
  simp [comp_whiskerRight, Category.assoc]

/-- The scalar action on the unit is the given automorphism. -/
@[simp]
theorem autUnitToAut_unit (β : Aut (𝟙_ C)) : autUnitToAut (𝟙_ C) β = β := by
  apply Iso.ext
  change (λ_ (𝟙_ C)).inv ≫ β.hom ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = β.hom
  simp [unitors_equal, unitors_inv_equal]

namespace isInvertibleObject

noncomputable section

variable (X : C) [isInvertibleObject X]

/-- Automorphisms of an invertible object, transported using its specified tensor inverse. -/
def autMulEquivUnit : Aut X ≃* Aut (𝟙_ C) :=
  (Functor.FullyFaithful.autMulEquivOfFullyFaithful
    (Functor.FullyFaithful.ofFullyFaithful (tensorRight (inverse X))) X).trans
      (Aut.autMulEquivOfIso (tensorInverseIso X))

/-- The forward map retains the specified tensor-inverse formula. -/
theorem autMulEquivUnit_apply (α : Aut X) :
    autMulEquivUnit X α =
      (tensorInverseIso X).conjAut ((tensorRight (inverse X)).mapIso α) := by
  apply Iso.ext
  rfl

/-- Applying the comparison to a scalar action recovers the scalar. -/
@[simp]
theorem autMulEquivUnit_autUnitToAut (β : Aut (𝟙_ C)) :
    autMulEquivUnit X (autUnitToAut X β) = β := by
  apply Iso.ext
  rw [autMulEquivUnit_apply, Iso.conjAut_hom, Iso.conj_apply]
  change (tensorInverseIso X).inv ≫ (autUnitToAut X β).hom ▷ inverse X ≫
    (tensorInverseIso X).hom = β.hom
  rw [← autUnitToAut_tensor]
  rw [← autUnitToAut_naturality (tensorInverseIso X).hom β]
  simp

/-- The inverse comparison is precisely left scalar action, without any inverse-object choice. -/
theorem autMulEquivUnit_symm_apply (β : Aut (𝟙_ C)) :
    (autMulEquivUnit X).symm β = autUnitToAut X β := by
  apply (autMulEquivUnit X).injective
  simp

/-- The scalar action recovers an automorphism from its tensor-unit comparison. -/
@[simp]
theorem autUnitToAut_autMulEquivUnit (α : Aut X) :
    autUnitToAut X (autMulEquivUnit X α) = α := by
  rw [← autMulEquivUnit_symm_apply]
  exact (autMulEquivUnit X).symm_apply_apply α

end
end isInvertibleObject

end CategoryTheory.MonoidalCategory
