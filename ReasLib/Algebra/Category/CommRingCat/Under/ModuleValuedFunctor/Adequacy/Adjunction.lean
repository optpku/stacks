module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Coreflection.Descent

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor.TensorAdequate

/-- The inclusion is left adjoint to the actual generator-colimit coreflector. -/
noncomputable def inclusion_adjunction (A : CommRingCat.{u}) :
    ObjectProperty.ι (TensorAdequate (A := A)) ⊣ coreflector A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := coreflectorHomEquiv
      homEquiv_naturality_left_symm := coreflectorHomEquiv_naturality_left_symm
      homEquiv_naturality_right := coreflectorHomEquiv_naturality_right }

/-- Existence is a consequence of the specified adjunction data. -/
theorem inclusion_isLeftAdjoint (A : CommRingCat.{u}) :
    (ObjectProperty.ι (TensorAdequate (A := A))).IsLeftAdjoint :=
  (inclusion_adjunction A).isLeftAdjoint

/-- The adjunction recovers the specified colimit counit. -/
@[simp] theorem inclusion_adjunction_counit_app (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled.{u, u} A) :
    (inclusion_adjunction A).counit.app F = q0Counit F := by
  change (𝟙 (Q0 F)) ≫ q0Counit F = q0Counit F
  exact Category.id_comp _

end ModuleValuedFunctor.TensorAdequate
