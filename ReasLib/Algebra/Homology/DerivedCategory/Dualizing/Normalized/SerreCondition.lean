module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.DualizingModule
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable (C : CanonicalClosedPresentation (A := A))
variable (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalNormalizedDualizingComplex C)

/-- The dualizing module of a normalized dualizing complex satisfies Serre's
condition `(S₂)`. -/
theorem dualizingModuleSerreConditionSTwo :
    Module.SerreConditionS A (dualizingModule C ω hω) 2 := sorry

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end
