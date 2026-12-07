module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Dualizing

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

#check
  (AlgebraicGeometry.RingedSpace.ModuleDerived.IsDualizingComplex :
    ∀ {X : RingedSpace.{u}} (K : RingedSpace.ModuleDerived X)
      [MonoidalCategory (RingedSpace.ModuleDerived X)]
      (H : MonoidalClosed (RingedSpace.ModuleDerived X)), Prop)

#check
  (AlgebraicGeometry.RingedSpace.ModuleDerived.IsDualizingComplex.ofConditions :
    ∀ {X : RingedSpace.{u}} {K : RingedSpace.ModuleDerived X}
      [M : MonoidalCategory (RingedSpace.ModuleDerived X)]
      {H : MonoidalClosed (RingedSpace.ModuleDerived X)},
      (∃ (h₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X)
        (h₁ : @RingedSpace.ModuleDerived.KFlat.TensorDescends X h₀)
        (h₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X),
        M = @RingedSpace.ModuleDerived.monoidalCategory X h₀ h₁ h₂) →
      K.IsPseudoCoherent → DerivedCategory.HasFiniteInjectiveDimension K →
        IsIso (@MonoidalClosed.curry' (RingedSpace.ModuleDerived X) _ _ K K
          (H.closed K) (𝟙 K)) →
        AlgebraicGeometry.RingedSpace.ModuleDerived.IsDualizingComplex K H)

#check
  (AlgebraicGeometry.RingedSpace.ModuleDerived.isDualizingComplex_iff :
    ∀ {X : RingedSpace.{u}} (K : RingedSpace.ModuleDerived X)
      [M : MonoidalCategory (RingedSpace.ModuleDerived X)]
      (H : MonoidalClosed (RingedSpace.ModuleDerived X)),
      AlgebraicGeometry.RingedSpace.ModuleDerived.IsDualizingComplex K H ↔
        (∃ (h₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X)
          (h₁ : @RingedSpace.ModuleDerived.KFlat.TensorDescends X h₀)
          (h₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X),
          M = @RingedSpace.ModuleDerived.monoidalCategory X h₀ h₁ h₂) ∧
        K.IsPseudoCoherent ∧ DerivedCategory.HasFiniteInjectiveDimension K ∧
          IsIso (@MonoidalClosed.curry' (RingedSpace.ModuleDerived X) _ _ K K
            (H.closed K) (𝟙 K)))
