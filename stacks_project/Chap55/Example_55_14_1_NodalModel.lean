module

public import ReasLib.AlgebraicGeometry.NodalModel.Power

@[expose] public section

universe u

#check (AlgebraicGeometry.NodalModel.Power.Ring :
  ∀ (R : Type u) [CommRing R], R → ℕ → Type u)
