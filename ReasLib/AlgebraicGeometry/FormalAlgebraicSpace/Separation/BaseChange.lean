module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Separation

/-!
# Base change of separation conditions for morphisms of presheaves over a scheme

Separated and quasi-separated morphisms of presheaves over a scheme are stable
under arbitrary base change, in particular for morphisms of formal algebraic
spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
  CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/-- Separated morphisms of presheaves over a scheme are stable under arbitrary
base change. -/
instance separated_isStableUnderBaseChange {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderBaseChange
      (@Separated S : MorphismProperty ((Over S)ᵒᵖ ⥤ Type u)) := sorry

/-- Quasi-separated morphisms of presheaves over a scheme are stable under
arbitrary base change. -/
instance quasiSeparated_isStableUnderBaseChange {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderBaseChange
      (@QuasiSeparated S : MorphismProperty ((Over S)ᵒᵖ ⥤ Type u)) := sorry

/-- Pullback projections of separated morphisms of presheaves over a scheme
are separated. -/
instance separated_pullback_snd {S : Scheme.{u}}
    {X Y Z : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Z ⟶ Y)
    [Separated f] [HasPullback f g] :
    Separated (pullback.snd f g) :=
  MorphismProperty.pullback_snd (P := @Separated S) f g inferInstance

/-- Pullback projections of quasi-separated morphisms of presheaves over a
scheme are quasi-separated. -/
instance quasiSeparated_pullback_snd {S : Scheme.{u}}
    {X Y Z : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Z ⟶ Y)
    [QuasiSeparated f] [HasPullback f g] :
    QuasiSeparated (pullback.snd f g) :=
  MorphismProperty.pullback_snd (P := @QuasiSeparated S) f g inferInstance

end AlgebraicGeometry.FormalAlgebraicSpace
