module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Types
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FiniteType.BaseChange
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Pullbacks of formal algebraic spaces
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/-- The pullback of morphisms of formal algebraic spaces is a formal algebraic space. -/
instance IsFormalAlgebraicSpace.instPullback {S : Scheme.{u}}
    {X Y Z : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y] [IsFormalAlgebraicSpace Z]
    (f : X ⟶ Y) (g : Z ⟶ Y) : IsFormalAlgebraicSpace (pullback f g) :=
  sorry

/-- The base change of a locally of finite type morphism of formal algebraic spaces
to a locally Noetherian formal algebraic space is locally Noetherian. -/
instance IsLocallyNoetherian.instPullbackOfLocallyOfFiniteType {S : Scheme.{u}}
    {X Y Z : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y] [IsFormalAlgebraicSpace Z]
    (f : X ⟶ Y) (g : Z ⟶ Y) [LocallyOfFiniteType f] [IsLocallyNoetherian Z] :
    IsLocallyNoetherian (pullback f g) := by
  exact LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f g)

namespace LocallyOfFiniteType

/-- A fibre product of a locally of finite type morphism of formal algebraic
spaces with a locally Noetherian object is locally Noetherian, for an
arbitrary `IsPullback` square. -/
theorem isLocallyNoetherian_of_isPullback {S : Scheme.{u}}
    {X Y Z P : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsFormalAlgebraicSpace Y] [IsFormalAlgebraicSpace Z]
    [IsFormalAlgebraicSpace P] {f : X ⟶ Y} {g : Z ⟶ Y} {pX : P ⟶ X}
    {pZ : P ⟶ Z} (sq : IsPullback pX pZ f g) [LocallyOfFiniteType f]
    [IsLocallyNoetherian Z] : IsLocallyNoetherian P := by
  letI : LocallyOfFiniteType pZ := LocallyOfFiniteType.of_isPullback sq inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian pZ

end LocallyOfFiniteType

/-- The pullback of a locally Noetherian formal algebraic space along a
locally of finite type morphism of formal algebraic spaces is locally Noetherian. -/
instance IsLocallyNoetherian.instPullbackOfLocallyOfFiniteTypeRight {S : Scheme.{u}}
    {X Y Z : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y] [IsFormalAlgebraicSpace Z]
    (f : X ⟶ Y) (g : Z ⟶ Y) [LocallyOfFiniteType g] [IsLocallyNoetherian X] :
    IsLocallyNoetherian (pullback f g) := by
  exact LocallyOfFiniteType.isLocallyNoetherian_of_isPullback
    (IsPullback.of_hasPullback f g).flip

/-- A fibre product of locally Noetherian formal algebraic spaces is locally
Noetherian if one leg induces a locally finite type morphism on reductions
(Stacks Project, Tag 0GBB (5)). No Noetherian hypothesis on the base is needed. -/
theorem IsLocallyNoetherian.of_isPullback_of_reduction {S : Scheme.{u}}
    {X Y Z P : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y]
    [IsFormalAlgebraicSpace Z] [IsFormalAlgebraicSpace P]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z]
    (RY : ReductionData Y) (RX : ReductionData X)
    {f : X ⟶ Y} {g : Z ⟶ Y} {pX : P ⟶ X} {pZ : P ⟶ Z}
    (sq : IsPullback pX pZ f g)
    [AlgebraicSpace.LocallyOfFiniteType (RX.map RY f)] :
    IsLocallyNoetherian P :=
  sorry

end AlgebraicGeometry.FormalAlgebraicSpace
