module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf

/-!
# Base change of separation properties for algebraic-space morphisms

Separated, locally separated, and quasi-separated morphisms of algebraic
spaces are stable under pullback and arbitrary base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
  CategoryTheory.MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Pulling back a morphism pulls back its relative diagonal on functors of points. -/
private theorem separation_diagonal_of_isPullback {S : Scheme.{u}}
    (P : MorphismProperty (Over S))
    {X Y Y' B : AlgebraicSpace S}
    {f : X ⟶ B} {g : Y ⟶ B} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f)
    (hg : P.presheaf (pullback.diagonal (C := (Over S)ᵒᵖ ⥤ Type u) g)) :
    P.presheaf (pullback.diagonal (C := (Over S)ᵒᵖ ⥤ Type u) g') := by
  letI : P.presheaf.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) P
  exact MorphismProperty.of_isPullback (P := P.presheaf.diagonal)
    (sq.map forgetToPresheaf) hg

namespace Separated

/-- The base change of a separated algebraic-space morphism in an arbitrary
pullback square is separated. -/
theorem of_isPullback {S : Scheme.{u}} {X Y Y' B : AlgebraicSpace S}
    {f : X ⟶ B} {g : Y ⟶ B} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) (hg : Separated g) : Separated g' := by
  exact ⟨separation_diagonal_of_isPullback _ sq hg.isClosedImmersion_diagonal⟩

/-- The second projection from a pullback of a separated morphism is
separated. -/
theorem pullback_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : Separated f) (g : Z ⟶ Y) [HasPullback f g] :
    Separated (pullback.snd f g) := by
  exact of_isPullback (IsPullback.of_hasPullback f g) hf

end Separated

/-- The second projection from a pullback of a separated morphism is
separated when separatedness is available as an instance. -/
instance separated_pullback_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Z ⟶ Y) [Separated f] [HasPullback f g] :
    Separated (pullback.snd f g) := by
  exact Separated.pullback_snd inferInstance g

namespace LocallySeparated

/-- The base change of a locally separated algebraic-space morphism in an
arbitrary pullback square is locally separated. -/
theorem of_isPullback {S : Scheme.{u}} {X Y Y' B : AlgebraicSpace S}
    {f : X ⟶ B} {g : Y ⟶ B} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) (hg : LocallySeparated g) :
    LocallySeparated g' := by
  exact ⟨separation_diagonal_of_isPullback _ sq hg.isImmersion_diagonal⟩

/-- The second projection from a pullback of a locally separated morphism is
locally separated. -/
theorem pullback_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : LocallySeparated f) (g : Z ⟶ Y) [HasPullback f g] :
    LocallySeparated (pullback.snd f g) := by
  exact of_isPullback (IsPullback.of_hasPullback f g) hf

end LocallySeparated

/-- The second projection from a pullback of a locally separated morphism is
locally separated when local separatedness is available as an instance. -/
instance locallySeparated_pullback_snd {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Z ⟶ Y)
    [LocallySeparated f] [HasPullback f g] :
    LocallySeparated (pullback.snd f g) := by
  exact LocallySeparated.pullback_snd inferInstance g

namespace QuasiSeparated

/-- The base change of a quasi-separated algebraic-space morphism in an
arbitrary pullback square is quasi-separated. -/
theorem of_isPullback {S : Scheme.{u}} {X Y Y' B : AlgebraicSpace S}
    {f : X ⟶ B} {g : Y ⟶ B} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) (hg : QuasiSeparated g) :
    QuasiSeparated g' := by
  exact ⟨separation_diagonal_of_isPullback _ sq hg.quasiCompact_diagonal⟩

/-- The second projection from a pullback of a quasi-separated morphism is
quasi-separated. -/
theorem pullback_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : QuasiSeparated f) (g : Z ⟶ Y) [HasPullback f g] :
    QuasiSeparated (pullback.snd f g) := by
  exact of_isPullback (IsPullback.of_hasPullback f g) hf

end QuasiSeparated

/-- The second projection from a pullback of a quasi-separated morphism is
quasi-separated when quasi-separatedness is available as an instance. -/
instance quasiSeparated_pullback_snd {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Z ⟶ Y)
    [QuasiSeparated f] [HasPullback f g] :
    QuasiSeparated (pullback.snd f g) := by
  exact QuasiSeparated.pullback_snd inferInstance g

/-- Separatedness is stable under arbitrary base change. -/
instance separated_isStableUnderBaseChange {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderBaseChange
      (@Separated S : MorphismProperty (AlgebraicSpace S)) :=
  ⟨fun sq hg ↦ Separated.of_isPullback sq hg⟩

/-- Local separatedness is stable under arbitrary base change. -/
instance locallySeparated_isStableUnderBaseChange {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderBaseChange
      (@LocallySeparated S : MorphismProperty (AlgebraicSpace S)) :=
  ⟨fun sq hg ↦ LocallySeparated.of_isPullback sq hg⟩

/-- Quasi-separatedness is stable under arbitrary base change. -/
instance quasiSeparated_isStableUnderBaseChange {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderBaseChange
      (@QuasiSeparated S : MorphismProperty (AlgebraicSpace S)) :=
  ⟨fun sq hg ↦ QuasiSeparated.of_isPullback sq hg⟩

end AlgebraicGeometry.AlgebraicSpace
