module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.SquareKan
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.TypeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SheafAdjunction

/-! # Compatibility names for the canonical Type u geometric inverse image

`EtaleTopos` owns the inverse image, direct image, and adjunction on the
original small étale site. Square Kan extensions remain presheaf utilities;
they do not supply a second geometric morphism of these topoi.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PullbackFactory.Geometric

open Squares

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- Compatibility name for the canonical inverse image on the original site. -/
abbrev inverse : Sheaf (smallEtaleTopology Y) (Type u) ⥤
    Sheaf (smallEtaleTopology X) (Type u) :=
  EtaleTopos.inverseImage f

/-- Compatibility name for the same canonical direct image. -/
abbrev direct : Sheaf (smallEtaleTopology X) (Type u) ⥤
    Sheaf (smallEtaleTopology Y) (Type u) :=
  EtaleTopos.directImage f

/-- The canonical adjunction, including its specified unit and counit. -/
abbrev adjunction : inverse f ⊣ direct f :=
  EtaleTopos.adjunction f

end AlgebraicGeometry.AlgebraicSpace.PullbackFactory.Geometric
