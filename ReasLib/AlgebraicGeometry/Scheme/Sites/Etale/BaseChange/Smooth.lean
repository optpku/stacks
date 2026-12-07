module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.HorizontalComposition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.DerivedSmooth
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Torsion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

/-- Smooth base change in the total-derived model, with coefficients lifted
from the ordinary right-derived model.  The morphism is exactly `higherMap`,
the one used by the local and horizontal-composition preliminaries. -/
theorem higherMap_universeLift_isIso_of_smooth
    {X S T Y : Scheme.{u}} (f : X ⟶ S) [Smooth f] (g : T ⟶ S)
    [QuasiCompact g] [QuasiSeparated g] (h : Y ⟶ X) (e : Y ⟶ T)
    (h_cart : IsPullback h e f g)
    {F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}}
    (hF : IsTorsionWithOrdersInvertibleOn S F) (q : ℕ) :
    IsIso (higherMap f h e g h_cart q ((Derived.universeLift T).obj F)) := sorry

/-- The smooth base-change bridge combines the comparison valid for every
cartesian square with smooth base change in the total-derived model. -/
theorem higherDirectImageBaseChange_smooth_bridge
    {X S T Y : Scheme.{u}} (f : X ⟶ S) [Smooth f] (g : T ⟶ S)
    [QuasiCompact g] [QuasiSeparated g] (h : Y ⟶ X) (e : Y ⟶ T)
    (h_cart : IsPullback h e f g)
    {F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}}
    (hF : IsTorsionWithOrdersInvertibleOn S F) (q : ℕ) :
    HigherDirectImageBaseChangeUniverseComparison f h e g h_cart q F ∧
      IsIso (higherMap f h e g h_cart q ((Derived.universeLift T).obj F)) := by
  exact ⟨higherDirectImageBaseChange_universeComparison f h e g h_cart q F,
    higherMap_universeLift_isIso_of_smooth f g h e h_cart hF q⟩

end AlgebraicGeometry.Scheme.Etale.BaseChange

namespace AlgebraicGeometry.Scheme.Hom

variable [∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]

/-- Smooth inverse image commutes with every higher étale direct image along a
quasi-compact, quasi-separated morphism for abelian sheaves whose geometric stalks
are torsion of orders invertible on the base. -/
theorem higherDirectImageBaseChange_isIso_of_smooth
    {X S T Y : Scheme.{u}} (f : X ⟶ S) [Smooth f] (g : T ⟶ S)
    [QuasiCompact g] [QuasiSeparated g] (h : Y ⟶ X) (e : Y ⟶ T)
    (h_cart : IsPullback h e f g)
    {F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}}
    (hF : IsTorsionWithOrdersInvertibleOn S F) (q : ℕ) :
    IsIso (higherDirectImageBaseChange g f h e h_cart.flip F q) := by
  have hbridge := Etale.BaseChange.higherDirectImageBaseChange_smooth_bridge
    f g h e h_cart (F := F) hF q
  exact (Etale.BaseChange.higherDirectImageBaseChange_isIso_iff_higherMap_isIso_of_universeLift
    f h e g h_cart q F hbridge.1).mpr hbridge.2

/-- The smooth higher-direct-image base-change comparison is canonically an
isomorphism when its cartesian-square and invertible-order torsion hypotheses
are supplied by `Fact`. -/
instance higherDirectImageBaseChange_isIso_of_smooth_of_fact
    {X S T Y : Scheme.{u}} (f : X ⟶ S) [Smooth f] (g : T ⟶ S)
    [QuasiCompact g] [QuasiSeparated g] (h : Y ⟶ X) (e : Y ⟶ T)
    [h_cart : Fact (IsPullback h e f g)]
    {F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}}
    [hF : Fact (IsTorsionWithOrdersInvertibleOn S F)] (q : ℕ) :
    IsIso (higherDirectImageBaseChange g f h e h_cart.out.flip F q) :=
  higherDirectImageBaseChange_isIso_of_smooth f g h e h_cart.out hF.out q

end AlgebraicGeometry.Scheme.Hom

end
