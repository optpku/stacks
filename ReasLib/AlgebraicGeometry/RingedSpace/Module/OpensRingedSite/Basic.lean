module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Topology.Sheaves.Over
public import ReasLib.AlgebraicGeometry.RingedSite.Localization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Topology.Sheaves.Abelian.Over
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The opens ringed site of a ringed space

This file owns the canonical ringed site of open subsets and the sheafification instances on its
localizations.  It deliberately stays below both complex and derived module infrastructure.
-/

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/-- The commutative ringed site of opens of a ringed space, equipped with its structure sheaf. -/
abbrev opensRingedSite (X : RingedSpace.{u}) :=
  RingedSite.ofCommRingSheaf (Opens.grothendieckTopology X) X.sheaf

namespace OpensRingedSite

-- Expose the definitionally equal slice topology directly. The certificates below
-- then depend only on the opens site, not on the category structure on ringed sites.

/-- Abelian-group-valued weak sheafification is available uniformly on localizations of the
opens ringed site of a ringed space. -/
instance localizationHasWeakSheafify (X : RingedSpace.{u, u}) :
    ∀ U : TopologicalSpace.Opens X,
      HasWeakSheafify ((Opens.grothendieckTopology X).over U)
        AddCommGrpCat.{u} := by
  intro U
  letI : HasSheafify (Opens.grothendieckTopology U) AddCommGrpCat.{u} :=
    TopCat.addCommGrpHasSheafify.{0, u} (TopCat.of U)
  exact (Equivalence.hasSheafify ((Opens.grothendieckTopology X).over U)
    (Opens.grothendieckTopology U) U.overEquivalence AddCommGrpCat.{u}).isRightAdjoint

/-- Local bijectivity on every localization of an opens ringed site agrees with the weak
equivalences used by sheafification. -/
instance localizationWEqualsLocallyBijective (X : RingedSpace.{u, u}) :
    ∀ U : TopologicalSpace.Opens X,
      ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u} := by
  intro U
  exact TopCat.addCommGrpWEqualsLocallyBijectiveOver.{u, 0} (TopCat.of X) U

/-- Abelian-group-valued weak sheafification is available uniformly after two successive
localizations of an opens ringed site. -/
instance iteratedLocalizationHasWeakSheafify (X : RingedSpace.{u, u}) :
    ∀ (U : TopologicalSpace.Opens X) (V : Over U),
      HasWeakSheafify (((Opens.grothendieckTopology X).over U).over V)
        AddCommGrpCat.{u} := by
  intro U V
  exact TopCat.addCommGrpHasWeakSheafifyOverOver.{u, 0} (TopCat.of X) U V

/-- Local bijectivity after two successive localizations of an opens ringed site agrees with
the weak equivalences used by sheafification. -/
instance iteratedLocalizationWEqualsLocallyBijective (X : RingedSpace.{u, u}) :
    ∀ (U : TopologicalSpace.Opens X) (V : Over U),
      (((Opens.grothendieckTopology X).over U).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u} := by
  intro U V
  exact TopCat.addCommGrpWEqualsLocallyBijectiveOverOver.{u, 0} (TopCat.of X) U V

end OpensRingedSite

end AlgebraicGeometry.RingedSpace

