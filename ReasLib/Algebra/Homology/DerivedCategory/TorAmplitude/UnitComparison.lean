module

public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedAction
import Mathlib.Tactic.CrossRefAttribute

/-!
# The derived tensor unit comparison for modules

The Tor-amplitude predicate tests a derived module against degree-zero modules on the right.
For the regular module this test is canonically the original object.  The comparison below is
assembled from the symmetric two-variable derived tensor comparison and the explicit regular-module
action; no monoidal structure on the derived category is inferred.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.TorAmplitude.UnitComparison

variable {R : Type u} [CommRing R]

/-- The regular `R`-module in cohomological degree zero. -/
@[stacks 066P "degree-zero regular module used as the Tor test object"]
abbrev regularModule : DerivedCategory (ModuleCat R) :=
  (DerivedCategory.singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R)

/-- The canonical comparison from tensoring on the right by the degree-zero regular module.

The first leg is the symmetric comparison for the canonical two-variable derived tensor, and the
second leg is the explicit regular-module action on the arbitrary derived object.  Thus the source
is exactly the fixed-right tensor appearing in `HasTorAmplitudeIn`.
-/
@[stacks 066P "derived tensoring with the regular module"]
noncomputable def rightUnitIso (K : DerivedCategory (ModuleCat R)) :
    DerivedTensor.Right.obj K (regularModule (R := R)) ≅ K :=
  DerivedTensor.Bifunctor.Right.comm K (regularModule (R := R)) ≪≫
    ModuleCat.DerivedAction.fixedRightActionIso K

@[simp, stacks 066P "derived regular-module unit comparison source"]
theorem rightUnitIso_hom_source (K : DerivedCategory (ModuleCat R)) :
    (rightUnitIso (R := R) K).hom =
      (DerivedTensor.Bifunctor.Right.comm K (regularModule (R := R))).hom ≫
        (ModuleCat.DerivedAction.fixedRightActionIso K).hom :=
  rfl

end CategoryTheory.DerivedCategory.TorAmplitude.UnitComparison
