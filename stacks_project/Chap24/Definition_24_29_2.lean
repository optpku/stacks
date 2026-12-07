module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.DifferentialGraded.Module.Derived.Pushforward
import StacksCheckRecall
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.Derived

@[expose] public section

/-!
# Definition 24.29.2

The algebraic DG-module library owns derived fixed-source internal Hom.  The ringed-topos
DG-module direct image is concrete and degreewise. Its specialization bridge identifies the
generic right-derived extension with derived pushforward, including the comparison unit,
the right-derived universal property, and computation on graded-injective K-injectives.
-/

open SheafOfModules.RingedSite.DifferentialGradedModule

@[stacks 0FTP "derived internal Hom"]
#check @DifferentialGradedBimodule.InternalHom.derivedFunctor
#check @DifferentialGradedBimodule.InternalHom.derivedUnit

#check @RingedSite.ToposHom.dgModulePushforward
#check @RingedSite.ToposHom.dgModulePushforward_obj_toComplex
#check @RingedSite.ToposHom.dgModulePushforward_map_toCochainMap
#check @RingedSite.ToposHom.dgModulePushforwardHomotopy
#check @RingedSite.ToposHom.dgModulePushforwardHomotopy_map_rep
#check @RingedSite.ToposHom.dgModulePushforwardToDerivedFactors
#check @RingedSite.ToposHom.dgModulePushforward_isRightDerived_iff
@[stacks 0FTP "derived pushforward"]
#check @RingedSite.Hom.DGModule.derivedPushforward

-- The older existence statement remains available as an auxiliary specification check.
#check @RingedSite.ToposHom.exists_dgModulePushforward_rightDerived
