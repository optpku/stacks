module

public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.ModuleEquivalence
import StacksCheckRecall

universe u

/- Remark 35.8.3: sheaves of modules on the small Zariski ringed site of a scheme agree with
sheaves of modules on its ringed space. -/
@[stacks 03FG] #check
  (AlgebraicGeometry.Scheme.smallZariskiModulePushforward_isEquivalence :
    (S : AlgebraicGeometry.Scheme.{u}) →
      (AlgebraicGeometry.Scheme.smallZariskiRingedSiteHom S).modulePushforward.{u}.IsEquivalence)

-- The comparison with ordinary scheme-module cohomology is specified, natural
-- in coefficients, normalized on sections, and linear over global functions.
#check @AlgebraicGeometry.Scheme.smallZariskiCohomologyComparison
#check @AlgebraicGeometry.Scheme.smallZariskiCohomologyComparison_naturality
#check @AlgebraicGeometry.Scheme.smallZariskiCohomologyComparison_zero
#check @AlgebraicGeometry.Scheme.smallZariskiCohomologyLinearComparison
#check @AlgebraicGeometry.Scheme.smallZariskiCohomology_smul
