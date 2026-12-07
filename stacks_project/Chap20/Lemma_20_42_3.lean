module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/- Lemma 20.42.3 (08DL): for a ringed space `X`, an open `U`, and derived modules `K`, `L`,
the source-facing comparison between the two restricted internal-Hom objects is owned by
`RingedSite.Hom.LocalizedRestriction.InternalHom`; this file only recalls that comparison at the
canonical opens ringed site of `X`. The concrete isomorphism entry below uses the
commutative-ring-sheaf presentation and the actual K-flat tensor and K-injective sheaf RHom. -/
@[stacks 08DL]
#check @RingedSite.Hom.LocalizedRestriction.InternalHom.comparison

/- Concrete Stacks entry; its proof obligations are recorded in the ReasLib owner. -/
@[stacks 08DL] #check
  @RingedSite.Hom.LocalizedRestriction.InternalHom.Canonical.comparison_isIso
@[stacks 08DL "K-injective restriction model"] #check
  @RingedSite.Hom.LocalizedRestriction.InternalHom.Canonical.restriction_isomorphic

section

variable {X : RingedSpace.{u}} (U : TopologicalSpace.Opens X.carrier)
variable [MonoidalCategory (RingedSite.Hom.ModuleDerived.{u} (opensRingedSite X))]
variable [BraidedCategory (RingedSite.Hom.ModuleDerived.{u} (opensRingedSite X))]
variable [MonoidalClosed (RingedSite.Hom.ModuleDerived.{u} (opensRingedSite X))]
variable [MonoidalCategory
  (RingedSite.Hom.ModuleDerived.{u} ((opensRingedSite X).localization U))]
variable [BraidedCategory
  (RingedSite.Hom.ModuleDerived.{u} ((opensRingedSite X).localization U))]
variable [MonoidalClosed
  (RingedSite.Hom.ModuleDerived.{u} ((opensRingedSite X).localization U))]
variable [Functor.Monoidal
  (RingedSite.Hom.localizedRestrictionDerived.{u} (opensRingedSite X) U)]
variable (K L : RingedSite.Hom.ModuleDerived.{u} (opensRingedSite X))

/- The specialization retains the source objects and makes the direction of the comparison
explicit without introducing a chapter-local alias or instance pin. -/
#check RingedSite.Hom.LocalizedRestriction.InternalHom.comparison
  (opensRingedSite X) U K L
end

end AlgebraicGeometry.RingedSpace
