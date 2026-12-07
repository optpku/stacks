module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.EssentiallyConstant
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

universe u w

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

/- Lemma 59.71.8 (1): on a quasi-compact quasi-separated scheme, a filtered colimit of
constructible étale sheaves of sets that is itself constructible has essentially constant
ind-object, with value the colimit sheaf. -/
@[stacks 095P] #check @CategoryTheory.Sheaf.IsConstructibleEtaleSet.indObject_isEssentiallyConstant

/- Lemma 59.71.8 (2): on a quasi-compact quasi-separated scheme, a filtered colimit of
constructible étale abelian sheaves that is itself constructible has essentially constant
ind-object, with value the colimit sheaf. -/
@[stacks 095P] #check @CategoryTheory.Sheaf.IsConstructibleEtaleAddCommGrp.indObject_isEssentiallyConstant

/- Lemma 59.71.8 (3): on a quasi-compact quasi-separated scheme, for a Noetherian ring `Λ`,
a filtered colimit of constructible étale sheaves of `Λ`-modules that is itself constructible
has essentially constant ind-object, with value the colimit sheaf. -/
@[stacks 095P] #check @CategoryTheory.Sheaf.IsConstructibleEtaleModule.indObject_isEssentiallyConstant

end CategoryTheory.Sheaf
