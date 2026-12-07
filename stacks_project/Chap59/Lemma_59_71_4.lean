module

public import stacks_project.Chap59.Lemma_59_71_2
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u v w

namespace CategoryTheory.Sheaf

/- Lemma 59.71.4 (1): constructibility of a sheaf of sets on `Xₑₜ` can be checked on a
Zariski open cover of `X`. -/
@[stacks 095F]
#check @CategoryTheory.Sheaf.isConstructibleEtale_iff_exists_openCover

/- Lemma 59.71.4 (2): constructibility of a sheaf of abelian groups on `Xₑₜ` can be checked
on a Zariski open cover of `X`. -/
@[stacks 095F]
#check @CategoryTheory.Sheaf.isConstructibleEtale_iff_exists_openCover

/- Lemma 59.71.4 (3): for a Noetherian ring `Λ`, constructibility of a sheaf of `Λ`-modules
on `Xₑₜ` can be checked on a Zariski open cover of `X`. -/
@[stacks 095F]
#check @CategoryTheory.Sheaf.isConstructibleEtale_iff_exists_openCover

end CategoryTheory.Sheaf
