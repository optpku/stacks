module

public import stacks_project.Chap59.Definition_59_71_1
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open TopologicalSpace
open Topology

universe u v w

namespace CategoryTheory.Sheaf

/- Lemma 59.71.2 (1): for a quasi-compact and quasi-separated scheme, constructibility of a
set-valued étale sheaf is equivalent to constructibility after restriction to an open cover and to
a finite partition by constructible locally closed subschemes with finite locally constant
restrictions. -/
@[stacks 095E]
#check @CategoryTheory.Sheaf.isConstructibleEtaleSet_tfae

/- Lemma 59.71.2 (2): the analogous equivalence holds for étale sheaves of abelian groups, with
finite locally constant restrictions. -/
@[stacks 095E]
#check @CategoryTheory.Sheaf.isConstructibleEtaleAddCommGrp_tfae

/- Lemma 59.71.2 (3): for a Noetherian ring `Λ`, the analogous equivalence holds for étale
sheaves of `Λ`-modules, with locally constant finite-type restrictions. -/
@[stacks 095E]
#check @CategoryTheory.Sheaf.isConstructibleEtaleModule_tfae

end CategoryTheory.Sheaf
