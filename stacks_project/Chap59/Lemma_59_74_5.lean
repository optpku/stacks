module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Support.Ind
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}} [IsNoetherian X]

/- Lemma 59.74.5 (1): on a Noetherian scheme `X`, if `E ⊆ X` is stable under specialization
and `F` is a torsion abelian étale sheaf with support contained in `E`, then `F` is a filtered
colimit of constructible abelian sheaves `G` whose supports lie in closed subsets of `E`. -/
@[stacks 0F0N] #check @CategoryTheory.Sheaf.isConstructibleEtaleAddCommGrp_ind_of_support

/- Lemma 59.74.5 (2): on a Noetherian scheme `X`, if `E ⊆ X` is stable under specialization,
`Λ` is a Noetherian ring, and `F` is a sheaf of `Λ`-modules on `Xₑₜ` with support contained
in `E`, then `F` is a filtered colimit of constructible sheaves of `Λ`-modules `G` whose
supports lie in closed subsets of `E`. -/
@[stacks 0F0N] #check @CategoryTheory.Sheaf.isConstructibleEtaleModule_ind_of_support

end CategoryTheory.Sheaf
