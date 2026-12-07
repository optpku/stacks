module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Support.Ind
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u

namespace CategoryTheory.Sheaf

/- Lemma 59.73.14 (1): on a quasi-compact quasi-separated scheme `X`, a torsion abelian
sheaf with zero geometric stalk at a generic point of an irreducible component is a filtered
colimit of constructible abelian sheaves supported in closed subsets avoiding that point. -/
@[stacks 0F0M] #check @CategoryTheory.Sheaf.isConstructibleEtaleAddCommGrp_ind_supportAway

/- Lemma 59.73.14 (2): on a quasi-compact quasi-separated scheme `X` and a Noetherian ring
`Λ`, a module sheaf with zero geometric stalk at a generic point of an irreducible component is a
filtered colimit of constructible module sheaves supported in closed subsets avoiding that point. -/
@[stacks 0F0M] #check @CategoryTheory.Sheaf.isConstructibleEtaleModule_ind_supportAway

end CategoryTheory.Sheaf
