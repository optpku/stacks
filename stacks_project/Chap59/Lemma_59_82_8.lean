module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.InjectiveRestriction
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/- Lemma 59.82.8: if a scheme `X` has affine diagonal and is covered by `n + 1`
affine opens, `Z` is a closed subscheme of `X`, `A` is a torsion sheaf of rings
on `X_étale`, and `I` is an injective sheaf of `A`-modules, then étale cohomology
of the restriction of `I` to `Z` vanishes in degrees `q` with `n < q`. -/
@[stacks 0A51] #check
  @AlgebraicGeometry.Scheme.Etale.etaleCohomology_restrict_injective_eq_zero_of_affineCover

end AlgebraicGeometry.Scheme.Etale
