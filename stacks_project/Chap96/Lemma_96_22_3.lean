module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.RepresentableDerivedBaseChange

/-!
# Lemma 96.22.3: representable base change on the small étale site

For a morphism `f` representable by algebraic spaces, base change to a stack
represented by `G'` has source represented by an algebraic space `F'`.
The public owner constructs the comparison for any supplied representing
equivalences, for both abelian étale sheaves and étale modules. Its objectwise
comparisons are components of the functorial isomorphisms below.

Check the full owner interfaces so that their universe parameters and technical
instances are retained without restating a second elaboration context here.
-/

@[expose] public section

-- Representability of the base-changed source.
#check @AlgebraicGeometry.IsRepresentableByAlgebraicSpace.twoFibreProduct

-- The two coefficient categories in Stacks 075P.
@[stacks 075P]
#check @AlgebraicGeometry.GroupoidsOver.compareRepresentableMorphismCohomology

@[stacks 075P]
#check @AlgebraicGeometry.GroupoidsOver.compareRepresentableMorphismCohomology_modules

-- Functorial comparisons and their objectwise computation rules.
#check @AlgebraicGeometry.GroupoidsOver.compareRepresentableMorphismCohomologyIso
#check @AlgebraicGeometry.GroupoidsOver.compareRepresentableMorphismCohomology_modulesIso
#check @AlgebraicGeometry.GroupoidsOver.compareRepresentableMorphismCohomology_eq
#check @AlgebraicGeometry.GroupoidsOver.compareRepresentableMorphismCohomology_modules_eq
