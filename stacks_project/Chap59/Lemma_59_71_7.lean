module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.Support
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open Topology

universe u

/- Lemma 59.71.7 (1): the surjective geometric-stalk locus of a constructible étale sheaf
morphism is constructible on a quasi-compact quasi-separated scheme. -/
@[stacks 09YS] #check @CategoryTheory.Sheaf.isConstructible_surjectiveStalkLocus

/- Lemma 59.71.7 (2): the injective geometric-stalk locus of a constructible étale sheaf
morphism is constructible on a quasi-compact quasi-separated scheme. -/
@[stacks 09YS] #check @CategoryTheory.Sheaf.isConstructible_injectiveStalkLocus

/- Lemma 59.71.7 (3): the prescribed-map geometric-stalk locus of a constructible étale sheaf
morphism is constructible on a quasi-compact quasi-separated scheme. -/
@[stacks 09YS] #check @CategoryTheory.Sheaf.isConstructible_isoToMapStalkLocus

/- Lemma 59.71.7 (4): the support of a constructible abelian étale sheaf is constructible on a
quasi-compact quasi-separated scheme. -/
@[stacks 09YS] #check @CategoryTheory.Sheaf.isConstructible_abelianSheafSupport

/- Lemma 59.71.7 (5): the support of a constructible sheaf of modules over a Noetherian ring is
constructible on a quasi-compact quasi-separated scheme. -/
@[stacks 09YS] #check @CategoryTheory.Sheaf.isConstructible_moduleSheafSupport
