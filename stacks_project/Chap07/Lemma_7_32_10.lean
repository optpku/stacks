module

public import StacksCheckRecall.CommandCrossRef
public import ReasLib.CategoryTheory.Sites.Topos.Point.Properties

/-!
# Canonical recall for Lemma 7.32.10

The direct-image properties of a topos point are reusable independently of
the Chapter 7 presentation, so their canonical owners are in ReasLib.
-/

@[expose] public section

open CategoryTheory

/- Lemma 7.32.10 (05UY): a topos point's direct image preserves limits,
and finite limits; is faithful; sends surjections to locally
surjective maps; and reflects injections, surjections, and isomorphisms. -/
-- The printed coequalizer claim is false: at `one`, the point at `zero` of WalkingParallelPair with trivial topology gives E ↦ E × E, which fails on true, false : PUnit ⇉ Bool.

@[stacks 05UY "(1)"] #check @MorphismOfTopoiIn.typePushforward_isRightAdjoint
#check @Limits.PreservesLimits.preservesFiniteLimits
@[stacks 05UY "(2)"] #check @MorphismOfTopoiIn.typePushforward_faithful
@[stacks 05UY "(3)"] #check @MorphismOfTopoiIn.typePushforward_map_isLocallySurjective
@[stacks 05UY "(5)"] #check @MorphismOfTopoiIn.typePushforward_reflectsInjective
@[stacks 05UY "(6)"] #check @MorphismOfTopoiIn.typePushforward_reflectsSurjective
@[stacks 05UY "(7)"] #check @MorphismOfTopoiIn.typePushforward_reflectsIsomorphisms
