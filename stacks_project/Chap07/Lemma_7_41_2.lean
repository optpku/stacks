module

public import StacksCheckRecall.CommandCrossRef
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous

/-!
# Lemma 7.41.2

The weaker factorization hypothesis from Stacks, Lemma 04D7 implies preservation of local
surjectivity for `Type`-valued sheaves. The reusable API belongs to the topos owner rather than this
source index; cocontinuity remains available as a sufficient special case.
-/

@[expose] public section

/- Lemma 7.41.2 (04D7): a covering-family factorization after sheafification makes the continuous
direct image preserve local surjectivity. -/
@[stacks 04D7] #check
  @CategoryTheory.Functor.SheafPushforwardContinuous.preservesLocallySurjective_of_stacks

/- Cocontinuity implies the weaker hypothesis by using the pulled-back covering sieve. -/
#check @CategoryTheory.Functor.SheafPushforwardContinuous.hasSheafifiedCoverFactorization_of_isCocontinuous

/- The existing cocontinuous instance is the standard sufficient special case. -/
#check @CategoryTheory.Functor.SheafPushforwardContinuous.preservesLocallySurjective

/- The companion instance exposes the same result in the categorical `Epi` form needed by
downstream functorial arguments. -/
#check @CategoryTheory.Functor.SheafPushforwardContinuous.preservesEpimorphisms
