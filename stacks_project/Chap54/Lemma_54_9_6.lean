module

public import ReasLib.AlgebraicGeometry.RationalSingularity.DualizingTrace
import StacksCheckRecall

@[expose] public section

/- Lemma 54.9.6: the locally normalized trace is invertible, and its inverse
has a unique mate under the pullback/global-sections adjunction. -/
@[stacks 0BBU] #check @IsRationalSingularity.dualizingTrace_isIso
@[stacks 0BBU] #check @IsRationalSingularity.canonicalDualizingPullbackMap_existsUnique
#check @IsRationalSingularity.canonicalDualizingPullbackMap
