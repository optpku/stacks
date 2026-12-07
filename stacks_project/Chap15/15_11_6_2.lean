module

public import ReasLib.RingTheory.Etale.QuotientSection
import StacksCheckRecall

/-!
# 15.11.6.2

@stack 0EM2
-/

@[expose] public section

/- 15.11.6.2: the original etale algebra decomposes with an integral first factor whose
reduction recovers the specified section. -/
@[stacks 0EM2 "compatible etale-algebra product decomposition with integral first factor"]
#check @Ideal.HasIntegralAlgebraIdempotentLifting.exists_productEquiv_of_etaleSection
