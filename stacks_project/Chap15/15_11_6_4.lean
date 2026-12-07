module

public import ReasLib.RingTheory.Etale.QuotientSection
import StacksCheckRecall

/-!
# 15.11.6.4

@stack 0EM4
-/

@[expose] public section

/- 15.11.6.4: integral-algebra idempotent lifting promotes the quotient section to a product
decomposition of the integral closure, with canonical factor comparison and reduction recovering
the specified section. -/
@[stacks 0EM4 "integral-closure product decomposition"]
#check @Ideal.HasIntegralAlgebraIdempotentLifting.exists_integralClosureProductEquiv_of_etaleSection
