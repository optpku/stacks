module

public import ReasLib.RingTheory.Etale.QuotientSection
import StacksCheckRecall

/-!
# 15.11.6.1

@stack 0EM1
-/

@[expose] public section

/- 15.11.6.1: an etale quotient section splits the quotient algebra with `A / I` as its first
factor, with first projection equal to the specified section. -/
@[stacks 0EM1 "quotient product decomposition from an etale section"]
#check @Algebra.Etale.exists_quotientProductEquiv_of_section
