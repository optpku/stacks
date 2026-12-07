module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.MooreComparison
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.NormalizedComparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Normalized comparison compatibility facade

The actual first-coface quotient is compared to the transported `QInfty` quotient using their
sections and projectors. Historical degreewise quotient comparisons remain under
`DoldKan.degenerate.normalized.transported.comparison`; `Normalized.MooreComparison` continues
to own the independent historical Moore comparison.
-/

@[expose] public section

-- The source quotient and canonical image quotient comparison API.
/- 019I: normalized quotient comparison compatibility facade. -/

-- The transported Moore model comparison API.
