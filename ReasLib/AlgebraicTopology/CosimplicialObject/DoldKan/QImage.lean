module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized.Evaluation
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Split
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical Dold--Kan image models for cosimplicial cochains

This facade exposes the transported degenerate image and the default first-coface normalized
quotient, including its evaluation and natural retract. Source-facing comparisons live in the separate `Compat`
facade so that canonical image clients do not inherit the degreewise span layer.

@stack 019I
-/

@[expose] public section

/- 019I: canonical Dold--Kan image API facade. -/
