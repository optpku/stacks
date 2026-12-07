module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Comparison
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.NormalizedComparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Source-facing compatibility for canonical Dold--Kan images

This facade exposes the source normalized quotient comparison with the transported `QInfty`
quotient, with both projector coordinates. The historical degreewise-degenerate/image comparison
is retained separately, and does not identify its bare projection with the source projection.

@stack 019I
-/

@[expose] public section
