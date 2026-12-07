module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Zero morphisms under module pullback -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient

/-- Module pullback of algebraic spaces preserves zero morphisms. -/
instance preservesZeroMorphisms_modulesPullback {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (Modules.pullback f).PreservesZeroMorphisms := sorry

end AlgebraicGeometry.AlgebraicSpace.InvertibleQuotient
