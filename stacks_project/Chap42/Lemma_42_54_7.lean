module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ZeroScheme

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 42.54.7: the canonical zero-scheme Gysin formula has no external
   deformation datum. -/
@[stacks 0FBN] #check
  AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle.canonicalGysin_eq_ofZeroScheme
