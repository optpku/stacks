module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.ShortExact

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
open AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle.ShortExact

universe u

/- Lemma 42.54.3: the source-facing top-Chern formula uses the canonical
   closed deformation internally; callers provide no deformation object. -/
@[stacks 0FBL] #check
  AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle.ShortExact.closedClass_eq_topChern_comp_canonical
