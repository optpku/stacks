module

import StacksCheckRecall
public import Mathlib.CategoryTheory.Galois.Topology
public import ReasLib.Topology.Algebra.OpenSubgroup
public import stacks_project.Chap58.Theorem_58_6_2_Fiber

@[expose] public section

open CategoryTheory
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry
open Topology

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [ConnectedSpace X] (xbar : GeometricPoint X)
    {Y : FiniteEtale X}

/- Definition 64.27.1 -/
@[stacks 03VE] #check
  (OpenSubgroup.stabilizer (Aut (GeometricPoint.finiteFiber xbar)) :
    (y : (GeometricPoint.finiteFiber xbar).obj Y) →
      OpenSubgroup (Aut (GeometricPoint.finiteFiber xbar)))

#check
  (OpenSubgroup.stabilizer_toSubgroup (Aut (GeometricPoint.finiteFiber xbar)) :
    ∀ (y : (GeometricPoint.finiteFiber xbar).obj Y),
      (OpenSubgroup.stabilizer (Aut (GeometricPoint.finiteFiber xbar)) y).toSubgroup =
        MulAction.stabilizer (Aut (GeometricPoint.finiteFiber xbar)) y)

#check
  (OpenSubgroup.mem_stabilizer (Aut (GeometricPoint.finiteFiber xbar)) :
    ∀ (y : (GeometricPoint.finiteFiber xbar).obj Y)
      {g : Aut (GeometricPoint.finiteFiber xbar)},
      g ∈ OpenSubgroup.stabilizer (Aut (GeometricPoint.finiteFiber xbar)) y ↔ g • y = y)

end AlgebraicGeometry.Scheme
