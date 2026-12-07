module

public import ReasLib.AlgebraicGeometry.FormalScheme.Scheme
public import stacks_project.Chap87.«87_2_0_2_LocallyTopologicallyRingedSpace»

/-!
# Formal schemes (Stacks, Section 0AHY)

Formal schemes and their morphisms use the unique locally topologically ringed space owner.
The former chapter spelling is a definitional alias, so no legacy conversion is needed.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

#check (FormalScheme.forgetToLTRS :
  FormalScheme.{u} ⥤ LocallyTopologicallyRingedSpaceCat.{u})

#check FormalScheme.local_affine
#check Scheme.toFormalScheme
