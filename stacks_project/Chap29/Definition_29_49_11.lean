module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.OpenSubschemes
import StacksCheckRecall

@[expose] public section

universe u

variable (X Y : AlgebraicGeometry.Scheme.{u})
variable [IrreducibleSpace X] [IrreducibleSpace Y]

/- Definition 29.49.11 (1): Two irreducible schemes are birational when they are isomorphic
in the category of irreducible schemes and dominant rational maps. -/
@[stacks 0A20] #check (AlgebraicGeometry.Scheme.IsBirationalByDominantMaps X Y : Prop)

variable (S : AlgebraicGeometry.Scheme.{u}) (sX : X ⟶ S) (sY : Y ⟶ S)

/- Definition 29.49.11 (2): Two irreducible schemes over `S` are `S`-birational when they
are isomorphic in the category of irreducible schemes over `S` and dominant `S`-rational maps. -/
@[stacks 0A20] #check (AlgebraicGeometry.Scheme.IsBirationalOverByDominantMaps sX sY : Prop)

/- Partial-isomorphism birationality, equivalent to the categorical notion by 0BAA. -/
#check (AlgebraicGeometry.Scheme.Birational X Y : Prop)
#check (AlgebraicGeometry.Scheme.BirationalOver sX sY : Prop)
