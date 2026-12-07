module

public import StacksCheckRecall.CommandCrossRef
public import ReasLib.CategoryTheory.Sites.Topos.Pointed
public import ReasLib.CategoryTheory.Sites.Topos.Group
public import ReasLib.CategoryTheory.Sites.Topos.LieAlgebra
public import ReasLib.CategoryTheory.Sites.Topos.InternalRing

/-!
# Proposition 7.44.3 (00YV)

For each of the seven listed algebraic structures, an arbitrary geometric
morphism induces inverse and direct image functors, an adjunction, and canonical
comparisons with the underlying sheaves of sets. No site presentation, Kan
extension, or supplied comparison isomorphism is required. The fixed-module
owner allows noncommutative rings; the Lie-algebra owner allows commutative rings,
so the fixed-field case of the source is included.

The abstract coefficient comparison in `Functor.sheafPullback.compSheafComposeIso`
remains useful for a presented morphism, but is not the general assertion of 00YV.
-/

@[expose] public section

namespace CategoryTheory

@[stacks 00YV] #check @MorphismOfTopoiIn.pointedAdjunction
#check @MorphismOfTopoiIn.pointedInverseImageForgetIso
#check @MorphismOfTopoiIn.pointedDirectImageForgetIso
#check @MorphismOfTopoiIn.pointedAdjunction_unit
#check @MorphismOfTopoiIn.pointedAdjunction_counit

#check @MorphismOfTopoiIn.abelianAdjunction
#check @MorphismOfTopoiIn.abelianInverseImageForgetIso
#check @MorphismOfTopoiIn.abelianDirectImageForgetIso
#check @MorphismOfTopoiIn.abelianAdjunction_compatibility

#check @MorphismOfTopoiIn.groupAdjunction
#check @MorphismOfTopoiIn.groupInverseImageForgetIso
#check @MorphismOfTopoiIn.groupDirectImageForgetIso
#check @MorphismOfTopoiIn.groupAdjunction_unit
#check @MorphismOfTopoiIn.groupAdjunction_counit

#check @MorphismOfTopoiIn.monoidAdjunction
#check @MorphismOfTopoiIn.monoidInverseImageForgetIso
#check @MorphismOfTopoiIn.monoidDirectImageForgetIso
#check @MorphismOfTopoiIn.monoidAdjunction_unit
#check @MorphismOfTopoiIn.monoidAdjunction_counit

#check @MorphismOfTopoiIn.ringAdjunction
#check @MorphismOfTopoiIn.ringInverseImageForgetIso
#check @MorphismOfTopoiIn.ringDirectImageForgetIso

#check @MorphismOfTopoiIn.fixedModuleAdjunction
#check @MorphismOfTopoiIn.fixedModuleInverseImageForgetIso
#check @MorphismOfTopoiIn.fixedModuleDirectImageForgetIso
#check @MorphismOfTopoiIn.fixedModuleAdjunction_unit
#check @MorphismOfTopoiIn.fixedModuleAdjunction_counit

#check @MorphismOfTopoiIn.lieAlgebraAdjunction
#check @MorphismOfTopoiIn.lieAlgebraInverseImageForgetIso
#check @MorphismOfTopoiIn.lieAlgebraDirectImageForgetIso
#check @MorphismOfTopoiIn.lieAlgebraAdjunction_unit
#check @MorphismOfTopoiIn.lieAlgebraAdjunction_counit

-- The sheafification properties (α)–(ζ) use the separate algebraic-structure owner.
#check @pointedAlgebraicStructure
#check @addCommGrpCatAlgebraicStructure
#check @grpCatAlgebraicStructure
#check @monCatAlgebraicStructure
#check @ringCatAlgebraicStructure
#check @moduleCatAlgebraicStructure
#check @lieAlgebraCatAlgebraicStructure

end CategoryTheory
