module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfDescent
public import stacks_project.Chap85.Lemma_85_33_2_Cartesian
public import stacks_project.Chap85.Lemma_85_33_2_Hypercovering

/-! # Descent along an fppf hypercovering

The source theorem concerns total augmentation inverse image on sheaves of sets
and abelian groups. Its essential image is cartesian, and total direct image is
its quasi-inverse there. The statements below use the all-stage augmentation.

The corestricted functors, unit and counit use the all-stage augmentation.
The inverse components are unique inverses of these specified canonical maps;
the named fppf descent invertibility theorems remain Prop proof obligations.
-/

@[expose] public section

open AlgebraicGeometry.AlgebraicSpace.Simplicial

#check @sheaf_fppfHypercovering_descent
#check @sheaf_mem_essImage_iff_isCartesian
#check @abelian_fppfHypercovering_descent
#check @abelian_mem_essImage_iff_isCartesian

#check @cartesianFunctor
#check @cartesianInverse
#check @cartesianFunctor_map
#check @cartesianInverse_map
#check @abelianCartesianFunctor_map
#check @abelianCartesianInverse_map
#check @cartesianUnitIso
#check @cartesianCounitIso
#check @cartesianEquivalence
#check @abelianCartesianEquivalence
