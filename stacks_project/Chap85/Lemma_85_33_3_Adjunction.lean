module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleDerived
public import stacks_project.Chap85.Lemma_85_33_1_Etale
public import stacks_project.Chap85.Lemma_85_33_2_Cartesian
public import stacks_project.Chap85.Lemma_85_33_2_Equivalence

/-! # The derived adjunction of total étale augmentation -/

@[expose] public section

open AlgebraicGeometry.AlgebraicSpace.Simplicial

#check @EtaleDerived.inverseImageExact
#check @EtaleDerived.inverseImageExact_obj
#check @EtaleDerived.directImage_additive
#check @EtaleDerived.plusInverseImage
#check @EtaleDerived.plusDirectImage
#check @EtaleDerived.plusAdjunction
#check @EtaleDerived.plusDerivedUnit
#check @EtaleDerived.plusDerivedUnit_eq
