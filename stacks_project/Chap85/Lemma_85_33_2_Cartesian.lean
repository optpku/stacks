module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.RingedSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfDescent

/-! # Cartesian sheaves and total étale augmentation

Cartesian transition data live in the reusable augmentation owner. Total
augmentation inverse image is assembled in every simplicial degree. The
separate `DegreeZero` adjunction records degree-zero inclusion and restriction.
-/

@[expose] public section

open AlgebraicGeometry.AlgebraicSpace.Simplicial

#check @component
#check @sheafInverseImage
#check @sheafTransition
#check @IsCartesian
#check @Cartesian
#check @transitionIso
#check @DegreeZero.inverseImage
#check @DegreeZero.directImage
#check @DegreeZero.adjunction
#check @spacesEtaleAugmentation_restrict
#check @inverseImage_isCartesian
#check @abelianInverseImage_isCartesian
