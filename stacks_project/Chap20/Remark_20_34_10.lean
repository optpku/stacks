module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.GlobalSections.CupProduct
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProduct
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace.ClosedSubset.GlobalSectionsWithSupport
open scoped RingedSpaceTensor
open scoped RingedSpaceDerivedGlobalSections
open scoped RingedSpaceClosedSupport

/-
Remark 20.34.10.  The reusable interface is owned by
`SupportedCupProduct` in ReasLib.  Its natural-transformation fields keep the supported, ambient,
and ordinary cup products concrete; `realizes` and `forget_comm` are the two compatibility laws.
The canonical producer `canonicalSupportedCup` implements restriction, the ordinary S2 cup
product, the 0G75 support mate, and the local-to-global comparison.  Its formula is exposed by
`canonicalSupportedCup_spec`.  `canonicalSupportedCupProduct` bundles this family, and
`canonicalCupProductModel` gives its fixed-object bridge.  The constructors `ofAmbient` and
`ofMaps` remain available for other explicitly supplied families.
-/
@[stacks 0G76 "Remark 20.34.10 supported cup product"]
#check @SupportedCupProduct

#check @canonicalSupportedCup
#check @canonicalSupportedCup_spec
#check @canonicalSupportedCupProduct
#check @canonicalSupportedCupProduct_map
#check @canonicalCupProductModel
#check @canonicalCupProductModel_map

#check @SupportedCupProduct.ofMaps
#check @SupportedCupProduct.ofAmbient
#check @SupportedCupProduct.ofAmbient_map
#check @SupportedCupProduct.map
#check @SupportedCupProduct.ambientMap
#check @SupportedCupProduct.globalMap
#check @SupportedCupProduct.realizes
#check @SupportedCupProduct.forget_comm
#check @SupportedCupProduct.realizes_app
#check @SupportedCupProduct.model
#check @SupportedCupProduct.forget_spec
#check @SupportedCupProduct.derivedCommSq
#check @CupProductModel
#check @CupProductModel.ofMaps
#check @CupProductModel.ofAmbient
#check @CupProductModel.ofAmbient_map
#check @CupProductModel.map
#check @CupProductModel.realizes
#check @forgetCommSq
#check @map_commSq_of_forget
#check @SupportedCupProduct.cohomologyCommSq

/- The model-side map in the source is the generic right-adjoint tensor map; the concrete
adjunction, tensor functors, and comparison family are supplied by the surrounding setup. -/
#check @CategoryTheory.Adjunction.rightAdjointTensorMapOf
#check @CategoryTheory.Adjunction.relativeDerivedCupProduct
#check @CategoryTheory.Adjunction.relativeDerivedCupProduct_spec
