module

public import ReasLib.CategoryTheory.Filtration.AbelianGroups
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u v w

/- Exercise 111.3.3: `DecreasingFilteredObject AddCommGrpCat` is additive and has kernels and cokernels,
and is not the category of filtered k-vector spaces of Exercise 111.3.1 nor the category of
finitely generated torsion-free modules of Exercise 111.3.2. -/
@[stacks 0580]
#check (CategoryTheory.DecreasingFilteredObject.addCommGrp_not_equivalent_module_categories :
  (∀ (k : Type w) [Field k],
    ¬ Nonempty (DecreasingFilteredObject AddCommGrpCat.{u} ≌ DecreasingFilteredObject (ModuleCat.{v} k))) ∧
  (∀ (R : Type w) [CommRing R] [IsDomain R] [IsNoetherianRing R],
    ¬ Nonempty (DecreasingFilteredObject AddCommGrpCat.{u} ≌ FGTorsionFreeModuleCat.{v} R)))
#check (CategoryTheory.DecreasingFilteredObject.instPreadditive :
  Preadditive (DecreasingFilteredObject AddCommGrpCat.{u}))
#check (CategoryTheory.DecreasingFilteredObject.instHasZeroObject :
  HasZeroObject (DecreasingFilteredObject AddCommGrpCat.{u}))
#check (CategoryTheory.DecreasingFilteredObject.instHasBinaryBiproducts :
  HasBinaryBiproducts (DecreasingFilteredObject AddCommGrpCat.{u}))
#check (CategoryTheory.DecreasingFilteredObject.hasKernels :
  HasKernels (DecreasingFilteredObject AddCommGrpCat.{u}))
#check (CategoryTheory.DecreasingFilteredObject.hasCokernels :
  HasCokernels (DecreasingFilteredObject AddCommGrpCat.{u}))
