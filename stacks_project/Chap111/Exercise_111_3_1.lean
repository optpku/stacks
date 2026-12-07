module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Field.Defs
public import ReasLib.CategoryTheory.Filtration.Preadditive
public import ReasLib.CategoryTheory.Filtration.Biproduct
public import ReasLib.CategoryTheory.Filtration.ZeroObject
public import ReasLib.CategoryTheory.Filtration.KernelCokernel.Universal
public import ReasLib.CategoryTheory.Filtration.Strict.Abelian.Basic
public import ReasLib.CategoryTheory.Filtration.VectorSpaceCounterexample
public import Mathlib.Tactic.CrossRefAttribute
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

noncomputable section

namespace CategoryTheory

section
variable {k : Type u} [Field k]
variable {V W : DecreasingFilteredObject (ModuleCat.{u} k)} (f : V ⟶ W)

/- Exercise 111.3.1 (1): the category of filtered k-vector spaces is additive. -/
@[stacks 057Y]
#check (CategoryTheory.DecreasingFilteredObject.instPreadditive : Preadditive (DecreasingFilteredObject (ModuleCat.{u} k)))
#check (CategoryTheory.DecreasingFilteredObject.instHasZeroObject : HasZeroObject (DecreasingFilteredObject (ModuleCat.{u} k)))
#check (CategoryTheory.DecreasingFilteredObject.instHasBinaryBiproducts : HasBinaryBiproducts (DecreasingFilteredObject (ModuleCat.{u} k)))

/- Exercise 111.3.1 (1): the direct sum has the ambient direct sum as its underlying object,
with the biproduct of the two stage inclusions giving its decreasing filtration. -/
@[stacks 057Y]
#check (CategoryTheory.DecreasingFilteredObject.binaryBiproduct V W : DecreasingFilteredObject (ModuleCat.{u} k))
#check (CategoryTheory.DecreasingFilteredObject.binaryBiproduct_obj V W :
  (CategoryTheory.DecreasingFilteredObject.binaryBiproduct V W).obj = (V.obj ⊞ W.obj))
#check (CategoryTheory.DecreasingFilteredObject.binaryBiproduct_filtration V W :
  (CategoryTheory.DecreasingFilteredObject.binaryBiproduct V W).filtration =
    CategoryTheory.DecreasingFiltration.biprod V.filtration W.filtration)

/- Exercise 111.3.1 (2): a morphism of filtered k-vector spaces has a kernel and cokernel, given
by the underlying kernel with induced filtration and underlying cokernel with quotient filtration.
-/
@[stacks 057Y]
#check (CategoryTheory.DecreasingFilteredObject.Hom.kernel f : DecreasingFilteredObject (ModuleCat.{u} k))
#check (CategoryTheory.DecreasingFilteredObject.Hom.kernelιIsLimit f :
  IsLimit (KernelFork.ofι (DecreasingFilteredObject.Hom.kernelι f) (DecreasingFilteredObject.Hom.kernelι_comp f)))
#check (CategoryTheory.DecreasingFilteredObject.Hom.cokernel f : DecreasingFilteredObject (ModuleCat.{u} k))
#check (CategoryTheory.DecreasingFilteredObject.Hom.toCokernelIsColimit f :
  IsColimit (CokernelCofork.ofπ (DecreasingFilteredObject.Hom.toCokernel f)
    (DecreasingFilteredObject.Hom.comp_toCokernel f)))

end

section
variable {k : Type u} [Field k]

/- Exercise 111.3.1 (3): an identity between adjacent jump filtrations has a non-isomorphic
coimage-image comparison. -/
@[stacks 057Y]
#check (CategoryTheory.DecreasingFilteredObject.not_isIso_coimageImageComparison_lineId (k := k) :
  ¬ IsIso (CategoryTheory.DecreasingFilteredObject.Hom.coimageImageComparison (CategoryTheory.DecreasingFilteredObject.lineId k)))

end

end CategoryTheory

end
