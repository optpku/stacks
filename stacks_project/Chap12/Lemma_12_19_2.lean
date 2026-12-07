module

public import ReasLib.CategoryTheory.Filtration.Preabelian
public import ReasLib.CategoryTheory.Filtration.Strict.CompositionCounterexample
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe v u

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

/- Lemma 12.19.2 [0122] (1): filtered objects form a preadditive category with a zero object and
binary biproducts. -/
@[stacks 0122]
#check (inferInstance : Preadditive (DecreasingFilteredObject C))
#check (inferInstance : HasZeroObject (DecreasingFilteredObject C))
#check (inferInstance : HasBinaryBiproducts (DecreasingFilteredObject C))

/- Lemma 12.19.2 [0122] (2): filtered objects have kernels and cokernels. -/
@[stacks 0122]
#check (inferInstance : HasKernels (DecreasingFilteredObject C))
#check (inferInstance : HasCokernels (DecreasingFilteredObject C))

/- Lemma 12.19.2 [0122] (3): filtered morphisms have canonical coimage and image objects, but
strict morphisms are not closed under composition in general. -/
@[stacks 0122]
#check (DecreasingFilteredObject.Hom.coimage :
  ∀ {A B : DecreasingFilteredObject C}, (A ⟶ B) → DecreasingFilteredObject C)
#check (DecreasingFilteredObject.Hom.image :
  ∀ {A B : DecreasingFilteredObject C}, (A ⟶ B) → DecreasingFilteredObject C)
#check DecreasingFilteredObject.Hom.strict_comp_not_in_general

end CategoryTheory
