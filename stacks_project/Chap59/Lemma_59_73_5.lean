module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible.SetPresentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace CategoryTheory.Sheaf

/- Lemma 59.73.5 -/
@[stacks 09Y9] #check (CategoryTheory.Sheaf.isConstructibleEtaleSet_iff_coequalizerPresentation :
  ∀ {X : Scheme.{u}},
    [CompactSpace X] → [QuasiSeparatedSpace X] →
    [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))] →
    [HasCoproducts.{u} (Sheaf X.smallEtaleTopology (Type (u + 1)))] →
    (F : Sheaf X.smallEtaleTopology (Type (u + 1))) →
      IsConstructibleEtaleSet F ↔
        IsCoequalizerOfQcQsSheafifiedRepresentable F)

end CategoryTheory.Sheaf
