module

public import ReasLib.CategoryTheory.Filtration.FiniteInjective.Lifting
import StacksCheckRecall

@[expose] public section

universe v u

/- Exercise 111.30.2 -/
@[stacks 0289]
#check
  (CategoryTheory.DecreasingFilteredObject.injective_gradedPiece_iff_factors :
    ∀ {C : Type u} [CategoryTheory.Category.{v} C] [CategoryTheory.Abelian C]
      {I : CategoryTheory.DecreasingFilteredObject C}
      (hI : CategoryTheory.IndexedFiltration.IsFinite I.filtration),
      (∀ p : ℤ, CategoryTheory.Injective (I.gradedPiece p)) ↔
        ∀ {A B : CategoryTheory.DecreasingFilteredObject C}
          (hA : CategoryTheory.IndexedFiltration.IsFinite A.filtration)
          (hB : CategoryTheory.IndexedFiltration.IsFinite B.filtration)
          (α : CategoryTheory.DecreasingFilteredObject.Hom A B)
          (f : CategoryTheory.DecreasingFilteredObject.Hom A I),
          (∀ p : ℤ,
            CategoryTheory.Mono (CategoryTheory.Limits.cokernel.map (A.filtration.succInclusion p)
              (B.filtration.succInclusion p) (α.stageMap (p + 1)) (α.stageMap p)
              (CategoryTheory.DecreasingFilteredObject.Hom.succInclusion_naturality α p))) →
            ∃ g : CategoryTheory.DecreasingFilteredObject.Hom B I,
              CategoryTheory.DecreasingFilteredObject.Hom.comp α g = f)
