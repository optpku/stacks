module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RelativeDualizing.CohenMacaulay
import StacksCheckRecall

/-!
# Relative dualizing complexes of Cohen–Macaulay families of curves

For a family of curves with Cohen–Macaulay fibres equidimensional of dimension
1, the relative dualizing complex is the shift of its degree `-1` cohomology
sheaf, and that sheaf is pseudo-coherent, flat over the base, and compatible
with arbitrary base change.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
open CategoryTheory.Limits

universe u

/- Lemma 109.19.1: the relative dualizing complex is its degree `-1`
cohomology sheaf shifted by `1`; this sheaf is pseudo-coherent, flat over
the base, and compatible with arbitrary base change. -/
@[stacks 0E6P] #check (AlgebraicGeometry.AlgebraicSpace.RelativeDualizingComplex.isIsomorphic_cohomologySheaf_shift_of_isFamily :
    ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f),
    IsIsomorphic C.complex
      (((DerivedCategory.singleFunctor (Modules X) 0).obj
          (cohomologySheaf C.complex (-1)))⟦(1 : ℤ)⟧))

#check (AlgebraicGeometry.AlgebraicSpace.RelativeDualizingComplex.cohomologySheaf_isPseudoCoherent_of_isFamily :
    ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f),
    IsPseudoCoherent X
      ((DerivedCategory.singleFunctor (Modules X) 0).obj
        (cohomologySheaf C.complex (-1))))

#check (AlgebraicGeometry.AlgebraicSpace.RelativeDualizingComplex.cohomologySheaf_flatOver_of_isFamily :
    ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f),
    ∀ sq : EtaleSquare f,
      Scheme.Modules.IsStalkFlatOver
        ((Modules.restrictToScheme sq.left.left).obj
          ((Modules.pullback sq.left.hom).obj (cohomologySheaf C.complex (-1))))
        sq.map.left)

#check (AlgebraicGeometry.AlgebraicSpace.RelativeDualizingComplex.cohomologySheaf_baseChange_of_isFamily :
    ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y)
    [IsFamily f] [CohenMacaulay f] [RelativeDimension f 1]
    (C : RelativeDualizingComplex f) {X' Y' : AlgebraicSpace S}
    (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (g : Y' ⟶ Y)
    (sq : IsPullback g' f' f g)
    (C' : @RelativeDualizingComplex S X' Y' f'
      (Proper.of_isPullback sq inferInstance) (Flat.of_isPullback sq inferInstance)
      (FinitePresentation.of_isPullback sq inferInstance)),
    IsIsomorphic
      ((Modules.pullback g').obj (cohomologySheaf C.complex (-1)))
      (cohomologySheaf (@C'.complex) (-1)))
