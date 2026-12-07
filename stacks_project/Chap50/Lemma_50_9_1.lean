module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ChernClass.Pullback
import StacksCheckRecall

universe u

-- Use the fixed canonical constructions, with no derived-existence input from the caller.
attribute [local instance]
  AlgebraicGeometry.Scheme.DeRham.CanonicalTensor.coefficientPushforward_hasRightDerived
  AlgebraicGeometry.Scheme.Modules.pullbackMonoidal

/- Lemma 50.9.1 (1): pullback along a commutative square of schemes commutes with the
de Rham first Chern class map. -/
@[stacks 0FMD] #check
  (AlgebraicGeometry.Scheme.DeRham.firstChernClass_pullback :
    ∀ {X' X S' S : AlgebraicGeometry.Scheme.{u}}
      {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}
      (sq : CategoryTheory.CommSq f h' h g)
      (L : X.Modules) [AlgebraicGeometry.Scheme.Modules.Invertible L],
      (AlgebraicGeometry.Scheme.DeRham.Cohomology.restrictedPullback sq 2).hom
          (AlgebraicGeometry.Scheme.DeRham.firstChernClass h L) =
        AlgebraicGeometry.Scheme.DeRham.firstChernClass h'
          ((AlgebraicGeometry.Scheme.Modules.pullback f).obj L))

/- Lemma 50.9.1 (2): pullback along a commutative square of schemes commutes with the
Hodge first Chern class map. -/
@[stacks 0FMD] #check
  (AlgebraicGeometry.Scheme.DeRham.CanonicalChern.hodgeFirstChern_naturality :
    ∀ {X' X S' S : AlgebraicGeometry.Scheme.{u}}
      {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}
      (sq : CategoryTheory.CommSq f h' h g),
      (AlgebraicGeometry.Scheme.DeRham.CanonicalChern.hodgePullback sq 1 1).comp
          (AlgebraicGeometry.Scheme.DeRham.CanonicalChern.hodgeFirstChern h) =
        (AlgebraicGeometry.Scheme.DeRham.CanonicalChern.hodgeFirstChern h').comp
          (AlgebraicGeometry.Scheme.Hom.picardPullback f))
