module

public import ReasLib.AlgebraicGeometry.Scheme.ChernClass.Modification
import StacksCheckRecall

@[expose] public section

open CategoryTheory ComplexShape AlgebraicGeometry

universe u

/- Lemma 42.46.5: the envelope-descended bivariant Chern classes are computed on a
bounded constant-rank finite locally free representative after a modification. -/
@[stacks 0GUF]
#check (AlgebraicGeometry.ChernClass.existsModification :
  ∀ {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (E : RingedSpace.ModuleDerived X.left.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPerfect E)
    (W : Over S) [IsIntegral W.left] (g : W ⟶ X) [LocallyOfFiniteType g.left]
    (classes : ChernClass.Theory δ X.hom)
    (hDefined : ChernClass.Derived.IsDefined E),
    ∃ (W' : Over S) (hW' : LocallyOfFiniteType W'.hom),
      letI := hW'
      ∃ (b : W' ⟶ W) (Q : CochainComplex W'.left.Modules ℤ)
        (r : ℤ → ℕ)
        (hAbove : RingedSpace.CochainComplex.IsLocallyBoundedAbove Q)
        (hBelow : RingedSpace.CochainComplex.IsLocallyBoundedBelow Q)
        (hFree : ∀ n, Scheme.Modules.IsFiniteLocallyFree (Q.X n)),
        IsModification b.left ∧
          IsIsomorphic (DerivedCategory.Q.obj Q)
            ((RingedSpace.modulePullbackDerived
              (b ≫ g).left.toShHom).obj E) ∧
          CochainComplex.bounded W'.left.Modules Q ∧
          (∀ n, Scheme.Modules.IsFiniteLocallyFreeOfRank (r n) (Q.X n)) ∧
          ∀ i : ℕ, ChowCohomology.restrictDegree δ (b ≫ g) (i : ℤ)
              (ChernClass.Derived.totalClass δ X.hom classes E hE hDefined i) =
            ChernClass.Complex.totalClass δ W'.hom (classes.reanchor W')
              Q hAbove hBelow hFree i)
