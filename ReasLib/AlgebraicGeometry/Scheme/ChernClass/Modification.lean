module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Representative.LocallyFree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Envelope.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification

@[expose] public section

open CategoryTheory ComplexShape

universe u

namespace AlgebraicGeometry.ChernClass

/-- A perfect derived module with defined Chern classes acquires, after any integral locally
finite type base change and a modification, a bounded constant-rank finite locally free
representative whose Chern classes are the restrictions of the original classes. -/
theorem existsModification
    {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
    (X : Over S) [LocallyOfFiniteType X.hom]
    (E : RingedSpace.ModuleDerived X.left.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPerfect E)
    (W : Over S) [IsIntegral W.left] (g : W ⟶ X) [LocallyOfFiniteType g.left]
    (classes : Theory δ X.hom)
    (hDefined : Derived.IsDefined E) :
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
              (Derived.totalClass δ X.hom classes E hE hDefined i) =
            Complex.totalClass δ W'.hom (classes.reanchor W') Q hAbove hBelow hFree i := sorry

end AlgebraicGeometry.ChernClass
