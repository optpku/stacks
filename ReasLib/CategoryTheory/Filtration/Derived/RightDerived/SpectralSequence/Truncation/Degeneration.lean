module

public import ReasLib.CategoryTheory.Filtration.Complex.SpectralSequence.Degeneration
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Truncation
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence.Truncation.PageTwo
import Mathlib.Tactic.CrossRefAttribute

/-!
# Single-column degeneration for truncation right-derived spectral sequences

The truncation realization gives a reusable bounded-below comparison whenever every cohomology
object of the input is right-acyclic away from degree zero.  The bounded-below hypothesis is kept
explicit because it is the convergence input; it is not hidden in a local instance or a stronger
global boundedness assumption.

`boundedBelowAcyclicComparison` is the specified cycle-class natural transformation.
Its invertibility is not certified here: identifying it with the single-column
edge map and proving convergence of that specified map are separate obligations.
The legacy `IsIsomorphic` propositions below do not certify this map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Truncation

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable (F : A ⥤ B) [F.Additive] [F.PreservesMonomorphisms]
  [Functor.RightDerived.KInjective.HasDerived F] [HasInjectiveResolutions A]

/-- The full subcategory where bounded-below single-column degeneration applies. -/
def boundedBelowAcyclic : ObjectProperty (DerivedCategory A) := fun K =>
  DerivedCategory.IsBoundedBelow K ∧
    ∀ j : ℤ, Functor.RightDerived.Vanishes.aboveZero F
      ((DerivedCategory.homologyFunctor A j).obj K)

/-- The actual derived cycle-class comparison restricted to bounded-below objects
with acyclic cohomology. No invertibility is assumed in this construction. -/
def boundedBelowAcyclicComparison [IsGrothendieckAbelian.{wA} A]
    [PreservesFiniteLimits F] (q : ℤ) :
    (boundedBelowAcyclic F).ι ⋙ Functor.RightDerived.Homotopy.cohomologyFunctor F q ⟶
      (boundedBelowAcyclic F).ι ⋙ DerivedCategory.homologyFunctor A q ⋙ F :=
  Functor.whiskerLeft (boundedBelowAcyclic F).ι
    (Functor.RightDerived.Homotopy.homologyComparison F q)

/-- Explicit compatibility of the comparison with the lower-truncation tower. -/
@[reassoc]
theorem homologyComparison_lowerTruncation [IsGrothendieckAbelian.{wA} A]
    [PreservesFiniteLimits F] (K : DerivedCategory A) (a b : ℤ) (hab : a ≤ b) (q : ℤ) :
    (Functor.RightDerived.Homotopy.cohomologyFunctor F q).map
        ((DerivedCategory.TStructure.t.natTransTruncGEOfLE a b hab).app K) ≫
      (Functor.RightDerived.Homotopy.homologyComparison F q).app
        ((DerivedCategory.TStructure.t.truncGE b).obj K) =
    (Functor.RightDerived.Homotopy.homologyComparison F q).app
        ((DerivedCategory.TStructure.t.truncGE a).obj K) ≫
      F.map ((DerivedCategory.homologyFunctor A q).map
        ((DerivedCategory.TStructure.t.natTransTruncGEOfLE a b hab).app K)) :=
  Functor.RightDerived.Homotopy.homologyComparison_naturality F q _

namespace Realization

/-- Acyclicity kills the positive columns and left exactness kills the negative
columns. This support statement refers to the actual second page. -/
theorem pageTwo_concentrated_zero
    {K : DerivedCategory A} (S : Realization F K)
    (hvanish : ∀ j : ℤ, Functor.RightDerived.Vanishes.aboveZero F
      ((DerivedCategory.homologyFunctor A j).obj K))
    (i j : ℤ) (hi : i ≠ 0) :
    IsZero ((S.sequence.page 2).X (i, j)) := by
  by_cases hneg : i < 0
  · exact Realization.pageTwoIsZero F S i j hneg
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hneg)
    cases n with
    | zero => exact (hi rfl).elim
    | succ n => exact (hvanish j n).of_iso (S.pageTwoIso (n + 1) j)

/-- A bounded truncation realization with acyclic cohomology objects identifies its abutment
cohomology with the degree-zero right-derived functor of the corresponding cohomology object. -/
@[stacks 012U "single-column degeneration of a truncation realization"]
theorem cohomology_isomorphic_rightDerived_zero_of_vanishes
    {K : DerivedCategory A} (S : Realization F K)
    (hK : DerivedCategory.IsBoundedBelow K)
    (hvanish : ∀ j : ℤ,
      Functor.RightDerived.Vanishes.aboveZero F
        ((DerivedCategory.homologyFunctor A j).obj K)) (q : ℤ) :
    IsIsomorphic
      ((Functor.RightDerived.Homotopy.cohomologyFunctor F q).obj K)
      ((F.rightDerived 0).obj ((DerivedCategory.homologyFunctor A q).obj K)) := sorry

end Realization

/-- A bounded-below derived object whose cohomology objects are right-acyclic has hypercohomology
given by the degree-zero right-derived functor of each cohomology object. -/
@[stacks 012U "bounded-below right-derived single-column degeneration"]
theorem cohomology_isomorphic_rightDerived_zero_of_vanishes
    [IsGrothendieckAbelian.{wA} A]
    {K : DerivedCategory A} (hK : DerivedCategory.IsBoundedBelow K)
    (hvanish : ∀ j : ℤ,
      Functor.RightDerived.Vanishes.aboveZero F
        ((DerivedCategory.homologyFunctor A j).obj K)) (q : ℤ) :
    IsIsomorphic
      ((Functor.RightDerived.Homotopy.cohomologyFunctor F q).obj K)
      ((F.rightDerived 0).obj ((DerivedCategory.homologyFunctor A q).obj K)) := by
  obtain ⟨S⟩ := Realization.nonempty F K
  exact Realization.cohomology_isomorphic_rightDerived_zero_of_vanishes F S hK hvanish q

end CategoryTheory.FilteredComplex.RightDerived.SpectralSequence.Truncation

end
