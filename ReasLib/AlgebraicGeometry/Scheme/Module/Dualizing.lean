module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay.Locality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Locality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- A coherent module is dualizing when it is the lowest nonzero cohomology of an
intrinsic dualizing complex.  The witnessing complex and degree remain in `Prop`;
no representative is selected as data. -/
def IsDualizingModule {X : Scheme.{u}} [IsLocallyNoetherian X]
    (ω : X.Modules) : Prop :=
  ω.IsCoherent ∧ ∃ (K : RingedSpace.ModuleDerived X.toRingedSpace) (n : ℤ),
    IsDualizingComplex K ∧
      Nonempty (ω ≅ RingedSpace.ModuleDerived.cohomologySheaf K n) ∧
      (∀ i : ℤ, i < n → IsZero
        (RingedSpace.ModuleDerived.cohomologySheaf K i)) ∧ ¬ IsZero ω

/-- The intrinsic lowest-cohomology characterization of a dualizing module. -/
theorem isDualizingModule_iff {X : Scheme.{u}} [IsLocallyNoetherian X]
    (ω : X.Modules) :
    IsDualizingModule ω ↔
      ω.IsCoherent ∧ ∃ (K : RingedSpace.ModuleDerived X.toRingedSpace) (n : ℤ),
        IsDualizingComplex K ∧
          Nonempty (ω ≅ RingedSpace.ModuleDerived.cohomologySheaf K n) ∧
          (∀ i : ℤ, i < n → IsZero
            (RingedSpace.ModuleDerived.cohomologySheaf K i)) ∧ ¬ IsZero ω := Iff.rfl

namespace IsDualizingModule

/-- A separately supplied single-complex dualizing witness remains stable under shifts.
The witness is explicit because the general lowest-cohomology definition does not imply
that the module itself is a dualizing complex. -/
theorem shift {X : Scheme.{u}} [IsLocallyNoetherian X] {ω : X.Modules}
    (hω : IsDualizingModule ω)
    (hSingle : IsDualizingComplex ((DerivedCategory.singleFunctor X.Modules 0).obj ω))
    (n : ℤ) :
    IsDualizingComplex (((DerivedCategory.singleFunctor X.Modules 0).obj ω)⟦n⟧) := sorry

/-- On a connected locally Noetherian Cohen–Macaulay scheme, existence of a dualizing
module is equivalent to existence of an intrinsic dualizing complex. -/
theorem exists_iff_existsComplex_of_connected
    (X : Scheme.{u}) [IsLocallyNoetherian X] [ConnectedSpace X]
    [CohenMacaulay X] :
    (∃ ω : X.Modules, IsDualizingModule ω) ↔
      ∃ K : RingedSpace.ModuleDerived X.toRingedSpace, IsDualizingComplex K := sorry

end IsDualizingModule
end AlgebraicGeometry.Scheme
