module

public import ReasLib.Topology.LocallyConstant.Clopen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived

@[expose] public section

open CategoryTheory DerivedCategory

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

/-- The clopen locus of an integer-valued locally constant shift. -/
def integerShiftLocus (d : LocallyConstant X ℤ) (n : ℤ) : TopologicalSpace.Clopens X :=
  ⟨{x : X | d x = n}, d.isLocallyConstant.isClopen_fiber n⟩

/-- Membership in an integer shift locus is equality of the shift. -/
@[simp]
theorem mem_integerShiftLocus (d : LocallyConstant X ℤ) (n : ℤ) (x : X) :
    x ∈ integerShiftLocus d n ↔ d x = n := Iff.rfl

/-- The signed version of the locally shifted-single property, allowing negative
virtual relative dimensions as well as nonnegative ones. -/
def IsLocallyShiftedSingleInt (E : ModuleDerived X) (ω : X.Modules)
    (d : LocallyConstant X ℤ) : Prop :=
  ∀ n : ℤ, IsIsomorphic
    ((moduleRestrictionToOpenDerived X (integerShiftLocus d n).toOpens).obj
      (((singleFunctor X.Modules 0).obj ω)⟦n⟧))
    ((moduleRestrictionToOpenDerived X (integerShiftLocus d n).toOpens).obj E)

/-- A derived module is locally a fixed module in the degree prescribed by a locally
constant natural-valued function. -/
def IsLocallyShiftedSingle (E : ModuleDerived X) (ω : X.Modules)
    (d : LocallyConstant X ℕ) : Prop :=
  ∀ n : ℕ, IsIsomorphic
    ((moduleRestrictionToOpenDerived X (d.fiberClopen n).toOpens).obj
      (((singleFunctor X.Modules 0).obj ω)⟦(n : ℤ)⟧))
    ((moduleRestrictionToOpenDerived X (d.fiberClopen n).toOpens).obj E)

/-- The locally shifted-single property is exactly the family of restricted
isomorphisms on the clopen degree loci. -/
theorem isLocallyShiftedSingle_iff (E : ModuleDerived X) (ω : X.Modules)
    (d : LocallyConstant X ℕ) :
    IsLocallyShiftedSingle E ω d ↔
      ∀ n : ℕ, IsIsomorphic
        ((moduleRestrictionToOpenDerived X (d.fiberClopen n).toOpens).obj
          (((singleFunctor X.Modules 0).obj ω)⟦(n : ℤ)⟧))
        ((moduleRestrictionToOpenDerived X (d.fiberClopen n).toOpens).obj E) := sorry

namespace IsLocallyShiftedSingle

/-- The locally shifted-single property is invariant under isomorphism of derived
modules. -/
theorem of_isIsomorphic {E E' : ModuleDerived X} {ω : X.Modules}
    {d : LocallyConstant X ℕ} (hE : IsLocallyShiftedSingle E ω d)
    (h : IsIsomorphic E E') : IsLocallyShiftedSingle E' ω d := sorry

end IsLocallyShiftedSingle
end AlgebraicGeometry.RingedSpace.ModuleDerived
