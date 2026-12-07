module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.TwoOpen
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Uniqueness

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace NormalizedDualizingComplexOnCover

/-- A finite separated cover admits local descent data normalized to the specified geometric
upper-shriek assignment. The local functors and transitions are constructed, not prescribed
arbitrarily by the caller. This existence statement is never used to select library data. -/
theorem nonempty {S X : Scheme.{u}} [IsNoetherian S]
    (f : X ⟶ S) [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS)
    (cover : FiniteSeparatedOpenCover f) (E : UpperShriekAssignment S)
    (hE : ∀ {U V : FiniteTypeSeparatedOver S} (g : U ⟶ V),
      (E.comparisonSystem g).IsCanonical)
    (B : DerivedQCoh.Plus S) (eB : B.obj.obj ≅ ωS) :
    ∃ duality : ExceptionalInverseImageSetup f cover,
      ∃ K : NormalizedDualizingComplexOnCover f HS HX ωS hωS cover duality,
        K.upperShriek = E ∧ K.basePlus = B := sorry

end NormalizedDualizingComplexOnCover
end Hom
end Scheme
end AlgebraicGeometry
