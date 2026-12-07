module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Uniqueness

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom
namespace NormalizedDualizingComplexOnCover

/-- A normalized dualizing complex on one finite separated open cover induces normalized data on
another such cover with the same underlying complex and the same geometric assignment. The
new cover's local descent data is constructed; arbitrary independent transition systems cannot
be prescribed. -/
theorem existsOnCoverWithSameComplex {S X : Scheme.{u}} [IsNoetherian S]
    (f : X ⟶ S) [FiniteType f]
    [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
    (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace))
    [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace))
    (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS)
    (coverU coverV : FiniteSeparatedOpenCover f)
    (dualityU : ExceptionalInverseImageSetup f coverU)
    (K : NormalizedDualizingComplexOnCover f HS HX ωS hωS coverU dualityU) :
    ∃ dualityV : ExceptionalInverseImageSetup f coverV,
      ∃ K' : NormalizedDualizingComplexOnCover f HS HX ωS hωS coverV dualityV,
        K'.complex = K.complex ∧ K'.upperShriek = K.upperShriek ∧
          K'.basePlus = K.basePlus := sorry

end NormalizedDualizingComplexOnCover
end Hom
end Scheme
end AlgebraicGeometry
