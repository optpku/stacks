module

public import Mathlib.RingTheory.Ideal.Maps
public import ReasLib.AlgebraicGeometry.RationalSingularity.DualizingTrace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Dualizing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification.Dualizing
public import ReasLib.RingTheory.Normal.ReductionPossible

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul
open AlgebraicGeometry.Scheme.ModuleDerived.InternalHom
open AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex
open RingedSpace.Module.Derived

universe u

namespace RationalSingularity

/-- A uniform annihilator for normalized trace cokernels on normal modifications implies that
reduction to rational singularities is possible for a two-dimensional local normal Nagata domain
with a dualizing module. -/
theorem ofTraceCokernelAnnihilatedBy
    (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [NagataRing A]
    [IsNormalRing A] (h_dimension : ringKrullDim A = 2)
    (ωA : ModuleCat.{u} A)
    (hωA : ModuleCat.IsDualizingModule ωA)
    (d : A) (hd : d ≠ 0)
    [MonoidalCategory
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)]
    (HS : MonoidalClosed
      (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace))
    (h_trace : ∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of A)) [IsModification f],
      (h_normal : X.isNormal) →
        ∀ [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
          (HX : MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)),
        ∃ (hX : IsLocallyNoetherian X) (ωX : X.Modules)
          (ωS : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
          (hωS : ωS.IsDualizingComplex HS)
          (hωS_affine : ωS =
            (affineDerivedTilde A).obj ((ModuleCat.single0 ωA)⟦(2 : ℤ)⟧))
          (hωX : @Scheme.IsDualizingModule X hX ωX)
          (N : RelativeData f HS HX ωS hωS
            (((DerivedCategory.singleFunctor X.Modules 0).obj ωX)⟦(2 : ℤ)⟧))
          (a : Scheme.DerivedQCoh.PlusRightAdjoint f)
          (targetComparison :
            (IsRationalSingularity.dualizingGlobalSectionsFunctor A).obj ωS ≅ ωA)
          (targetComparison_normalized : IsRationalSingularity.traceTargetUnit A ωA ≫
            (IsRationalSingularity.dualizingGlobalSectionsFunctor A).map
              (eqToHom hωS_affine.symm) ≫ targetComparison.hom = 𝟙 ωA),
          d ∈ Module.annihilator A
            (Limits.cokernel (IsRationalSingularity.normalizedTraceOnSections A f hX ωX ωA
              HS ωS hωS hωS_affine HX N a targetComparison targetComparison_normalized) :
                ModuleCat.{u} A)) :
    ReductionPossible A := sorry

end RationalSingularity
