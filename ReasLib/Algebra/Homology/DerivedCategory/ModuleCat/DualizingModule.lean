module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.Intrinsic
public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.RingTheory.Normal.Local
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace ModuleCat

/-- A dualizing module of a Noetherian local ring is the degree-minus-dimension
cohomology of a normalized dualizing complex, up to module isomorphism.
Locality is included in the predicate to retain its ring-polymorphic interface.
In particular this definition does not require the ring to be Cohen--Macaulay. -/
def IsDualizingModule {A : Type u} [CommRing A] [IsNoetherianRing A]
    (ω : ModuleCat.{u} A) : Prop :=
  ∃ hlocal : IsLocalRing A,
    letI := hlocal
    ∃ K : DerivedCategory (ModuleCat.{u} A),
      DerivedCategory.IsNormalizedDualizing K ∧
        Nonempty (ω ≅ (DerivedCategory.homologyFunctor (ModuleCat.{u} A)
          (-(((ringKrullDim A).unbotD 0).toNat : ℤ))).obj K)

/-- Over a Cohen--Macaulay Noetherian local ring, a dualizing module is equivalently
finite with every shift of its degree-zero complex dualizing. -/
theorem isDualizingModule_iff {A : Type u} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [Module.CohenMacaulay A A]
    (ω : ModuleCat.{u} A) :
    IsDualizingModule ω ↔
      Module.Finite A ω ∧
        ∀ n : ℤ,
          DerivedCategory.IsDualizing ((ModuleCat.single0 ω)⟦n⟧) := sorry

namespace IsDualizingModule

/-- Over a Cohen--Macaulay local ring, every integer shift of the degree-zero complex
of a dualizing module is dualizing. -/
theorem shift {A : Type u} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] [Module.CohenMacaulay A A]
    {ω : ModuleCat.{u} A} (hω : IsDualizingModule ω) (n : ℤ) :
    DerivedCategory.IsDualizing ((ModuleCat.single0 ω)⟦n⟧) := sorry

/-- Over a two-dimensional Noetherian normal local ring, dualizing complexes and
dualizing modules exist simultaneously. -/
theorem existsComplex_iff_exists_of_normalLocalDomain
    (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsNormalRing A]
    (h_dimension : ringKrullDim A = 2) :
    (∃ K : DerivedCategory (ModuleCat.{u} A), DerivedCategory.IsDualizing K) ↔
      ∃ ωA : ModuleCat.{u} A, IsDualizingModule ωA := sorry

end IsDualizingModule
end ModuleCat
