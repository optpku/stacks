module

public import ReasLib.Algebra.Category.ModuleCat.FiniteLength
public import ReasLib.Algebra.Module.MatlisDuality.Duality
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.BraidedClosed

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

attribute [local instance] hasCanonicalModuleRHom

/-- For a normalized dualizing complex over a Noetherian local ring, canonical derived `RHom`
dualization on finite-length modules is naturally isomorphic to Matlis dualization into an
injective hull concentrated in degree zero.  The canonical closed presentation anchors both
the dualizing hypothesis and its normalization to the standard two-variable `RHom`; no
independent choice of a closed structure enters the functor in the conclusion. -/
theorem finiteLengthRHomIsoMatlisDual
    (A E : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [AddCommGroup E] [Module A E] [Module.Injective A E]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (C : CanonicalClosedPresentation (A := A))
    (ω : DerivedCategory (ModuleCat.{u} A)) (hω : ω.IsCanonicalNormalizedDualizingComplex C)
    (ι : IsLocalRing.ResidueField A →ₗ[A] E) (hι : ι.IsInjectiveHull) :
    Nonempty
      (((((Module.FiniteLengthDeterminant.moduleProperty.{u, u} A).ι ⋙
          ModuleCat.single0Functor).op) ⋙
            InternalHom.RHom.sourceFunctor (A := A) ω) ≅
        ((Module.FiniteLengthDeterminant.moduleProperty.{u, u} A).ι.op ⋙
          (RightInternalHom.ofBraidedClosed : RightInternalHom (ModuleCat.{u} A)).dualFunctor
            (ModuleCat.of A E) ⋙ ModuleCat.single0Functor)) := sorry

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex
