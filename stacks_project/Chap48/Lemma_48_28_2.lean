module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Relative.AffineRestriction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

universe u

attribute [local instance] SheafOfModules.RingedSite.moduleCategoryHasMapBifunctor

local instance canonicalMappedTensorTotals
    {X Y : RingedSpace.{u}} (δ : X ⟶ Y) :
    Functor.Cochain.HasMappedTensorTotals
      (RingedSpace.opensRingedSiteHom δ).modulePullback.{u} :=
  fun _ _ ↦ inferInstance

local instance canonicalPushforwardLax
    {X Y : RingedSpace.{u}} (δ : X ⟶ Y)
    [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X]
    [RingedSpace.ModuleDerived.KFlat.TensorDescends X]
    [RingedSpace.ModuleDerived.KFlat.IsLocalization X]
    [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends Y]
    [RingedSpace.ModuleDerived.KFlat.TensorDescends Y]
    [RingedSpace.ModuleDerived.KFlat.IsLocalization Y]
    [RingedSite.Hom.ModuleDerived.KFlat.TermwiseFlat.IsLocalization.{u, u, u} Y.sheaf]
    [Functor.Homotopy.Cochain.TensorComparison.IsInvertible
      (RingedSpace.opensRingedSiteHom δ).modulePullback.{u}]
    [IsIso (RingedSite.Hom.modulePullbackDerived.GoodModels.comparison
      (RingedSpace.opensRingedSiteHom δ))] :
    (RingedSpace.moduleDerivedPushforward δ).LaxMonoidal := by
  letI : (RingedSpace.modulePullbackDerived δ).OplaxMonoidal :=
    (RingedSite.Hom.modulePullbackDerived.monoidal
      (RingedSpace.opensRingedSiteHom δ)).toOplaxMonoidal
  exact (RingedSpace.moduleDerivedAdjunction δ).rightAdjointLaxMonoidal

/- Lemma 48.28.2: a scheme-relative dualizing complex restricts along a commutative
square of affine open immersions to a relative dualizing complex for the induced ring map. -/
@[stacks 0E2U] #check
  (AlgebraicGeometry.Scheme.RelativeDualizingComplex.affineRestriction_isRelativeDualizingComplex :
    ∀ {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
      [CategoryTheory.DerivedCategory.InternalHom.RHom.Has (A := A ⊗[R] A)]
      {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
      [∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase f.toShHom).carrier,
        DerivedCategory.DerivedTensor.Right.Has
          (C := RingedSpace.Modules
            ((RingedSpace.Hom.inverseImageBase f.toShHom).restrict U.isOpenEmbedding))]
      (W : (pullback f f).Opens) (δ : X ⟶ W.toScheme) [IsClosedImmersion δ]
      (hδ : δ ≫ W.ι = pullback.diagonal f)
      [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
      [RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
      [RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
      [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends W.toScheme.toRingedSpace]
      [RingedSpace.ModuleDerived.KFlat.TensorDescends W.toScheme.toRingedSpace]
      [RingedSpace.ModuleDerived.KFlat.IsLocalization W.toScheme.toRingedSpace]
      [RingedSite.Hom.ModuleDerived.KFlat.TermwiseFlat.IsLocalization.{u, u, u}
        W.toScheme.toRingedSpace.sheaf]
      [Functor.Homotopy.Cochain.TensorComparison.IsInvertible
        (RingedSpace.opensRingedSiteHom δ.toShHom).modulePullback.{u}]
      [IsIso (RingedSite.Hom.modulePullbackDerived.GoodModels.comparison
        (RingedSpace.opensRingedSiteHom δ.toShHom))]
      (H : MonoidalClosed (RingedSpace.ModuleDerived W.toScheme.toRingedSpace))
      (C : Scheme.RelativeDualizingComplex f W δ hδ H)
      (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
      (i : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion i]
      (hcomm : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ i),
      @CategoryTheory.DerivedCategory.IsRelativeDualizingComplex R _ A _ _
        (Scheme.Hom.flatOfOpenSquare f j i hcomm)
        (Scheme.Hom.finitePresentationOfOpenSquare f j i hcomm) inferInstance
        (C.affineRestriction j))
