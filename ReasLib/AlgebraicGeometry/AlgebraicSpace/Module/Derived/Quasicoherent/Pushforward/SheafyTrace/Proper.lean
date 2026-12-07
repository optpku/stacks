module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pushforward.SheafyTrace.Finiteness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper

/-!
# Sheafy trace for proper morphisms of Noetherian algebraic spaces

For a proper morphism of Noetherian algebraic spaces, the canonical sheafy-trace
morphism `Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, K)` is an isomorphism when `L` is
bounded above with coherent cohomology and `K` is bounded below. The chosen closed
presentation must satisfy the native tensor and pullback compatibility laws of
`sheafyTraceMap_isCanonical`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory CategoryTheory.MonoidalClosed
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
open DerivedCategory.TStructure

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/-- For a proper morphism of Noetherian algebraic spaces, the canonical sheafy-trace
morphism is an isomorphism when `L` is bounded above with coherent cohomology and
`K` is bounded below. -/
theorem sheafyTrace_isIso_of_proper {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [IsNoetherian X] [IsNoetherian Y] [Proper f]
    [MonoidalCategory (ModuleDerived X)] [MonoidalCategory (ModuleDerived Y)]
    [MonoidalClosed (ModuleDerived X)] [MonoidalClosed (ModuleDerived Y)]
    [ModuleDerived.HasDerivedAdjunction f]
    [Functor.Monoidal (ModuleDerived.pullback f)]
    (tX : ∀ E : ModuleDerived X, tensorLeft E ≅ DerivedTensor.Right.functor E)
    (tY : ∀ E : ModuleDerived Y, tensorLeft E ≅ DerivedTensor.Right.functor E)
    (hX : ∀ {E E' : ModuleDerived X} (g : E ⟶ E') (A : ModuleDerived X),
      (g ▷ A) ≫ (tX E').hom.app A =
        (tX E).hom.app A ≫
          (DerivedTensor.Bifunctor.Right.isoAppOf E
            (Modules.hasDerivedTensorRightCompatible X E) A).hom ≫
          (DerivedTensor.Bifunctor.leftFunctor A).map g ≫
          (DerivedTensor.Bifunctor.Right.isoAppOf E'
            (Modules.hasDerivedTensorRightCompatible X E') A).inv)
    (hpull : ∀ A B : ModuleDerived Y,
      (ModuleDerived.pullback f).map ((tY B).hom.app A) ≫
          (ModuleDerived.pullbackTensorIso f A B).hom =
        Functor.OplaxMonoidal.δ (ModuleDerived.pullback f) B A ≫
          (tX ((ModuleDerived.pullback f).obj B)).hom.app
            ((ModuleDerived.pullback f).obj A))
    (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y)
    (hL_minus : (t.minus : ObjectProperty (ModuleDerived X)) L.obj)
    (hL_coh : DerivedCategory.cohomologyIn
      (SheafOfModules.isCoherent (structureSheaf X)) L.obj)
    (hK : K.obj.IsBoundedBelow) :
    IsIso (sheafyTraceMap f a adj L K) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
