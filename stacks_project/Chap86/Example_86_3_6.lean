module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pushforward.SheafyTrace.Proper
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
open CategoryTheory CategoryTheory.MonoidalClosed
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
open DerivedCategory.TStructure

universe u

/- The tensor comparisons and their naturality/pullback laws identify the chosen
closed presentation with the canonical derived tensor and internal Hom of Stacks. -/

/- Example 86.3.6: for a proper morphism `f : X ⟶ Y` of Noetherian algebraic spaces
over a scheme `S`, `L ∈ D⁻_Coh(X)`, and `K ∈ D⁺_QCoh(𝒪_Y)`, the sheafy-trace map
from `Rf_* RHom(L, a(K))` to `RHom(Rf_* L, K)` is an isomorphism. -/
@[stacks 0GG5] #check
  (AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.sheafyTrace_isIso_of_proper :
    ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
      [IsNoetherian X] [IsNoetherian Y] [Proper f]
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
      (L : DerivedQCoh X) (K : DerivedQCoh Y),
      (t.minus : ObjectProperty (ModuleDerived X)) L.obj →
        DerivedCategory.cohomologyIn
            (SheafOfModules.isCoherent (structureSheaf X)) L.obj →
          K.obj.IsBoundedBelow → IsIso (sheafyTraceMap f a adj L K))
