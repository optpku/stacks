module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pushforward.SheafyTrace.Coherator
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
open CategoryTheory CategoryTheory.MonoidalClosed
open CategoryTheory.DerivedCategory CategoryTheory.MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal

universe u

/- The tensor comparisons and their naturality/pullback laws identify the chosen
closed presentation with the canonical derived tensor and internal Hom of Stacks. -/

/- Lemma 86.3.3: for a morphism `f : X ⟶ Y` of quasi-compact quasi-separated
algebraic spaces over a scheme `S`, with `a` a right adjoint of
`Rf_* : DerivedQCoh X ⥤ DerivedQCoh Y`, and for `L` in `DerivedQCoh X` and
`K` in `DerivedQCoh Y`, the sheafy-trace map (86.3.2.1) becomes an isomorphism
after applying the right adjoint of `inclusion Y` (the functor `DQ_Y` of
Derived Categories of Spaces, Section 75.19). -/
@[stacks 0E58] #check
  (AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.coheratedSheafyTraceMapIsIso :
    ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
      [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
      [IsQuasiCompact Y] [IsAbsolutelyQuasiSeparated Y]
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
      IsIso (coheratedSheafyTraceMap f a adj L K))
