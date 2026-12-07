module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pushforward.SheafyTrace.Coherator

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

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
variable [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X]
variable [IsQuasiCompact Y] [IsAbsolutelyQuasiSeparated Y]
variable [MonoidalCategory (ModuleDerived X)] [MonoidalCategory (ModuleDerived Y)]
variable [MonoidalClosed (ModuleDerived X)] [MonoidalClosed (ModuleDerived Y)]
variable [ModuleDerived.HasDerivedAdjunction f]
variable [Functor.Monoidal (ModuleDerived.pullback f)]
variable (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
variable (L : DerivedQCoh X) (K : DerivedQCoh Y)

#check (AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.coheratedSheafyTraceMap f a adj L K :
  (inclusion Y).rightAdjoint.obj
      ((moduleDerivedPushforward f).obj ((ihom L.obj).obj (a.obj K).obj)) ⟶
    (inclusion Y).rightAdjoint.obj
      ((ihom ((moduleDerivedPushforward f).obj L.obj)).obj K.obj))

#check (AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.coheratedSheafyTraceMap_eq_map f a adj L K :
  coheratedSheafyTraceMap f a adj L K =
    (inclusion Y).rightAdjoint.map (sheafyTraceMap f a adj L K))

#check (AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.coheratedSheafyTraceMap_eq f a adj L K :
  coheratedSheafyTraceMap f a adj L K =
    (inclusion Y).rightAdjoint.map
      (@InternalHom.comparison _ _ _ _ _ _ (moduleDerivedPushforward f)
          (moduleDerivedPushforward.laxMonoidal f) L.obj (a.obj K).obj _ _ ≫
        (ihom ((moduleDerivedPushforward f).obj L.obj)).map
          ((pushforwardCohomologyIn.inclusionIso f).inv.app (a.obj K) ≫
            (inclusion Y).map (adj.counit.app K))))

variable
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
#check (AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.coheratedSheafyTraceMapIsIso f tX tY hX hpull a adj L K :
  IsIso (coheratedSheafyTraceMap f a adj L K))
