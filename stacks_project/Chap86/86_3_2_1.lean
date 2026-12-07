module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Pushforward.SheafyTrace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Permanence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute.Permanence
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
open CategoryTheory CategoryTheory.MonoidalClosed
open CategoryTheory.Functor.LaxMonoidal

universe u

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
variable [QuasiCompact f] [QuasiSeparated f]
variable (a : DerivedQCoh Y ⥤ DerivedQCoh X) (adj : pushforwardCohomologyIn f ⊣ a)
variable (L : DerivedQCoh X) (K : DerivedQCoh Y)

/- 86.3.2.1: the native derived RHom trace uses only the relative qc/qs assumptions
and the given right adjoint. Its formula is the projection-formula mate followed by
the geometric counit, evaluation, and the included counit of `Rf_* ⊣ a`. -/
@[stacks 0E57] #check
  (canonicalSheafyTraceMap f a adj L K :
    (moduleDerivedPushforward f).obj
        ((ModuleDerived.InternalHom.functor L.obj).obj (a.obj K).obj) ⟶
      (ModuleDerived.InternalHom.functor
        ((moduleDerivedPushforward f).obj L.obj)).obj K.obj)

#check canonicalSheafyTraceMap_spec f a adj L K
#check canonicalSheafyTraceMap_isCanonical f a adj L K
#check existsUnique_canonicalSheafyTrace f a adj L K

section ClosedPresentation

variable [MonoidalCategory (ModuleDerived X)] [MonoidalCategory (ModuleDerived Y)]
variable [MonoidalClosed (ModuleDerived X)] [MonoidalClosed (ModuleDerived Y)]
variable [ModuleDerived.HasDerivedAdjunction f]
variable [Functor.Monoidal (ModuleDerived.pullback f)]

/- A compatible closed presentation gives this same trace, via
`sheafyTraceMap_eq_canonicalSheafyTraceMap`. -/
#check
  (AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.sheafyTraceMap f a adj L K :
    (moduleDerivedPushforward f).obj ((ihom L.obj).obj (a.obj K).obj) ⟶
      (ihom ((moduleDerivedPushforward f).obj L.obj)).obj K.obj)

end ClosedPresentation
