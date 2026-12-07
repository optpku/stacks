module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Abelian
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Properties
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InternalHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Properties
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing

/-!
# Closure properties of quasi-coherent modules on algebraic spaces

Quasi-coherent `𝒪_X`-modules on an algebraic space are closed under coproducts, colimits,
kernels, cokernels, and short-exact two-out-of-three implications, and the tensor product of
quasi-coherent modules remains quasi-coherent. Internal Hom from a finitely presented
quasi-coherent module into a quasi-coherent module is quasi-coherent.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalClosed CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace

namespace QCoh

/-- Quasi-coherent modules on an algebraic space are closed under colimits of every
universe-compatible shape. -/
instance closedUnderColimitsOfShape {S : Scheme.{u}} (X : AlgebraicSpace S)
    (J : Type v) [Category.{w} J] :
    (quasiCoherentModuleProperty X).IsClosedUnderColimitsOfShape J :=
  sorry

/-- Quasi-coherent modules on an algebraic space form a weak Serre class, so they are closed
under kernels, cokernels, and short-exact two-out-of-three implications. -/
instance isWeakSerreClass {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (quasiCoherentModuleProperty X).IsWeakSerreClass :=
  sorry

end QCoh

namespace Modules

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/-- A coproduct of quasi-coherent modules on an algebraic space is quasi-coherent. -/
instance isQuasicoherent_coproduct {ι : Type v} (F : ι → X.Modules)
    [HasCoproduct F] [∀ i, (F i).IsQuasicoherent] :
    (∐ F).IsQuasicoherent :=
  sorry

/-- A colimit of a diagram of quasi-coherent modules on an algebraic space is quasi-coherent. -/
theorem isQuasicoherent_colimit {J : Type v} [Category.{w} J]
    (F : J ⥤ X.Modules) [HasColimit F]
    (hF : ∀ j, (F.obj j).IsQuasicoherent) :
    (colimit F).IsQuasicoherent :=
  sorry

variable {X}

/-- The kernel of a morphism of quasi-coherent modules on an algebraic space is quasi-coherent. -/
instance isQuasicoherent_kernel {F G : X.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G) :
    (kernel f).IsQuasicoherent :=
  sorry

/-- The cokernel of a morphism of quasi-coherent modules on an algebraic space is
quasi-coherent. -/
instance isQuasicoherent_cokernel {F G : X.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G) :
    (cokernel f).IsQuasicoherent :=
  sorry

/-- The tensor product of quasi-coherent modules on the small étale site of an algebraic space
is quasi-coherent. -/
instance isQuasicoherent_tensor
    (F G : SheafOfModules.RingedSite.ringedSiteModuleCategory.{u + 1, u, u, u}
      (smallEtaleTopology X) (commStructureSheaf X))
    [F.IsQuasicoherent] [G.IsQuasicoherent] :
    (SheafOfModules.RingedSite.moduleTensor F G).IsQuasicoherent :=
  sorry

/-- The lifted internal-Hom assertion and its specialization to the native module category.

The first conjunct retains the universe-lifted formulation needed by the local-Hom
construction.  The second conjunct exposes the original `X.Modules` conclusion and the
canonical lift comparison, so the lifted statement cannot be used without a transport back to
the native owner.
-/
theorem isQuasicoherent_internalHom_transport
    {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (∀ (F G : SheafOfModules.RingedSite.ringedSiteModuleCategory.{u + 1, u, u + 1, u + 1}
        (smallEtaleTopology X) (commStructureSheafLift X))
        (_ : F.IsFinitePresentation) (_ : G.IsQuasicoherent),
      ((ihom F).obj G).IsQuasicoherent) ∧
      (∀ (F G : X.Modules) (_ : F.IsFinitePresentation) (_ : G.IsQuasicoherent),
        (AlgebraicGeometry.AlgebraicSpace.Modules.InternalHom.obj F G).IsQuasicoherent ∧
          Nonempty (Modules.liftModule
              (AlgebraicGeometry.AlgebraicSpace.Modules.InternalHom.obj F G) ≅
            Modules.internalHom F G)) := by
  sorry

/-- Internal Hom from a finitely presented module to a quasi-coherent module on the small étale
site of an algebraic space is quasi-coherent. -/
instance isQuasicoherent_internalHom
    (F G : SheafOfModules.RingedSite.ringedSiteModuleCategory.{u + 1, u, u + 1, u + 1}
      (smallEtaleTopology X) (commStructureSheafLift X))
    [F.IsFinitePresentation] [G.IsQuasicoherent] :
    ((ihom F).obj G).IsQuasicoherent :=
  isQuasicoherent_internalHom_transport X |>.1 F G inferInstance inferInstance

/-- Internal Hom from a finitely presented module to a quasi-coherent module on an algebraic
space is quasi-coherent in the native `X.Modules` category. -/
instance isQuasicoherent_internalHom_native
    (F G : X.Modules) [F.IsFinitePresentation] [G.IsQuasicoherent] :
    (AlgebraicGeometry.AlgebraicSpace.Modules.InternalHom.obj F G).IsQuasicoherent :=
  (isQuasicoherent_internalHom_transport X |>.2 F G inferInstance inferInstance).1

end Modules

end AlgebraicGeometry.AlgebraicSpace
