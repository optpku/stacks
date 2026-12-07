module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Pullback.Complex.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential graded module pullback for ringed topoi

This is the geometric specialization of the generic DG-module base-change construction.  The
complex functor is fixed to the inverse-image functor of a `RingedSite.ToposHom`; the displayed
DG-algebra map is the only coefficient datum supplied by a caller.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom

variable {CX : Type uX} [Category.{vX} CX]
variable {CY : Type uY} [Category.{vY} CY]
variable {JX : GrothendieckTopology CX} {JY : GrothendieckTopology CY}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JX.HasSheafCompose (forget RingCat.{w})]
variable [JY.HasSheafCompose (forget RingCat.{w})]
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}

variable (f : ToposHom (ofCommRingSheaf JX OX) (ofCommRingSheaf JY OY))
variable [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]

attribute [local instance] modulePullbackComplex.monoidal

/-- The DGA functor induced by the actual strong-monoidal inverse image on complexes. -/
noncomputable def toposPullbackDGA : DGA(OY) ⥤ DGA(OX) := by
  exact @SheafOfModules.RingedSite.DifferentialGradedAlgebra.map
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ OY OX f.modulePullbackComplex
    (modulePullbackComplex.monoidal f).toLaxMonoidal

/-- Pullback of right DG modules along the actual inverse image of a ringed-topos morphism.

The object is obtained by transporting the right module along
`f.modulePullbackComplex` and extending scalars along the displayed DG-algebra map.  In
particular, no arbitrary complex functor or monoidal structure is an argument of this definition.
-/
@[stacks 0FRU "ringed-topos differential graded module pullback"]
noncomputable def toposDGModulePullback {A : DGA(OX)} {B : DGA(OY)}
    (φ : (toposPullbackDGA f).obj B ⟶ A) :
    Mod(B, d) ⥤ Mod(A, d) :=
  letI : f.modulePullbackComplex.Monoidal := modulePullbackComplex.monoidal f
  SheafOfModules.RingedSite.DifferentialGradedModule.baseChange
    f.modulePullbackComplex φ

noncomputable def toposDGModulePullbackRight {A : DGA(OX)} {B : DGA(OY)}
    (φ : (toposPullbackDGA f).obj B ⟶ A) (M : Mod(B, d)) :
    CategoryTheory.Bimod.RightModule A.toMon :=
  (f.modulePullbackComplex.baseChangeRight B.toMon
    (SheafOfModules.RingedSite.DifferentialGradedAlgebra.mapHomToMon
      f.modulePullbackComplex φ)).obj
    (SheafOfModules.RingedSite.DifferentialGradedModule.toBimod M)

/-- The underlying complex of geometric DG pullback is the carrier of the transported and
extended right-module object. -/
@[simp]
theorem toposDGModulePullback_obj_toComplex {A : DGA(OX)} {B : DGA(OY)}
    (φ : (toposPullbackDGA f).obj B ⟶ A)
    (M : Mod(B, d)) :
    ((toposDGModulePullback f φ).obj M).toComplex =
      (toposDGModulePullbackRight f φ M).X := by
  letI : f.modulePullbackComplex.Monoidal := modulePullbackComplex.monoidal f
  exact SheafOfModules.RingedSite.DifferentialGradedModule.baseChange_obj_toComplex
    f.modulePullbackComplex φ M

/-- The homogeneous action of geometric DG pullback is extracted from the right-module action
after scalar extension. -/
theorem toposDGModulePullback_obj_smul {A : DGA(OX)} {B : DGA(OY)}
    (φ : (toposPullbackDGA f).obj B ⟶ A)
    (M : Mod(B, d)) (n m : ℤ) :
    ((toposDGModulePullback f φ).obj M).smul n m =
      HomologicalComplex.Monoidal.tensorHomComponent
        (toposDGModulePullbackRight f φ M).actRight n m := by
  change (SheafOfModules.RingedSite.DifferentialGradedModule.ofBimod
    (toposDGModulePullbackRight f φ M)).smul n m = _
  exact SheafOfModules.RingedSite.DifferentialGradedModule.ofBimod_smul
    (toposDGModulePullbackRight f φ M) n m

attribute [simp] toposDGModulePullback_obj_smul

/-- The differential of geometric DG pullback is the differential of the transported and extended
right-module carrier. -/
@[simp]
theorem toposDGModulePullback_obj_d {A : DGA(OX)} {B : DGA(OY)}
    (φ : (toposPullbackDGA f).obj B ⟶ A)
    (M : Mod(B, d)) (n : ℤ) :
    ((toposDGModulePullback f φ).obj M).toComplex.d n (n + 1) =
      (toposDGModulePullbackRight f φ M).X.d n (n + 1) := by
  rfl

end RingedSite.ToposHom

end
