module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of complexes along arbitrary morphisms of ringed topoi

The module inverse image attached to `RingedSite.ToposHom` is additive, hence acts degreewise on
unbounded cochain complexes.  The resulting functor is explicit data and does not depend on a
presentation of the morphism by a functor between sites.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]

/-- Module pullback along an arbitrary morphism of ringed topoi is additive. -/
theorem modulePullback_additive
    (f : ToposHom X Y)
    [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint] :
    f.modulePullback.Additive := by
  letI := f.toTopos.moduleInverseImage_additive Y.structureSheaf
  unfold modulePullback
  infer_instance

/-- Pullback of modules along an arbitrary morphism of ringed topoi, applied degreewise to
unbounded cochain complexes. -/
@[stacks 03D6 "complexes, ringed-topos"]
noncomputable def modulePullbackComplex
    (f : ToposHom X Y)
    [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint] :
    CochainComplex (SheafOfModules.{w} Y.structureSheaf) ℤ ⥤
      CochainComplex (SheafOfModules.{w} X.structureSheaf) ℤ :=
  @Functor.mapHomologicalComplex _ _ _ _ _ _ _ f.modulePullback
    (@Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ f.modulePullback
      (modulePullback_additive f)) (up ℤ)

/-- Module pullback induces the degreewise pullback functor on cochain homotopy categories. -/
noncomputable def modulePullbackHomotopy
    (f : ToposHom X Y)
    [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint] :
    HomotopyCategory (SheafOfModules.{w} Y.structureSheaf) (up ℤ) ⥤
      HomotopyCategory (SheafOfModules.{w} X.structureSheaf) (up ℤ) :=
  @Functor.mapHomotopyCategory _ _ _ _ _ _ _ f.modulePullback
    (modulePullback_additive f) (up ℤ)

namespace modulePullbackComplex

/-- In every degree, ringed-topos complex pullback is the underlying module pullback. -/
@[simp]
theorem obj_X
    (f : ToposHom X Y)
    [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]
    (K : CochainComplex (SheafOfModules.{w} Y.structureSheaf) ℤ) (n : ℤ) :
    ((f.modulePullbackComplex).obj K).X n = f.modulePullback.obj (K.X n) := rfl

/-- Complex pullback uses the actual geometric inverse image, followed by the actual
extension of scalars. This is a definitional factorization, including the action on maps. -/
theorem factorization
    (f : ToposHom X Y)
    [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint] :
    f.modulePullbackComplex =
      @Functor.mapHomologicalComplex _ _ _ _ _ _ _
        (f.toTopos.moduleInverseImage Y.structureSheaf)
        (by
          letI := f.toTopos.moduleInverseImage_additive Y.structureSheaf
          infer_instance) (up ℤ) ⋙
      (SheafOfModules.ChangeOfRings.extendScalars f.structureMap).mapHomologicalComplex
        (up ℤ) := rfl

/-- The geometric part of pullback preserves every quasi-isomorphism. Exactness comes
from finite-limit preservation and the coefficient-varying module adjunction. -/
theorem geometric_map_quasiIso
    [HasSheafify X.siteTopology AddCommGrpCat.{w}]
    [X.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify Y.siteTopology AddCommGrpCat.{w}]
    [Y.siteTopology.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (f : ToposHom X Y)
    {K L : CochainComplex (SheafOfModules.{w} Y.structureSheaf) ℤ}
    (a : K ⟶ L) (ha : QuasiIso a) :
    QuasiIso ((@Functor.mapHomologicalComplex _ _ _ _ _ _ _
      (f.toTopos.moduleInverseImage Y.structureSheaf)
      (by
        letI := f.toTopos.moduleInverseImage_additive Y.structureSheaf
        infer_instance) (up ℤ)).map a) := by
  let G := f.toTopos.moduleInverseImage Y.structureSheaf
  letI : G.Additive := f.toTopos.moduleInverseImage_additive Y.structureSheaf
  letI : CategoryTheory.Limits.PreservesFiniteLimits G :=
    f.toTopos.moduleInverseImage_preservesFiniteLimits Y.structureSheaf
  letI : CategoryTheory.Limits.PreservesColimits G :=
    (f.toTopos.moduleAdjunction Y.structureSheaf).leftAdjoint_preservesColimits
  letI : QuasiIso a := ha
  exact HomologicalComplex.quasiIso_map_of_preservesHomology a G

end modulePullbackComplex

end RingedSite.ToposHom
