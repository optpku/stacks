module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Equivalence

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale

/-- Modules on an algebraic space are sheaves of modules over its small étale structure
sheaf. -/
abbrev Modules {S : Scheme.{u}} (X : AlgebraicSpace S) :=
  SheafOfModules.{u} (structureSheaf X)

abbrev presentationEquivalence {S : Scheme.{u}} (X : AlgebraicSpace S) :
    site X ≌ smallEtaleSite X :=
  CategoryTheory.Equivalence.mk (toPresentation X) (fromPresentation X)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; rfl))
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext; rfl))

instance fromPresentation_isDenseSubsite {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (fromPresentation X).IsDenseSubsite (smallEtaleTopology X) (topology X) where
  isCoverDense' :=
    let e := presentationEquivalence X
    inferInstanceAs (e.inverse.IsCoverDense (topology X))
  isLocallyFull' :=
    let e := presentationEquivalence X
    inferInstanceAs (e.inverse.IsLocallyFull (topology X))
  isLocallyFaithful' :=
    let e := presentationEquivalence X
    inferInstanceAs (e.inverse.IsLocallyFaithful (topology X))
  functorPushforward_mem_iff {U R} :=
    (fromPresentation_topology_iff (U := U) R).symm

instance toPresentation_isContinuous {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (toPresentation X).IsContinuous (topology X) (smallEtaleTopology X) :=
  let e := presentationEquivalence X
  (@CategoryTheory.Equivalence.eq_inducedTopology_of_isDenseSubsite
      (site X) _ (topology X)
      (smallEtaleSite X) _ (smallEtaleTopology X) e
      (fromPresentation_isDenseSubsite X)) ▸
    inferInstanceAs
      (e.functor.IsContinuous (topology X)
        (e.inverse.inducedTopology (topology X)))

instance presentationEquivalence_functor_isContinuous {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    (presentationEquivalence X).functor.IsContinuous (topology X) (smallEtaleTopology X) := by
  change (toPresentation X).IsContinuous (topology X) (smallEtaleTopology X)
  infer_instance

instance presentationEquivalence_inverse_isContinuous {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    (presentationEquivalence X).inverse.IsContinuous (smallEtaleTopology X) (topology X) := by
  change (fromPresentation X).IsContinuous (smallEtaleTopology X) (topology X)
  infer_instance

def toPresentationSchemeProjection {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (toPresentation X) ⋙ smallEtaleToScheme X ⟶ SmallEtale.toScheme X where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

def fromPresentationSchemeProjection {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (fromPresentation X) ⋙ SmallEtale.toScheme X ⟶ smallEtaleToScheme X where
  app _ := 𝟙 _
  naturality _ _ _ := rfl

noncomputable def toSmallEtaleStructureSheafMap {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    SmallEtale.structureSheaf X ⟶
      ((toPresentation X).sheafPushforwardContinuous RingCat.{u}
        (topology X) (smallEtaleTopology X)).obj
        (AlgebraicGeometry.AlgebraicSpace.structureSheaf X) :=
  Scheme.Site.structureSheafMap
    (topology X) (smallEtaleTopology X)
    (SmallEtale.toScheme X) (smallEtaleToScheme X)
    (toPresentation X) (toPresentationSchemeProjection X)
    (SmallEtale.structurePresheaf_isSheaf X)
    (AlgebraicGeometry.AlgebraicSpace.structurePresheaf_isSheaf X)

noncomputable def fromSmallEtaleStructureSheafMap {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    AlgebraicGeometry.AlgebraicSpace.structureSheaf X ⟶
      ((fromPresentation X).sheafPushforwardContinuous RingCat.{u}
        (smallEtaleTopology X) (topology X)).obj
        (SmallEtale.structureSheaf X) :=
  Scheme.Site.structureSheafMap
    (smallEtaleTopology X) (topology X)
    (smallEtaleToScheme X) (SmallEtale.toScheme X)
    (fromPresentation X) (fromPresentationSchemeProjection X)
    (AlgebraicGeometry.AlgebraicSpace.structurePresheaf_isSheaf X)
    (SmallEtale.structurePresheaf_isSheaf X)

theorem modulesEquivalence_hom_comp {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Functor.whiskerRight (NatTrans.op (presentationEquivalence X).counit)
        (AlgebraicGeometry.AlgebraicSpace.structureSheaf X).obj =
      (fromSmallEtaleStructureSheafMap X).hom ≫
        (presentationEquivalence X).inverse.op.whiskerLeft
          (toSmallEtaleStructureSheafMap X).hom := by
  ext U
  rfl

theorem modulesEquivalence_comp_unit {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (toSmallEtaleStructureSheafMap X).hom ≫
        (presentationEquivalence X).functor.op.whiskerLeft
          (fromSmallEtaleStructureSheafMap X).hom ≫
        Functor.whiskerRight (NatTrans.op (presentationEquivalence X).unit)
          (SmallEtale.structureSheaf X).obj = 𝟙 _ := by
  ext U
  rfl

/-- The module categories on the canonical and chart-presentation small étale sites are
canonically equivalent through the site equivalence and the global-sections structure sheaves. -/
noncomputable def modulesEquivalence {S : Scheme.{u}} (X : AlgebraicSpace S) :
    AlgebraicGeometry.AlgebraicSpace.Modules X ≌ Modules X :=
  SheafOfModules.pushforwardPushforwardEquivalence
    (presentationEquivalence X)
    (toSmallEtaleStructureSheafMap X)
    (fromSmallEtaleStructureSheafMap X)
    (modulesEquivalence_hom_comp X)
    (modulesEquivalence_comp_unit X)

end AlgebraicGeometry.AlgebraicSpace.SmallEtale
