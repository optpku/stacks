module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek.Localization
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import ReasLib.CategoryTheory.Sites.PrecoverageSite
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

-- The site-precoverage import also exposes point/cofiltered-category instances. Use Mathlib's
-- proved identity case directly, so downstream same-site pullbacks do not search those paths.
attribute [instance] CategoryTheory.RepresentablyFlat.id

-- Local instance justification (defeq pin): the imported ModuleDerived and localized ModuleCat aliases use the standard homotopy localization; this fallback is definitionally the same quotient as the named moduleCat_hasDerivedCategory and does not choose another derived model.
attribute [local instance] HasDerivedCategory.standard
  RingedSite.Cocontinuous.moduleLowerShriek.additive

open CategoryTheory
open ComplexShape

noncomputable section

universe z uC vC uD vD w

namespace RingedSite.Cocontinuous.moduleLowerShriek

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

open SheafOfModules.Localization

/-- The homotopy-to-derived lower-shriek presentation. -/
@[stacks 07AC "derived lower-shriek presentation"]
noncomputable abbrev toDerived
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w}) [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{z} R ⥤
        SheafOfModules.{z} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint] :
    RingedSite.Hom.ModuleHomotopy.{z}
        (moduleInverseImage.source (J := J) (K := K) f R) ⥤
      RingedSite.Hom.ModuleDerived.{z}
        (moduleInverseImage.target (K := K) R) :=
  (RingedSite.Cocontinuous.moduleLowerShriek
      (J := J) (K := K) (h := h) f R).mapHomotopyCategory (up ℤ) ⋙
    RingedSite.Hom.moduleLocalization
      (moduleInverseImage.target (K := K) R)

/-- The total-derived lower-shriek presentation is defined at every source object. -/
@[stacks 07AC "pointwise derived lower-shriek existence"]
theorem toDerived.everywhereDefined
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w})
    [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{z} R ⥤
        SheafOfModules.{z} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint] :
    Functor.LeftDerived.EverywhereDefined
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis
        (moduleInverseImage.source (J := J) (K := K) f R)) := sorry

namespace toDerived

/-- Existence of the total left-derived lower-shriek functor in a continuous presentation. -/
@[stacks 07AC "derived lower-shriek existence"]
theorem hasLeftDerived
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w})
    [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{z} R ⥤
        SheafOfModules.{z} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint] :
    Functor.HasLeftDerivedFunctor
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{z}
        (moduleInverseImage.source (J := J) (K := K) f R)) := sorry

end toDerived

/-- The total left-derived lower-shriek functor for a supplied derived-existence witness.
The source existence theorem is kept separate from this data construction. -/
@[stacks 07AC "derived lower shriek"]
noncomputable abbrev derived
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w})
    [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{z} R ⥤
        SheafOfModules.{z} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{z}
        (moduleInverseImage.source (J := J) (K := K) f R))] :
    RingedSite.Hom.ModuleDerived.{z}
        (moduleInverseImage.source (J := J) (K := K) f R) ⥤
      RingedSite.Hom.ModuleDerived.{z}
        (moduleInverseImage.target (K := K) R) :=
  Functor.totalLeftDerived
    (toDerived (J := J) (K := K) (h := h) f R)
    (RingedSite.Hom.moduleLocalization
      (moduleInverseImage.source (J := J) (K := K) f R))
    (RingedSite.Hom.ModuleQis.{z}
      (moduleInverseImage.source (J := J) (K := K) f R))

namespace derived

/-- The absolute-derived pair condition for the site-presentation lower-shriek adjunction.
This is a caller-supplied certificate for the chosen total-derived models. -/
abbrev HasPair
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w})
    [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{z} R ⥤
        SheafOfModules.{z} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{z}
        (moduleInverseImage.source (J := J) (K := K) f R))] : Prop :=
    CategoryTheory.Adjunction.TotalDerived.HasPair
      (G := (RingedSite.Cocontinuous.moduleLowerShriek
        (J := J) (K := K) (h := h) f R).mapHomotopyCategory (up ℤ))
      (F := (RingedSite.Cocontinuous.moduleInverseImage
        (J := J) (K := K) f R).mapHomotopyCategory (up ℤ))
      (RingedSite.Hom.ModuleQis.{z}
        (moduleInverseImage.source (J := J) (K := K) f R))
      (RingedSite.Hom.ModuleQis.{z}
        (moduleInverseImage.target (K := K) R))
      (L1 := RingedSite.Hom.moduleLocalization
        (moduleInverseImage.source (J := J) (K := K) f R))
      (L2 := RingedSite.Hom.moduleLocalization
        (moduleInverseImage.target (K := K) R))

/-- The lower-shriek/inverse-image adjunction has the absolute-derived pair property.
This existence statement is not registered as a data-selecting instance. -/
@[stacks 07AC "derived adjunction certificate"]
theorem hasPair
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w})
    [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{z} R ⥤
        SheafOfModules.{z} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{z}
        (moduleInverseImage.source (J := J) (K := K) f R))] :
    HasPair (J := J) (K := K) (h := h) f R := sorry

/-- The total-derived lower-shriek/inverse-image adjunction used to construct the canonical
exact-derived adjunction. -/
@[stacks 07AC "total-derived adjunction"]
noncomputable def totalAdjunction
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w})
    [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{z} R ⥤
        SheafOfModules.{z} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{z}
        (moduleInverseImage.source (J := J) (K := K) f R))]
    [HasPair (J := J) (K := K) (h := h) f R] :
    moduleLowerShriek.derived (J := J) (K := K) (h := h) f R ⊣
      moduleInverseImage.totalDerived (J := J) (K := K) f R :=
  CategoryTheory.Adjunction.TotalDerived.HasPair.derived
    (Adjunction.mapHomotopyCategoryAdjunction
      (moduleLowerShriek.adjunction (J := J) (K := K) (h := h) f R))
    (RingedSite.Hom.ModuleQis.{z}
      (moduleInverseImage.source (J := J) (K := K) f R))
    (RingedSite.Hom.ModuleQis.{z}
      (moduleInverseImage.target (K := K) R))

/-- The derived lower-shriek is left adjoint to the exact derived module inverse image. -/
@[stacks 07AC "derived adjunction", stacks 07AD "derived Hom equivalence"]
noncomputable def adjunction
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w})
    [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{z} R ⥤
        SheafOfModules.{z} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{z}
        (moduleInverseImage.source (J := J) (K := K) f R))]
    [HasPair (J := J) (K := K) (h := h) f R] :
    moduleLowerShriek.derived (J := J) (K := K) (h := h) f R ⊣
      moduleInverseImage.derived (J := J) (K := K) f R :=
  (totalAdjunction (J := J) (K := K) (h := h) f R).ofNatIsoRight
    (moduleInverseImage.totalDerivedIso (J := J) (K := K) f R)

/-- The derived lower-shriek/inverse-image Hom equivalence. -/
@[stacks 07AD "derived Hom equivalence"]
noncomputable def homEquiv
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w})
    [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{z} R ⥤
        SheafOfModules.{z} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{z}
        (moduleInverseImage.source (J := J) (K := K) f R))]
    [HasPair (J := J) (K := K) (h := h) f R]
    (M : RingedSite.Hom.ModuleDerived.{z}
      (moduleInverseImage.source (J := J) (K := K) f R))
    (N : RingedSite.Hom.ModuleDerived.{z}
      (moduleInverseImage.target (K := K) R)) :
    ((moduleLowerShriek.derived (J := J) (K := K) (h := h) f R).obj M ⟶ N) ≃
      (M ⟶ (moduleInverseImage.derived
        (J := J) (K := K) f R).obj N) :=
  (adjunction (J := J) (K := K) (h := h) f R).homEquiv M N

/-- The derived lower-shriek/inverse-image Hom equivalence in the source-facing orientation. -/
@[stacks 07AD "derived Hom equivalence, inverse-image orientation"]
noncomputable def homEquivSymm
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w})
    [UnivLE.{max uC vC, z}] [UnivLE.{max uD vD, z}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{z} R ⥤
        SheafOfModules.{z} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{z}
        (moduleInverseImage.source (J := J) (K := K) f R))]
    [HasPair (J := J) (K := K) (h := h) f R]
    (M : RingedSite.Hom.ModuleDerived.{z}
      (moduleInverseImage.source (J := J) (K := K) f R))
    (N : RingedSite.Hom.ModuleDerived.{z}
      (moduleInverseImage.target (K := K) R)) :
    (M ⟶ (moduleInverseImage.derived
      (J := J) (K := K) f R).obj N) ≃
      ((moduleLowerShriek.derived (J := J) (K := K) (h := h) f R).obj M ⟶ N) :=
  (homEquiv (J := J) (K := K) (h := h) f R M N).symm

/-- The homotopy-category model of the localized structure module at `U`. -/
@[stacks 07AC "homotopy generator"]
noncomputable abbrev structureModuleHomotopy
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w}) (U : C)
    [HasLowerShriek.{w}
      (inverseImageRingSheaf (J := J) (K := K) f R)]
    [UnivLE.{max uC vC, w}] :
    RingedSite.Hom.ModuleHomotopy.{w}
      (moduleInverseImage.source (J := J) (K := K) f R) :=
  (HomotopyCategory.singleFunctor
      (ModuleCat.{w} (moduleInverseImage.source (J := J) (K := K) f R)) 0).obj
    (structureModule (inverseImageRingSheaf (J := J) (K := K) f R) U)

/-- The localized structure module computes lower-shriek's total left-derived value.

Here `P` presents the source topology by covering families in the sense of Stacks.
Continuity for these families preserves their images and pullbacks along their members;
this is the hypothesis used in the Čech argument of Stacks, Tag 07AB, to show that
restricted target injectives are pre-limp. Mathlib's `Functor.IsContinuous` alone only
asserts preservation of sheaves and does not suffice for this computation.
Only pullbacks along selected covering arrows are required, not all finite limits. -/
@[stacks 07AC "generator computes derived lower shriek"]
theorem structureModuleComputesAt
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w}) (U : C)
    (P : Precoverage C) [P.IsSite] (hP : P.toGrothendieck = J)
    [Functor.Precoverage.IsContinuous f P K.toPrecoverage]
    [HasLowerShriek.{w}
      (inverseImageRingSheaf (J := J) (K := K) f R)]
    [HasLowerShriek.{w} R]
    [UnivLE.{max uC vC, w}] [UnivLE.{max uD vD, w}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{w} R ⥤
        SheafOfModules.{w} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint] :
    Functor.LeftDerived.ComputesAt
      (moduleLowerShriek.toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{w}
        (moduleInverseImage.source (J := J) (K := K) f R))
      (structureModuleHomotopy f R U) := sorry

/-- On a localized structure module, derived lower-shriek is computed by ordinary lower-shriek. -/
@[stacks 07AC "derived-to-underived generator isomorphism"]
noncomputable def structureModuleToUnderivedIso
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w}) (U : C)
    [HasLowerShriek.{w}
      (inverseImageRingSheaf (J := J) (K := K) f R)]
    [HasLowerShriek.{w} R]
    [UnivLE.{max uC vC, w}] [UnivLE.{max uD vD, w}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{w} R ⥤
        SheafOfModules.{w} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint]
    [Functor.HasPointwiseLeftDerivedFunctor
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{w}
        (moduleInverseImage.source (J := J) (K := K) f R))]
    (h_compute : Functor.LeftDerived.ComputesAt
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{w}
        (moduleInverseImage.source (J := J) (K := K) f R))
      (structureModuleHomotopy f R U)) :
    (moduleLowerShriek.derived (J := J) (K := K) (h := h) f R).obj
      ((DerivedCategory.singleFunctor
        (ModuleCat.{w} (moduleInverseImage.source (J := J) (K := K) f R)) 0).obj
        (structureModule (inverseImageRingSheaf (J := J) (K := K) f R) U)) ≅
      (DerivedCategory.singleFunctor
        (ModuleCat.{w} (moduleInverseImage.target (K := K) R)) 0).obj
        ((RingedSite.Cocontinuous.moduleLowerShriek (J := J) (K := K) (h := h) f R).obj
          (structureModule (inverseImageRingSheaf (J := J) (K := K) f R) U)) :=
  (Functor.LeftDerived.ComputesAt.counitIso
      (moduleLowerShriek.toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{w}
        (moduleInverseImage.source (J := J) (K := K) f R))
      (RingedSite.Hom.moduleLocalization
        (moduleInverseImage.source (J := J) (K := K) f R))
      (structureModuleHomotopy f R U) h_compute) ≪≫
    (Functor.Homotopy.singleIso
      (RingedSite.Cocontinuous.moduleLowerShriek (J := J) (K := K) (h := h) f R)
      0).app (structureModule (inverseImageRingSheaf (J := J) (K := K) f R) U)

/-- Lemma 21.37.2 (07AC): derived lower-shriek carries the localized structure module at `U`
to the localized structure module at `f.obj U`. -/
@[stacks 07AC "derived generator isomorphism"]
noncomputable def structureModuleIso
    (f : C ⥤ D) [f.IsContinuous J K] [f.IsCocontinuous J K]
    (R : Sheaf K RingCat.{w}) (U : C)
    [HasLowerShriek.{w}
      (inverseImageRingSheaf (J := J) (K := K) f R)]
    [HasLowerShriek.{w} R]
    [UnivLE.{max uC vC, w}] [UnivLE.{max uD vD, w}]
    [h : (moduleInverseImage (J := J) (K := K) f R :
      SheafOfModules.{w} R ⥤
        SheafOfModules.{w} (inverseImageRingSheaf (J := J) (K := K) f R)).IsRightAdjoint]
    [Functor.HasPointwiseLeftDerivedFunctor
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{w}
        (moduleInverseImage.source (J := J) (K := K) f R))]
    (h_compute : Functor.LeftDerived.ComputesAt
      (toDerived (J := J) (K := K) (h := h) f R)
      (RingedSite.Hom.ModuleQis.{w}
        (moduleInverseImage.source (J := J) (K := K) f R))
      (structureModuleHomotopy f R U)) :
    (moduleLowerShriek.derived (J := J) (K := K) (h := h) f R).obj
      ((DerivedCategory.singleFunctor
        (ModuleCat.{w} (moduleInverseImage.source (J := J) (K := K) f R)) 0).obj
        (structureModule (inverseImageRingSheaf (J := J) (K := K) f R) U)) ≅
      (DerivedCategory.singleFunctor
        (ModuleCat.{w} (moduleInverseImage.target (K := K) R)) 0).obj
        (structureModule R (f.obj U)) :=
  structureModuleToUnderivedIso (h := h) f R U h_compute ≪≫
    (DerivedCategory.singleFunctor
      (ModuleCat.{w} (moduleInverseImage.target (K := K) R)) 0).mapIso
      (moduleLowerShriek.structureModuleIso (h := h) f R U)

end derived

end RingedSite.Cocontinuous.moduleLowerShriek
