module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.LocalizationAway

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w z

namespace SheafOfModules.LocalizationAway

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}} [UnivLE.{max u v, z}]

/-- Compatibility name for the canonical ringed-site derived-category structure.
This is an alias, not a second global instance. -/
noncomputable abbrev hasDerivedCategory :
    HasDerivedCategory.{max (max (max u v) w) (z + 1)}
      (SheafOfModules.{z} (SheafOfModules.RingedSite.ringSheaf J O)) :=
  _root_.RingedSite.Hom.moduleCat_hasDerivedCategory (RingedSite.ofCommRingSheaf J O)

/-- Compatibility carrier for localization away. The owner is `RingedSite.Hom.ModuleDerived`;
0998 and 0999 both use this derived category. -/
abbrev Derived (O : Sheaf J CommRingCat.{w}) :=
  _root_.RingedSite.Hom.ModuleDerived.{z} (RingedSite.ofCommRingSheaf J O)

/-- Compatibility form of exactness of the canonical slice restriction (RL-0876). -/
theorem overPreservesFiniteLimits (U : C) :
    PreservesFiniteLimits
      (overFunctor (SheafOfModules.RingedSite.ringSheaf J O) U) :=
  SheafOfModules.Localization.restriction_preservesFiniteLimits _ U

/-- Compatibility form of exactness of the canonical slice restriction (RL-0876). -/
theorem overPreservesFiniteColimits (U : C) :
    PreservesFiniteColimits
      (overFunctor (SheafOfModules.RingedSite.ringSheaf J O) U) :=
  SheafOfModules.Localization.restriction_preservesFiniteColimits _ U

/-- Compatibility alias for the canonical exact slice restriction. -/
noncomputable abbrev restrictionExact (U : C) :
    ExactFunctor (RingedSite.ModuleCat.{z} (RingedSite.ofCommRingSheaf J O))
      (RingedSite.ModuleCat.{z} ((RingedSite.ofCommRingSheaf J O).localization U)) :=
  _root_.RingedSite.Hom.ModuleDerived.localizedRestrictionExact (O := O) U

/-- Compatibility alias for the canonical local-section natural action. -/
noncomputable abbrev sectionActionNatTrans (U : C) (f : O.obj.obj (op U)) :
    _root_.RingedSite.Hom.localizedRestriction.{z} (RingedSite.ofCommRingSheaf J O) U ⟶
      _root_.RingedSite.Hom.localizedRestriction.{z} (RingedSite.ofCommRingSheaf J O) U :=
  _root_.RingedSite.Hom.ModuleDerived.localSectionActionNatTrans U f

/-- Compatibility alias for multiplication on the canonical derived restriction. -/
noncomputable abbrev sectionAction
    (K : Derived.{u, v, w, z} O) (U : C) (f : O.obj.obj (op U)) :
    End ((_root_.RingedSite.Hom.localizedRestrictionDerived.{z}
      (RingedSite.ofCommRingSheaf J O) U).obj K) :=
  _root_.RingedSite.Hom.ModuleDerived.localSectionAction K U f

/-- Compatibility alias for the unique owner of the tower defining `T(K|_U, f)`. -/
abbrev tower
    (K : Derived.{u, v, w, z} O) (U : C) (f : O.obj.obj (op U)) :
    SequentialInverseSystem
      (_root_.RingedSite.Hom.ModuleDerived.{z}
        ((RingedSite.ofCommRingSheaf J O).localization U)) :=
  _root_.RingedSite.Hom.ModuleDerived.localizationAwayTower K U f

end SheafOfModules.LocalizationAway
