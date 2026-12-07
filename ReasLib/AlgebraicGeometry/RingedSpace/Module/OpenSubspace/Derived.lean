module

public import ReasLib.CategoryTheory.Preadditive.HomCongr

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Localization.Equivalence
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition.Coherence
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.ExtensionByZero.Basic
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived restriction to open subspaces

This file owns derived categories of modules on open subspaces and the functors induced by
restriction.  The comparison isomorphisms are stated at the `mapDerivedCategory` level so that
downstream arguments can work directly with complexes and with arbitrary derived objects.
-/

open AlgebraicGeometry
open CategoryTheory
open ComplexShape
open TopologicalSpace

noncomputable section

universe u uA uB uC vA vB vC wA wB wC

namespace AlgebraicGeometry.RingedSpace

/-- The derived category `D(𝒪_U)` of modules on the open subspace `U` of `X`. -/
@[stacks 08DP "derived category on an open subspace"]
abbrev moduleDerivedOnOpen (X : RingedSpace.{u}) (U : Opens X.carrier) :=
  DerivedCategory (openSubspaceModuleCategory X U)

/-- Restriction of a derived `𝒪_X`-module to the open subspace `U`. -/
@[stacks 08DP "derived restriction to an open subspace"]
abbrev moduleRestrictionToOpenDerived
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    DerivedCategory (RingedSpace.Modules X) ⥤ moduleDerivedOnOpen X U :=
  (OpenSubspace.Restriction.exact X U).mapDerivedCategory

/-- Restriction of bounded-below derived `𝒪_X`-modules to the open subspace `U`. -/
@[stacks 01E5 "bounded-below derived restriction to an open subspace"]
noncomputable abbrev moduleRestrictionToOpenDerivedPlus
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    DerivedCategory.Plus (RingedSpace.Modules X) ⥤
      DerivedCategory.Plus (openSubspaceModuleCategory X U) :=
  ExactFunctor.Derived.Plus.functor (OpenSubspace.Restriction.exact X U)

/-- Forgetting the bounded-below restriction recovers derived restriction on the ambient
derived categories. -/
@[stacks 01E5 "bounded-below restriction and ambient derived restriction"]
noncomputable abbrev moduleRestrictionToOpenDerivedPlusCompιIso
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    moduleRestrictionToOpenDerivedPlus X U ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ moduleRestrictionToOpenDerived X U :=
  ExactFunctor.Derived.Plus.compιIso (OpenSubspace.Restriction.exact X U)

/-- Derived restriction to an open subspace is additive. -/
theorem moduleRestrictionToOpenDerived_additive
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (moduleRestrictionToOpenDerived X U).Additive := by
  infer_instance

/-- The canonical comparison between derived restriction of `K` and the derived object of its
restricted cochain complex. -/
abbrev moduleRestrictionToOpenDerivedFactors
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K : CochainComplex (RingedSpace.Modules X) ℤ) :
    (moduleRestrictionToOpenDerived X U).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj ((moduleRestrictionComplexToOpen X U).obj K) :=
  (OpenSubspace.Restriction.exact X U).obj.mapDerivedCategoryFactors.app K

/-- The comparison for derived restriction is natural in a morphism of cochain complexes. -/
theorem OpenSubspace.Restriction.derivedFactors_naturality
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    {K L : CochainComplex (RingedSpace.Modules X) ℤ} (f : K ⟶ L) :
    (moduleRestrictionToOpenDerived X U).map (DerivedCategory.Q.map f) ≫
        (moduleRestrictionToOpenDerivedFactors X U L).hom =
      (moduleRestrictionToOpenDerivedFactors X U K).hom ≫
        DerivedCategory.Q.map ((moduleRestrictionComplexToOpen X U).map f) := by
  exact (OpenSubspace.Restriction.exact X U).obj.mapDerivedCategoryFactors.hom.naturality f

namespace OpenSubspace.Restriction

/-- Restriction between nested open subspaces is additive. -/
theorem betweenAdditive (X : RingedSpace.{u})
    {W U : Opens X.carrier} (h : W ≤ U) :
    (moduleRestrictionBetweenOpens X h).Additive := by
  exact (rightExactFunctor_le_additiveFunctor _ _) _ (betweenIsExact X h).2

/-- Restriction between nested open subspaces preserves finite limits. -/
theorem betweenPreservesFiniteLimits (X : RingedSpace.{u})
    {W U : Opens X.carrier} (h : W ≤ U) :
    Limits.PreservesFiniteLimits (moduleRestrictionBetweenOpens X h) :=
  (betweenIsExact X h).1

/-- Restriction between nested open subspaces preserves finite colimits. -/
theorem betweenPreservesFiniteColimits (X : RingedSpace.{u})
    {W U : Opens X.carrier} (h : W ≤ U) :
    Limits.PreservesFiniteColimits (moduleRestrictionBetweenOpens X h) :=
  (betweenIsExact X h).2

/-- Restriction between the derived categories of modules on nested open subspaces. -/
@[stacks 08DP "derived restriction between open subspaces"]
abbrev derivedBetween
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    moduleDerivedOnOpen X U ⥤ moduleDerivedOnOpen X W :=
  (betweenExact X h).mapDerivedCategory

/-- Derived restriction between nested open subspaces is additive. -/
theorem derivedBetweenAdditive
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    (derivedBetween X h).Additive := by
  infer_instance

/-- The morphism associated to the reflexive inclusion of opens is the identity. -/
theorem betweenMorphism_refl (X : RingedSpace.{u}) (U : Opens X.carrier) :
    restrictedMorphismBetweenOpens X (le_refl U) = 𝟙 _ := by
  apply (cancel_mono (X.ofRestrict U.isOpenEmbedding)).mp
  simpa only [Category.id_comp] using restrictedMorphismBetweenOpens_fac X (le_refl U)

/-- The morphisms associated to inclusions of opens compose strictly. -/
theorem betweenMorphism_trans (X : RingedSpace.{u})
    {T W U : Opens X.carrier} (hTW : T ≤ W) (hWU : W ≤ U) :
    restrictedMorphismBetweenOpens X hTW ≫ restrictedMorphismBetweenOpens X hWU =
      restrictedMorphismBetweenOpens X (hTW.trans hWU) := by
  apply (cancel_mono (X.ofRestrict U.isOpenEmbedding)).mp
  rw [Category.assoc, restrictedMorphismBetweenOpens_fac,
    restrictedMorphismBetweenOpens_fac, restrictedMorphismBetweenOpens_fac]

/-- The canonical unit comparison for restriction between equal opens. -/
noncomputable def betweenIdIso (X : RingedSpace.{u}) (U : Opens X.carrier) :
    moduleRestrictionBetweenOpens X (le_refl U) ≅ 𝟭 (openSubspaceModuleCategory X U) :=
  eqToIso (congrArg RingedSpace.Hom.pullback (betweenMorphism_refl X U)) ≪≫
    RingedSpace.Hom.pullbackIdIso _

/-- The canonical derived unit comparison, induced by identity pullback. -/
noncomputable def derivedBetweenIdIso (X : RingedSpace.{u}) (U : Opens X.carrier) :
    derivedBetween X (le_refl U) ≅ 𝟭 (moduleDerivedOnOpen X U) :=
  ExactFunctor.MapDerivedCategory.mapIso
      (ObjectProperty.isoMk (exactFunctor _ _)
        (X := betweenExact X (le_refl U))
        (Y := ExactFunctor.id (openSubspaceModuleCategory X U)) (betweenIdIso X U)) ≪≫
    ExactFunctor.MapDerivedCategory.idFunctorIso (openSubspaceModuleCategory X U)

private theorem structureMap_id (A : RingedSpace.{u}) :
    RingedSpace.Hom.toRingCatSheafHom (𝟙 A) = 𝟙 A.ringCatSheaf := rfl

private theorem structureMap_comp {A B C : RingedSpace.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    RingedSpace.Hom.toRingCatSheafHom (f ≫ g) =
      RingedSpace.Hom.toRingCatSheafHom g ≫
        ((Opens.map g.hom.base).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology C.carrier)
          (Opens.grothendieckTopology B.carrier)).map
          (RingedSpace.Hom.toRingCatSheafHom f) := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackComposition_coherence
    {A B C D : RingedSpace.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (fg : A ⟶ C) (gh : B ⟶ D) (fgh : A ⟶ D)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hleft : f ≫ gh = fgh) (hright : fg ≫ h = fgh) :
    Functor.isoWhiskerRight
        ((RingedSpace.Hom.pullbackCompIso g h).symm ≪≫
          eqToIso (congrArg RingedSpace.Hom.pullback hgh)) (RingedSpace.Hom.pullback f) ≪≫
        ((RingedSpace.Hom.pullbackCompIso f gh).symm ≪≫
          eqToIso (congrArg RingedSpace.Hom.pullback hleft)) =
      Functor.associator (RingedSpace.Hom.pullback h) (RingedSpace.Hom.pullback g)
          (RingedSpace.Hom.pullback f) ≪≫
        Functor.isoWhiskerLeft (RingedSpace.Hom.pullback h)
          ((RingedSpace.Hom.pullbackCompIso f g).symm ≪≫
            eqToIso (congrArg RingedSpace.Hom.pullback hfg)) ≪≫
        ((RingedSpace.Hom.pullbackCompIso fg h).symm ≪≫
          eqToIso (congrArg RingedSpace.Hom.pullback hright)) := by
  subst fg
  subst gh
  subst fgh
  apply Iso.ext
  apply NatTrans.ext
  funext M
  have hc := congr_app (congrArg Iso.hom (SheafOfModules.pullback_assoc
    (RingedSpace.Hom.toRingCatSheafHom h) (RingedSpace.Hom.toRingCatSheafHom g)
    (RingedSpace.Hom.toRingCatSheafHom f))) M
  simpa only [RingedSpace.Hom.pullbackCompIso, Iso.symm_inv, Iso.symm_hom,
    Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, eqToIso_refl,
    Iso.refl_hom, Category.id_comp, Category.comp_id, structureMap_comp] using hc.symm

/-- The actual module restriction comparisons agree along a triple nesting
starting at the ambient space. -/
theorem compIso_associativity (X : RingedSpace.{u})
    {T W U : Opens X.carrier} (hTW : T ≤ W) (hWU : W ≤ U) :
    Functor.isoWhiskerRight (compIso X hWU) (moduleRestrictionBetweenOpens X hTW) ≪≫
        compIso X hTW =
      Functor.associator (moduleRestrictionToOpen X U)
          (moduleRestrictionBetweenOpens X hWU) (moduleRestrictionBetweenOpens X hTW) ≪≫
        Functor.isoWhiskerLeft (moduleRestrictionToOpen X U) (betweenCompIso X hTW hWU) ≪≫
        compIso X (hTW.trans hWU) := by
  exact pullbackComposition_coherence
    (restrictedMorphismBetweenOpens X hTW) (restrictedMorphismBetweenOpens X hWU)
    (X.ofRestrict U.isOpenEmbedding) (restrictedMorphismBetweenOpens X (hTW.trans hWU))
    (X.ofRestrict W.isOpenEmbedding) (X.ofRestrict T.isOpenEmbedding)
    (betweenMorphism_trans X hTW hWU) (restrictedMorphismBetweenOpens_fac X hWU)
    (restrictedMorphismBetweenOpens_fac X hTW)
    (restrictedMorphismBetweenOpens_fac X (hTW.trans hWU))

/-- The actual module restriction comparisons agree along four nested opens. -/
theorem betweenCompIso_associativity (X : RingedSpace.{u})
    {S T W U : Opens X.carrier} (hST : S ≤ T) (hTW : T ≤ W) (hWU : W ≤ U) :
    Functor.isoWhiskerRight (betweenCompIso X hTW hWU)
        (moduleRestrictionBetweenOpens X hST) ≪≫
        betweenCompIso X hST (hTW.trans hWU) =
      Functor.associator (moduleRestrictionBetweenOpens X hWU)
          (moduleRestrictionBetweenOpens X hTW) (moduleRestrictionBetweenOpens X hST) ≪≫
        Functor.isoWhiskerLeft (moduleRestrictionBetweenOpens X hWU)
          (betweenCompIso X hST hTW) ≪≫
        betweenCompIso X (hST.trans hTW) hWU := by
  exact pullbackComposition_coherence
    (restrictedMorphismBetweenOpens X hST) (restrictedMorphismBetweenOpens X hTW)
    (restrictedMorphismBetweenOpens X hWU)
    (restrictedMorphismBetweenOpens X (hST.trans hTW))
    (restrictedMorphismBetweenOpens X (hTW.trans hWU))
    (restrictedMorphismBetweenOpens X ((hST.trans hTW).trans hWU))
    (betweenMorphism_trans X hST hTW) (betweenMorphism_trans X hTW hWU)
    (betweenMorphism_trans X hST (hTW.trans hWU))
    (betweenMorphism_trans X (hST.trans hTW) hWU)

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackComposition_right_unit
    {A B : RingedSpace.{u}} (f : A ⟶ A) (g : A ⟶ B)
    (hf : f = 𝟙 A) (hfg : f ≫ g = g) :
    (RingedSpace.Hom.pullbackCompIso f g).symm ≪≫
        eqToIso (congrArg RingedSpace.Hom.pullback hfg) =
      Functor.isoWhiskerLeft (RingedSpace.Hom.pullback g)
          (eqToIso (congrArg RingedSpace.Hom.pullback hf) ≪≫
            RingedSpace.Hom.pullbackIdIso A) ≪≫
        Functor.rightUnitor (RingedSpace.Hom.pullback g) := by
  subst f
  simpa [RingedSpace.Hom.pullbackCompIso, RingedSpace.Hom.pullbackIdIso,
    structureMap_id] using
    SheafOfModules.pullback_comp_id (RingedSpace.Hom.toRingCatSheafHom g)

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackComposition_left_unit
    {A B : RingedSpace.{u}} (f : A ⟶ B) (g : B ⟶ B)
    (hg : g = 𝟙 B) (hfg : f ≫ g = f) :
    (RingedSpace.Hom.pullbackCompIso f g).symm ≪≫
        eqToIso (congrArg RingedSpace.Hom.pullback hfg) =
      Functor.isoWhiskerRight
          (eqToIso (congrArg RingedSpace.Hom.pullback hg) ≪≫
            RingedSpace.Hom.pullbackIdIso B) (RingedSpace.Hom.pullback f) ≪≫
        Functor.leftUnitor (RingedSpace.Hom.pullback f) := by
  subst g
  simpa [RingedSpace.Hom.pullbackCompIso, RingedSpace.Hom.pullbackIdIso,
    structureMap_id] using
    SheafOfModules.pullback_id_comp (RingedSpace.Hom.toRingCatSheafHom f)

/-- The unit law for actual restriction from the ambient space. -/
theorem compIso_right_unit (X : RingedSpace.{u}) (U : Opens X.carrier) :
    compIso X (le_refl U) =
      Functor.isoWhiskerLeft (moduleRestrictionToOpen X U) (betweenIdIso X U) ≪≫
        Functor.rightUnitor (moduleRestrictionToOpen X U) := by
  exact pullbackComposition_right_unit (restrictedMorphismBetweenOpens X (le_refl U))
    (X.ofRestrict U.isOpenEmbedding) (betweenMorphism_refl X U)
    (restrictedMorphismBetweenOpens_fac X (le_refl U))

/-- The right unit law for actual restriction between opens. -/
theorem betweenCompIso_right_unit (X : RingedSpace.{u})
    {W U : Opens X.carrier} (h : W ≤ U) :
    betweenCompIso X (le_refl W) h =
      Functor.isoWhiskerLeft (moduleRestrictionBetweenOpens X h) (betweenIdIso X W) ≪≫
        Functor.rightUnitor (moduleRestrictionBetweenOpens X h) := by
  exact pullbackComposition_right_unit (restrictedMorphismBetweenOpens X (le_refl W))
    (restrictedMorphismBetweenOpens X h) (betweenMorphism_refl X W)
    (betweenMorphism_trans X (le_refl W) h)

/-- The left unit law for actual restriction between opens. -/
theorem betweenCompIso_left_unit (X : RingedSpace.{u})
    {W U : Opens X.carrier} (h : W ≤ U) :
    betweenCompIso X h (le_refl U) =
      Functor.isoWhiskerRight (betweenIdIso X U) (moduleRestrictionBetweenOpens X h) ≪≫
        Functor.leftUnitor (moduleRestrictionBetweenOpens X h) := by
  exact pullbackComposition_left_unit (restrictedMorphismBetweenOpens X h)
    (restrictedMorphismBetweenOpens X (le_refl U)) (betweenMorphism_refl X U)
    (betweenMorphism_trans X h (le_refl U))

/-- The canonical isomorphism identifying iterated and direct derived restriction between nested
open subspaces. -/
@[stacks 08DP "composition of derived restrictions between open subspaces"]
noncomputable def derivedBetweenCompIso
    (X : RingedSpace.{u}) {T W U : Opens X.carrier} (hTW : T ≤ W) (hWU : W ≤ U) :
    derivedBetween X hWU ⋙ derivedBetween X hTW ≅
      derivedBetween X (hTW.trans hWU) :=
  (ExactFunctor.MapDerivedCategory.compFunctorIso
      (betweenExact X hWU) (betweenExact X hTW)).symm ≪≫
    ExactFunctor.MapDerivedCategory.mapIso
      (ObjectProperty.isoMk (exactFunctor _ _) (betweenCompIso X hTW hWU))

/-- The canonical isomorphism identifying direct derived restriction from `X` with iterated
restriction through an intermediate open. -/
@[stacks 08DP "composition of derived restriction from the ambient space"]
noncomputable def derivedCompIso
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    moduleRestrictionToOpenDerived X U ⋙ derivedBetween X h ≅
      moduleRestrictionToOpenDerived X W :=
  (ExactFunctor.MapDerivedCategory.compFunctorIso
      (exact X U) (betweenExact X h)).symm ≪≫
    ExactFunctor.MapDerivedCategory.mapIso
      (ObjectProperty.isoMk (exactFunctor _ _) (compIso X h))

set_option backward.isDefEq.respectTransparency false in
/-- Derived restriction from the ambient space is coherent for every triple
of nested opens, as an equality of natural isomorphisms. -/
theorem derivedCompIso_associativity (X : RingedSpace.{u})
    {T W U : Opens X.carrier} (hTW : T ≤ W) (hWU : W ≤ U) :
    Functor.isoWhiskerRight (derivedCompIso X hWU) (derivedBetween X hTW) ≪≫
        derivedCompIso X hTW =
      Functor.associator (moduleRestrictionToOpenDerived X U)
          (derivedBetween X hWU) (derivedBetween X hTW) ≪≫
        Functor.isoWhiskerLeft (moduleRestrictionToOpenDerived X U)
          (derivedBetweenCompIso X hTW hWU) ≪≫
        derivedCompIso X (hTW.trans hWU) := by
  apply ExactFunctor.MapDerivedCategory.compFunctorIso.comparison_associativity
    (exact X U) (betweenExact X hWU) (betweenExact X hTW)
    (exact X W) (betweenExact X (hTW.trans hWU)) (exact X T)
    (ObjectProperty.isoMk _ (compIso X hWU))
    (ObjectProperty.isoMk _ (betweenCompIso X hTW hWU))
    (ObjectProperty.isoMk _ (compIso X hTW))
    (ObjectProperty.isoMk _ (compIso X (hTW.trans hWU)))
  apply ObjectProperty.hom_ext
  exact congrArg Iso.hom (compIso_associativity X hTW hWU)

set_option backward.isDefEq.respectTransparency false in
/-- Derived restriction between opens is coherent for every triple of
successive inclusions, as an equality of natural isomorphisms. -/
theorem derivedBetweenCompIso_associativity (X : RingedSpace.{u})
    {S T W U : Opens X.carrier} (hST : S ≤ T) (hTW : T ≤ W) (hWU : W ≤ U) :
    Functor.isoWhiskerRight (derivedBetweenCompIso X hTW hWU) (derivedBetween X hST) ≪≫
        derivedBetweenCompIso X hST (hTW.trans hWU) =
      Functor.associator (derivedBetween X hWU) (derivedBetween X hTW)
          (derivedBetween X hST) ≪≫
        Functor.isoWhiskerLeft (derivedBetween X hWU) (derivedBetweenCompIso X hST hTW) ≪≫
        derivedBetweenCompIso X (hST.trans hTW) hWU := by
  apply ExactFunctor.MapDerivedCategory.compFunctorIso.comparison_associativity
    (betweenExact X hWU) (betweenExact X hTW) (betweenExact X hST)
    (betweenExact X (hTW.trans hWU)) (betweenExact X (hST.trans hTW))
    (betweenExact X ((hST.trans hTW).trans hWU))
    (ObjectProperty.isoMk _ (betweenCompIso X hTW hWU))
    (ObjectProperty.isoMk _ (betweenCompIso X hST hTW))
    (ObjectProperty.isoMk _ (betweenCompIso X hST (hTW.trans hWU)))
    (ObjectProperty.isoMk _ (betweenCompIso X (hST.trans hTW) hWU))
  apply ObjectProperty.hom_ext
  exact congrArg Iso.hom (betweenCompIso_associativity X hST hTW hWU)

set_option backward.isDefEq.respectTransparency false in
/-- The left unit for restriction from the ambient space. The identity at
`X` is the exact identity on `X.Modules`; the top-open category is a distinct
vertex and is related to `X.Modules` by `derivedTopEquivalence` below. -/
theorem derivedCompIso_left_unit (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (ExactFunctor.MapDerivedCategory.compFunctorIso
        (ExactFunctor.id X.Modules) (exact X U)).symm ≪≫
        ExactFunctor.MapDerivedCategory.mapIso (ExactFunctor.leftUnitor (exact X U)) =
      Functor.isoWhiskerRight (ExactFunctor.MapDerivedCategory.idFunctorIso X.Modules)
          (moduleRestrictionToOpenDerived X U) ≪≫
        Functor.leftUnitor (moduleRestrictionToOpenDerived X U) := by
  apply Iso.ext
  apply (Iso.inv_comp_eq (ExactFunctor.MapDerivedCategory.compFunctorIso
    (ExactFunctor.id X.Modules) (exact X U))).mpr
  simpa only [Iso.trans_hom, Category.assoc] using
    (congrArg Iso.hom
      (ExactFunctor.MapDerivedCategory.compFunctorIso.left_unit (exact X U))).symm

set_option backward.isDefEq.respectTransparency false in
/-- The right unit law for derived restriction from the ambient space. -/
theorem derivedCompIso_right_unit (X : RingedSpace.{u}) (U : Opens X.carrier) :
    derivedCompIso X (le_refl U) =
      Functor.isoWhiskerLeft (moduleRestrictionToOpenDerived X U) (derivedBetweenIdIso X U) ≪≫
        Functor.rightUnitor (moduleRestrictionToOpenDerived X U) := by
  apply ExactFunctor.MapDerivedCategory.compFunctorIso.comparison_right_unit
    (exact X U) (betweenExact X (le_refl U))
    (ObjectProperty.isoMk _ (betweenIdIso X U)) (ObjectProperty.isoMk _ (compIso X (le_refl U)))
  apply ObjectProperty.hom_ext
  exact congrArg Iso.hom (compIso_right_unit X U)

set_option backward.isDefEq.respectTransparency false in
/-- The right unit law for derived restriction between opens. -/
theorem derivedBetweenCompIso_right_unit (X : RingedSpace.{u})
    {W U : Opens X.carrier} (h : W ≤ U) :
    derivedBetweenCompIso X (le_refl W) h =
      Functor.isoWhiskerLeft (derivedBetween X h) (derivedBetweenIdIso X W) ≪≫
        Functor.rightUnitor (derivedBetween X h) := by
  apply ExactFunctor.MapDerivedCategory.compFunctorIso.comparison_right_unit
    (betweenExact X h) (betweenExact X (le_refl W))
    (ObjectProperty.isoMk _ (betweenIdIso X W))
    (ObjectProperty.isoMk _ (betweenCompIso X (le_refl W) h))
  apply ObjectProperty.hom_ext
  exact congrArg Iso.hom (betweenCompIso_right_unit X h)

set_option backward.isDefEq.respectTransparency false in
/-- The left unit law for derived restriction between opens. -/
theorem derivedBetweenCompIso_left_unit (X : RingedSpace.{u})
    {W U : Opens X.carrier} (h : W ≤ U) :
    derivedBetweenCompIso X h (le_refl U) =
      Functor.isoWhiskerRight (derivedBetweenIdIso X U) (derivedBetween X h) ≪≫
        Functor.leftUnitor (derivedBetween X h) := by
  apply ExactFunctor.MapDerivedCategory.compFunctorIso.comparison_left_unit
    (betweenExact X (le_refl U)) (betweenExact X h)
    (ObjectProperty.isoMk _ (betweenIdIso X U))
    (ObjectProperty.isoMk _ (betweenCompIso X h (le_refl U)))
  apply ObjectProperty.hom_ext
  exact congrArg Iso.hom (betweenCompIso_left_unit X h)

set_option backward.isDefEq.respectTransparency false in
private theorem exactCompIso_hom_app_Q
    {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
    {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
    (F : A ⥤ₑ B) (G : B ⥤ₑ C) (H : A ⥤ₑ C) (e : F.obj ⋙ G.obj ≅ H.obj)
    (K : CochainComplex A ℤ) :
    ((ExactFunctor.MapDerivedCategory.compFunctorIso F G).symm ≪≫
        ExactFunctor.MapDerivedCategory.mapIso
          (ObjectProperty.isoMk (exactFunctor _ _) e)).hom.app (DerivedCategory.Q.obj K) ≫
        H.obj.mapDerivedCategoryFactors.hom.app K =
      G.mapDerivedCategory.map (F.obj.mapDerivedCategoryFactors.hom.app K) ≫
        G.obj.mapDerivedCategoryFactors.hom.app
          ((F.obj.mapHomologicalComplex (up ℤ)).obj K) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso e (up ℤ)).hom.app K) := by
  have hc : (ExactFunctor.MapDerivedCategory.compFactors F G).hom.app K =
      G.mapDerivedCategory.map (F.obj.mapDerivedCategoryFactors.hom.app K) ≫
        G.obj.mapDerivedCategoryFactors.hom.app
          ((F.obj.mapHomologicalComplex (up ℤ)).obj K) := by
    change (𝟙 _ ≫ G.mapDerivedCategory.map (F.obj.mapDerivedCategoryFactors.hom.app K) ≫
      𝟙 _ ≫ G.obj.mapDerivedCategoryFactors.hom.app
        ((F.obj.mapHomologicalComplex (up ℤ)).obj K) ≫
      𝟙 _ ≫ DerivedCategory.Q.map (𝟙 _)) = _
    erw [(DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).map_id]
    simp only [Category.id_comp]
    exact congrArg (fun t ↦ G.mapDerivedCategory.map
      (F.obj.mapDerivedCategoryFactors.hom.app K) ≫ t)
        (Category.comp_id (G.obj.mapDerivedCategoryFactors.hom.app
          ((F.obj.mapHomologicalComplex (up ℤ)).obj K)))
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    ExactFunctor.MapDerivedCategory.compFunctorIso_inv_app_Q,
    ExactFunctor.MapDerivedCategory.mapIso.hom_app,
    ExactFunctor.MapDerivedCategory.map_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, hc]
  erw [H.obj.mapDerivedCategoryFactors.inv_hom_id_app]
  exact congrArg (fun t ↦ G.mapDerivedCategory.map
    (F.obj.mapDerivedCategoryFactors.hom.app K) ≫
      G.obj.mapDerivedCategoryFactors.hom.app
        ((F.obj.mapHomologicalComplex (up ℤ)).obj K) ≫ t)
    (Category.comp_id (DerivedCategory.Q.map
      ((Functor.mapHomologicalComplexCompIso e (up ℤ)).hom.app K)))

set_option backward.isDefEq.respectTransparency false in
/-- The composition comparison on a localized complex is induced by the
specified complex-level pullback comparison, with the localization factors at
all three vertices. -/
theorem derivedCompIso_hom_app_Q
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    (K : CochainComplex (RingedSpace.Modules X) ℤ) :
    (derivedCompIso X h).hom.app (DerivedCategory.Q.obj K) ≫
        (moduleRestrictionToOpenDerivedFactors X W K).hom =
      (derivedBetween X h).map (moduleRestrictionToOpenDerivedFactors X U K).hom ≫
        (betweenExact X h).obj.mapDerivedCategoryFactors.hom.app
          (restrictedComplexOnOpen X U K) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (compIso X h) (up ℤ)).hom.app K) := by
  exact exactCompIso_hom_app_Q (exact X U) (betweenExact X h) (exact X W)
    (compIso X h) K

set_option backward.isDefEq.respectTransparency false in
/-- The nested-open comparison on a localized complex is induced by the
specified `betweenCompIso`, with all localization factors displayed. -/
theorem derivedBetweenCompIso_hom_app_Q
    (X : RingedSpace.{u}) {T W U : Opens X.carrier} (hTW : T ≤ W) (hWU : W ≤ U)
    (K : CochainComplex (openSubspaceModuleCategory X U) ℤ) :
    (derivedBetweenCompIso X hTW hWU).hom.app (DerivedCategory.Q.obj K) ≫
        (betweenExact X (hTW.trans hWU)).obj.mapDerivedCategoryFactors.hom.app K =
      (derivedBetween X hTW).map
          ((betweenExact X hWU).obj.mapDerivedCategoryFactors.hom.app K) ≫
        (betweenExact X hTW).obj.mapDerivedCategoryFactors.hom.app
          (((betweenExact X hWU).obj.mapHomologicalComplex (up ℤ)).obj K) ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (betweenCompIso X hTW hWU)
            (up ℤ)).hom.app K) := by
  exact exactCompIso_hom_app_Q (betweenExact X hWU) (betweenExact X hTW)
    (betweenExact X (hTW.trans hWU)) (betweenCompIso X hTW hWU) K

/-- Restriction to the top open is the equivalence induced by the actual
isomorphism from the restricted ringed space to the original ringed space. -/
noncomputable def topModuleEquivalence (X : RingedSpace.{u}) :
    X.Modules ≌ openSubspaceModuleCategory X ⊤ := by
  let e := SheafedSpace.restrictTopIso X
  let F := moduleRestrictionToOpen X ⊤
  let G := RingedSpace.Hom.pullback e.inv
  let η : 𝟭 X.Modules ≅ F ⋙ G :=
    (RingedSpace.Hom.pullbackIdIso X).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e.inv_hom_id.symm) ≪≫
        RingedSpace.Hom.pullbackCompIso e.inv e.hom
  let ε : G ⋙ F ≅ 𝟭 (openSubspaceModuleCategory X ⊤) :=
    (RingedSpace.Hom.pullbackCompIso e.hom e.inv).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e.hom_inv_id) ≪≫
        RingedSpace.Hom.pullbackIdIso _
  exact CategoryTheory.Equivalence.mk F G η ε

/-- Derived restriction to the top open is an equivalence. Its forward
functor is precisely `moduleRestrictionToOpenDerived X ⊤`. -/
noncomputable def derivedTopEquivalence (X : RingedSpace.{u}) :
    DerivedCategory X.Modules ≌ moduleDerivedOnOpen X ⊤ := by
  let e := topModuleEquivalence X
  let F := exact X ⊤
  let G : openSubspaceModuleCategory X ⊤ ⥤ₑ X.Modules :=
    ⟨e.inverse, by
      constructor
      · change Limits.PreservesFiniteLimits e.inverse
        infer_instance
      · change Limits.PreservesFiniteColimits e.inverse
        infer_instance⟩
  letI : e.functor.Additive := additive X ⊤
  letI : e.inverse.Additive := by
    apply (rightExactFunctor_le_additiveFunctor _ _) _
    change Limits.PreservesFiniteColimits e.inverse
    infer_instance
  let ec := e.mapHomologicalComplex (up ℤ)
  let α : (F.obj.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) ⋙
      G.mapDerivedCategory ≅ DerivedCategory.Q :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ G.obj.mapDerivedCategoryFactors ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight ec.unitIso.symm DerivedCategory.Q ≪≫
            Functor.leftUnitor _
  let β : (G.obj.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) ⋙
      F.mapDerivedCategory ≅ DerivedCategory.Q :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ F.obj.mapDerivedCategoryFactors ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight ec.counitIso DerivedCategory.Q ≪≫
            Functor.leftUnitor _
  exact Localization.equivalence DerivedCategory.Q
    (HomologicalComplex.quasiIso X.Modules (up ℤ)) DerivedCategory.Q
    (HomologicalComplex.quasiIso (openSubspaceModuleCategory X ⊤) (up ℤ))
    (F.obj.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) F.mapDerivedCategory
    (G.obj.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q) G.mapDerivedCategory α β

/-- The top-open normalization maps a global morphism by the original derived
restriction functor. Its inverse is justified by the explicit top equivalence. -/
noncomputable def derivedTopHomAddEquiv (X : RingedSpace.{u})
    (K I : DerivedCategory X.Modules) :
    (K ⟶ I) ≃+ ((moduleRestrictionToOpenDerived X ⊤).obj K ⟶
      (moduleRestrictionToOpenDerived X ⊤).obj I) := by
  exact
    { (derivedTopEquivalence X).fullyFaithfulFunctor.homEquiv with
      map_add' := by intro f g; exact (moduleRestrictionToOpenDerived X ⊤).map_add }

/-- Top-open normalization for shifted morphisms, using the shift comparison of
actual derived restriction and the explicit top equivalence. -/
noncomputable def derivedTopShiftedHomAddEquiv (X : RingedSpace.{u})
    (K I : DerivedCategory X.Modules) (n : ℤ) :
    (K ⟶ I⟦n⟧) ≃+ ((moduleRestrictionToOpenDerived X ⊤).obj K ⟶
      ((moduleRestrictionToOpenDerived X ⊤).obj I)⟦n⟧) :=
  let F := moduleRestrictionToOpenDerived X ⊤
  let e := (F.commShiftIso n).app I
  (derivedTopHomAddEquiv X K (I⟦n⟧)).trans
    (Iso.homCongrAddEquiv (Iso.refl _)
      (((moduleRestrictionToOpenDerived X ⊤).commShiftIso n).app I))

/-- The total derived pullback along the open immersion associated to an open subspace. -/
noncomputable abbrev derivedPullback
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    RingedSpace.ModuleDerived X ⥤ moduleDerivedOnOpen X U :=
  @RingedSpace.modulePullbackDerived _ _ (X.ofRestrict U.isOpenEmbedding)
    _ _ (additive X U)
    (@RingedSpace.modulePullbackToDerived_hasLeftDerivedFunctor _ _
      (X.ofRestrict U.isOpenEmbedding) _ _ (additive X U))

/-- The canonical comparison from exact restriction to an open subspace to total derived
pullback along its open immersion. -/
noncomputable def derivedPullbackComparison
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (exact X U).mapDerivedCategory ⟶
      derivedPullback X U :=
  @ExactFunctor.LeftDerived.comparison
    (RingedSpace.Modules X) _ _ _ (openSubspaceModuleCategory X U) _ _ _
    (exact X U)
    (derivedPullback X U)
    ((@RingedSpace.modulePullbackToDerived _ _ (X.ofRestrict U.isOpenEmbedding)
      (additive X U)).totalLeftDerivedCounit DerivedCategory.Qh
        (RingedSpace.ModuleQis X))
    (inferInstanceAs
      (((@RingedSpace.modulePullbackToDerived _ _
        (X.ofRestrict U.isOpenEmbedding) (additive X U)).totalLeftDerived
          DerivedCategory.Qh (RingedSpace.ModuleQis X)).IsLeftDerivedFunctor
        ((@RingedSpace.modulePullbackToDerived _ _
          (X.ofRestrict U.isOpenEmbedding) (additive X U)).totalLeftDerivedCounit
            DerivedCategory.Qh (RingedSpace.ModuleQis X))
        (RingedSpace.ModuleQis X)))

/-- Exact restriction to an open subspace and total derived pullback along its open immersion
are canonically isomorphic. -/
theorem derivedPullbackComparison_isIso
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    IsIso (derivedPullbackComparison X U) := by
  letI : (derivedPullback X U).IsLeftDerivedFunctor
      ((@RingedSpace.modulePullbackToDerived _ _ (X.ofRestrict U.isOpenEmbedding)
        (additive X U)).totalLeftDerivedCounit DerivedCategory.Qh
          (RingedSpace.ModuleQis X))
      (HomotopyCategory.quasiIso (RingedSpace.Modules X) (up ℤ)) := by
    dsimp only [derivedPullback, RingedSpace.modulePullbackDerived]
    exact inferInstanceAs
      (((@RingedSpace.modulePullbackToDerived _ _
        (X.ofRestrict U.isOpenEmbedding) (additive X U)).totalLeftDerived
          DerivedCategory.Qh (RingedSpace.ModuleQis X)).IsLeftDerivedFunctor
        ((@RingedSpace.modulePullbackToDerived _ _
          (X.ofRestrict U.isOpenEmbedding) (additive X U)).totalLeftDerivedCounit
            DerivedCategory.Qh (RingedSpace.ModuleQis X))
        (RingedSpace.ModuleQis X))
  unfold derivedPullbackComparison ExactFunctor.LeftDerived.comparison
  apply (Functor.isLeftDerivedFunctor_iff_isIso_leftDerivedLift
    (derivedPullback X U)
    ((@RingedSpace.modulePullbackToDerived _ _ (X.ofRestrict U.isOpenEmbedding)
      (additive X U)).totalLeftDerivedCounit DerivedCategory.Qh (RingedSpace.ModuleQis X))
    (HomotopyCategory.quasiIso (RingedSpace.Modules X) (up ℤ))
    (exact X U).mapDerivedCategory (exact X U).obj.mapDerivedCategoryFactorsh.hom).mp
  exact Functor.isLeftDerivedFunctor_of_inverts _ _
    (exact X U).obj.mapDerivedCategoryFactorsh

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to an open subspace commutes canonically with derived-category homology. -/
noncomputable def derivedPullbackHomologyIso
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K : RingedSpace.ModuleDerived X) (q : ℤ) :
    (RingedSpace.Hom.pullback (X.ofRestrict U.isOpenEmbedding)).obj
        ((DerivedCategory.homologyFunctor X.Modules q).obj K) ≅
      (DerivedCategory.homologyFunctor (openSubspaceModuleCategory X U) q).obj
        ((derivedPullback X U).obj K) :=
  let F := exact X U
  let LF := derivedPullback X U
  let ε := (@RingedSpace.modulePullbackToDerived _ _ (X.ofRestrict U.isOpenEmbedding)
    (additive X U)).totalLeftDerivedCounit DerivedCategory.Qh (RingedSpace.ModuleQis X)
  let β := F.obj.mapDerivedCategoryFactorsh
  -- Descend the counit followed by the inverse of the exact-model factorization.
  -- This specifies the inverse map without extracting it from an `IsIso` proof.
  let h := Localization.fullyFaithfulWhiskeringLeft DerivedCategory.Qh
    (RingedSpace.ModuleQis X) (moduleDerivedOnOpen X U)
  let δ : LF ⟶ F.mapDerivedCategory :=
    h.preimage (ε ≫ β.inv)
  have hδ (A : HomotopyCategory X.Modules (up ℤ)) :
      δ.app (DerivedCategory.Qh.obj A) = ε.app A ≫ β.inv.app A :=
    congr_app (h.map_preimage (ε ≫ β.inv)) A
  let e : F.mapDerivedCategory ≅ LF :=
    { hom := derivedPullbackComparison X U
      inv := δ
      hom_inv_id := by
        apply Localization.natTrans_ext DerivedCategory.Qh (RingedSpace.ModuleQis X)
        intro A
        change (derivedPullbackComparison X U).app _ ≫ δ.app _ = 𝟙 _
        rw [hδ, ← Category.assoc]
        change ((LF.leftDerivedLift ε (RingedSpace.ModuleQis X)
          F.mapDerivedCategory β.hom).app _ ≫ ε.app A) ≫ β.inv.app A = _
        rw [Functor.leftDerived_fac_app]
        exact β.hom_inv_id_app A
      inv_hom_id := by
        apply Functor.leftDerived_ext LF ε (RingedSpace.ModuleQis X) LF
        ext A
        change (δ.app _ ≫ (derivedPullbackComparison X U).app _) ≫ ε.app A =
          (𝟙 _) ≫ ε.app A
        rw [Category.id_comp, Category.assoc]
        change δ.app _ ≫ (LF.leftDerivedLift ε (RingedSpace.ModuleQis X)
          F.mapDerivedCategory β.hom).app _ ≫ ε.app A = ε.app A
        rw [Functor.leftDerived_fac_app]
        rw [hδ, Category.assoc, β.inv_hom_id_app]
        exact Category.comp_id (ε.app A) }
  (F.homologyIso K q).symm ≪≫
    (DerivedCategory.homologyFunctor (openSubspaceModuleCategory X U) q).mapIso (e.app K)

end OpenSubspace.Restriction

/-- The representative obtained by restricting a chosen cochain-complex preimage of a derived
module to the open subspace `U`. -/
abbrev restrictedModuleDerivedOnOpen
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K : DerivedCategory (RingedSpace.Modules X)) :
    moduleDerivedOnOpen X U :=
  DerivedCategory.Q.obj
    ((moduleRestrictionComplexToOpen X U).obj (DerivedCategory.Q.objPreimage K))

/-- The canonical comparison from derived restriction of an arbitrary object to its restricted
chosen-complex representative. -/
@[stacks 0D5V "derived restriction and intrinsic open representative"]
noncomputable def OpenSubspace.Restriction.derivedObjIsoRestricted
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K : DerivedCategory (RingedSpace.Modules X)) :
    (moduleRestrictionToOpenDerived X U).obj K ≅ restrictedModuleDerivedOnOpen X U K :=
  (moduleRestrictionToOpenDerived X U).mapIso (DerivedCategory.Q.objObjPreimageIso K).symm ≪≫
    moduleRestrictionToOpenDerivedFactors X U (DerivedCategory.Q.objPreimage K)

/-- Restriction of a K-injective complex of `𝒪_X`-modules to an open subspace
remains K-injective. -/
@[stacks 08BS "restriction to an open preserves K-injectives by exact extension by zero"]
theorem moduleRestrictionToOpen_isKInjective
    {X : RingedSpace.{u}} (U : Opens X.carrier)
    (I : CochainComplex (Modules X) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((moduleRestrictionToOpen X U).mapHomologicalComplex (up ℤ)).obj I) := by
  letI : (Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u}) :=
    OpenSubspace.preservesSheafificationForgetCommRing X U
  exact CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I
    (OpenSubspace.ExtensionByZero.adjunction X U)
    ⟨OpenSubspace.ExtensionByZero.preservesFiniteLimits X U,
      OpenSubspace.ExtensionByZero.preservesFiniteColimits X U⟩

end AlgebraicGeometry.RingedSpace
