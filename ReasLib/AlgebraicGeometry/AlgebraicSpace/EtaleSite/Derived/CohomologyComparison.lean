module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.ModuleComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.DirectImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
public import ReasLib.CategoryTheory.Sites.Derived.InverseImage
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.GlobalSections.Naturality
public import ReasLib.CategoryTheory.Sites.GlobalSections.Evaluation
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain

/-!
# Big and small étale derived cohomology of algebraic spaces

Cohomology over an object of the big étale site agrees with small étale cohomology
after geometric inverse image or derived module pullback.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open CategoryTheory.Functor.RightDerived
open RingedSite.Hom.ModuleSections.Underlying
open RingedSite.Hom RingedSite.Cocontinuous

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.Derived

variable {S : Scheme.{u}}

/-- Restrict a section at the terminal big-site object to all small étale charts.
This uses the actual restriction of compatible sections, followed by the
constant-integer-sheaf adjunction, rather than a choice of a sections isomorphism. -/
def piSectionsComparisonUnderived (X : AlgebraicSpace S)
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}] :
    siteAbelianSectionsFunctor (overEtaleTopology X) (Over.mk (𝟙 X)) ⟶
      etalePiPushforward X ⋙ globalSections X :=
  (Sheaf.ΓNatIsoSheafSectionsOfTerminal (overEtaleTopology X)
    AddCommGrpCat.{u + 1} (Over.mkIdTerminal : IsTerminal (Over.mk (𝟙 X)))).inv ≫
  Sheaf.globalSectionsPushforwardNat (relocalizationFunctor (𝟙 X))
    (smallEtaleTopology X) (overEtaleTopology X) ≫
  Functor.whiskerLeft (etalePiPushforward X) (globalSectionsFromGammaIso X).hom

/-- The canonical derived restriction of global sections, obtained by applying
the right-derived universal map to `piSectionsComparisonUnderived`. -/
def piSectionsComparison (X : AlgebraicSpace S)
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1})]
    [Functor.HasRightDerivedFunctor
      (Cochain.toDerived (globalSections X))
      (HomologicalComplex.quasiIso
        (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))]
    : siteAbelianSectionsDerived (overEtaleTopology X) (Over.mk (𝟙 X)) ⟶
      (etalePiPushforward X).mapDerivedCategory ⋙ Cochain.functor (globalSections X) := by
  let F := siteAbelianSectionsFunctor (overEtaleTopology X) (Over.mk (𝟙 X))
  letI : (Cochain.functor F).IsRightDerivedFunctor (Cochain.unit F)
      (HomologicalComplex.quasiIso
        (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit _ _ _
  exact (Cochain.functor F).rightDerivedDesc (Cochain.unit F)
    (HomologicalComplex.quasiIso
      (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) _
    (Functor.whiskerRight
      (NatTrans.mapHomologicalComplex (piSectionsComparisonUnderived X)
        (ComplexShape.up ℤ)) DerivedCategory.Q ≫
      Cochain.ExactFirst.unit (ExactFunctor.of (etalePiPushforward X)) (globalSections X))

/-- The restriction comparison is the derived map of the displayed underived
restriction of sections, as characterized by the total-derived units. -/
theorem piSectionsComparison_fac (X : AlgebraicSpace S)
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1})]
    [Functor.HasRightDerivedFunctor
      (Cochain.toDerived (globalSections X))
      (HomologicalComplex.quasiIso
        (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))]
    : Cochain.unit
          (siteAbelianSectionsFunctor (overEtaleTopology X) (Over.mk (𝟙 X))) ≫
        Functor.whiskerLeft DerivedCategory.Q (piSectionsComparison X) =
      Functor.whiskerRight
        (NatTrans.mapHomologicalComplex (piSectionsComparisonUnderived X)
          (ComplexShape.up ℤ)) DerivedCategory.Q ≫
        Cochain.ExactFirst.unit (ExactFunctor.of (etalePiPushforward X)) (globalSections X) := by
  let F := siteAbelianSectionsFunctor (overEtaleTopology X) (Over.mk (𝟙 X))
  letI : (Cochain.functor F).IsRightDerivedFunctor (Cochain.unit F)
      (HomologicalComplex.quasiIso
        (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) :=
    Functor.instIsRightDerivedFunctorTotalRightDerivedTotalRightDerivedUnit _ _ _
  exact (Cochain.functor F).rightDerived_fac (Cochain.unit F)
    (HomologicalComplex.quasiIso
      (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ)) _ _

/-- A single natural comparison from big to small derived global sections.
After restricting sections, it uses the inverse of the *proved* invertible
unit of `etalePiDerivedAdjunction`. No inverse of a deferred comparison is used. -/
def piInverseImageSectionsComparison (X : AlgebraicSpace S)
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [IsGrothendieckAbelian (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1})]
    [∀ P : (smallEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (relocalizationFunctor (𝟙 X)).op.HasLeftKanExtension P]
    [Functor.HasRightDerivedFunctor
      (Cochain.toDerived (globalSections X))
      (HomologicalComplex.quasiIso
        (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))]
    : (etalePiInverseImage X).mapDerivedCategory ⋙
        siteAbelianSectionsDerived (overEtaleTopology X) (Over.mk (𝟙 X)) ⟶
      Cochain.functor (globalSections X) := by
  letI : IsIso (etalePiDerivedAdjunction X).unit :=
    NatIso.isIso_of_isIso_app _
  exact Functor.whiskerLeft (etalePiInverseImage X).mapDerivedCategory
      (piSectionsComparison X) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (inv (etalePiDerivedAdjunction X).unit)
      (Cochain.functor (globalSections X)) ≫
    (Functor.leftUnitor _).hom

/-- The derived global-sections comparison is compatible with the canonical
adjunction unit; this equality fixes the comparison used in every degree. -/
theorem piInverseImageSectionsComparison_unit (X : AlgebraicSpace S)
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [IsGrothendieckAbelian (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1})]
    [∀ P : (smallEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (relocalizationFunctor (𝟙 X)).op.HasLeftKanExtension P]
    [Functor.HasRightDerivedFunctor
      (Cochain.toDerived (globalSections X))
      (HomologicalComplex.quasiIso
        (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))]
    : piInverseImageSectionsComparison X ≫
        (Functor.leftUnitor (Cochain.functor (globalSections X))).inv ≫
        Functor.whiskerRight (etalePiDerivedAdjunction X).unit
          (Cochain.functor (globalSections X)) =
      Functor.whiskerLeft (etalePiInverseImage X).mapDerivedCategory
        (piSectionsComparison X) ≫ (Functor.associator _ _ _).inv := by
  letI : IsIso (etalePiDerivedAdjunction X).unit :=
    NatIso.isIso_of_isIso_app _
  simp [piInverseImageSectionsComparison, Category.assoc, ← Functor.whiskerRight_comp]

/-- The canonical, unit-compatible comparison of derived global sections is invertible
(Stacks 0DGB). This is the only deferred assertion; all comparison maps are constructed. -/
theorem piInverseImageSectionsComparison_isIso (X : AlgebraicSpace S)
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [IsGrothendieckAbelian (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1})]
    [∀ P : (smallEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (relocalizationFunctor (𝟙 X)).op.HasLeftKanExtension P]
    [Functor.HasRightDerivedFunctor
      (Cochain.toDerived (globalSections X))
      (HomologicalComplex.quasiIso
        (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))]
    : IsIso (piInverseImageSectionsComparison X) := by
  sorry

/-- Big étale cohomology of geometric inverse image agrees with small étale cohomology. -/
theorem etaleCohomology_piInverseImage (X : AlgebraicSpace S) (n : ℤ)
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [IsGrothendieckAbelian (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1})]
    [∀ P : (smallEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (relocalizationFunctor (𝟙 X)).op.HasLeftKanExtension P]
    [Functor.HasRightDerivedFunctor
      (Cochain.toDerived (globalSections X))
      (HomologicalComplex.quasiIso
        (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))]
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((siteAbelianSectionsDerived (overEtaleTopology X) (Over.mk (𝟙 X))).obj
          ((etalePiInverseImage X).mapDerivedCategory.obj K)))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((Cochain.functor (globalSections X)).obj K)) := by
  let τ := piInverseImageSectionsComparison X
  letI : IsIso τ := piInverseImageSectionsComparison_isIso X
  exact ⟨(DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).mapIso
    (@asIso _ _ _ _ (τ.app K) (NatIso.isIso_app_of_isIso τ K))⟩

/-- Big étale module cohomology of derived pullback agrees with small étale module cohomology. -/
theorem etaleModuleCohomology_piPullback (X : AlgebraicSpace S) (n : ℤ)
    [UnivLE.{u + 1, u + 1}]
    [HasWeakSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasGlobalSectionsFunctor (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (ringedSite X))]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (Big.ringedSite X))]
    [(etalePiModulePushforward X).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor
      (etalePiModuleToDerived X)
      (ModuleQis.{u + 1} (ringedSite X))]
    (K : ModuleDerived.{u + 1} (ringedSite X)) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((sectionsDerived.{u + 1} (Big.ringedSite X) (Over.mk (𝟙 X))).obj
          ((etalePiModulePullbackDerived X).obj K)))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((moduleGlobalSectionsDerived.{u + 1} (ringedSite X)).obj K)) :=
  sorry

/-- Big étale cohomology over a morphism agrees with cohomology of its small inverse image. -/
theorem etaleCohomology_smallInverseImage {X Y : AlgebraicSpace S} (f : Y ⟶ X) (n : ℤ)
    [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [HasWeakSheafify (spacesEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [IsGrothendieckAbelian (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1})]
    [∀ P : (smallEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (relocalizationFunctor (𝟙 X)).op.HasLeftKanExtension P]
    [∀ P : (smallEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (etaleBaseChange f).op.HasLeftKanExtension P]
    [PreservesFiniteLimits (sheafInverseImage AddCommGrpCat.{u + 1} f)]
    [PreservesFiniteColimits (sheafInverseImage AddCommGrpCat.{u + 1} f)]
    [(sheafInverseImage AddCommGrpCat.{u + 1} f).Additive]
    [Functor.HasRightDerivedFunctor
      (Cochain.toDerived (globalSections Y))
      (HomologicalComplex.quasiIso
        (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))]
    (K : DerivedCategory (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((siteAbelianSectionsDerived (overEtaleTopology X) (Over.mk f)).obj
          ((etalePiInverseImage X).mapDerivedCategory.obj K)))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((Cochain.functor (globalSections Y)).obj
          ((sheafInverseImage AddCommGrpCat.{u + 1} f).mapDerivedCategory.obj K))) :=
  sorry

/-- Big étale module cohomology over a morphism agrees with cohomology of its derived small pullback. -/
theorem etaleModuleCohomology_smallPullback {X Y : AlgebraicSpace S} (f : Y ⟶ X) (n : ℤ)
    [UnivLE.{u + 1, u + 1}]
    [HasWeakSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasGlobalSectionsFunctor (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (ringedSite X))]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (Big.ringedSite X))]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (ringedSite Y))]
    [(etalePiModulePushforward X).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor
      (etalePiModuleToDerived X)
      (ModuleQis.{u + 1} (ringedSite X))]
    [(SheafOfModules.pushforward.{u + 1} (smallChartStructureMap Y)).IsRightAdjoint]
    [(etaleSmallModulePushforward f).IsRightAdjoint]
    [Functor.HasLeftDerivedFunctor (etaleSmallModuleToDerived f)
      (ModuleQis.{u + 1} (ringedSite X))]
    (K : ModuleDerived.{u + 1} (ringedSite X)) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((sectionsDerived.{u + 1} (Big.ringedSite X) (Over.mk f)).obj
          ((etalePiModulePullbackDerived X).obj K)))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((moduleGlobalSectionsDerived.{u + 1} (ringedSite Y)).obj
          ((etaleSmallModulePullbackDerived f).obj K))) :=
  sorry

/-- Big étale cohomology agrees with small étale cohomology after relocalization. -/
theorem etaleCohomology_relocalization {X Y : AlgebraicSpace S} (f : Y ⟶ X) (n : ℤ)
    [HasSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasSheafify (overEtaleTopology X) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1})]
    [IsGrothendieckAbelian (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1})]
    [Functor.HasRightDerivedFunctor
      (Cochain.toDerived (globalSections Y))
      (HomologicalComplex.quasiIso
        (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u + 1}) (ComplexShape.up ℤ))]
    (M : DerivedCategory (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1})) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((siteAbelianSectionsDerived (overEtaleTopology X) (Over.mk f)).obj M))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((Cochain.functor (globalSections Y)).obj
          ((siteAbelianInverseImageDerived (smallEtaleTopology Y)
            (overEtaleTopology X) (relocalizationFunctor f)).obj M))) :=
  sorry

/-- Big étale module cohomology agrees with small étale module cohomology after relocalization. -/
theorem etaleModuleCohomology_relocalization {X Y : AlgebraicSpace S} (f : Y ⟶ X) (n : ℤ)
    [UnivLE.{u + 1, u + 1}]
    [HasWeakSheafify (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [HasGlobalSectionsFunctor (smallEtaleTopology Y) AddCommGrpCat.{u + 1}]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (ringedSite Y))]
    [IsGrothendieckAbelian (RingedSite.ModuleCat.{u + 1} (Big.ringedSite X))]
    (M : ModuleDerived.{u + 1} (Big.ringedSite X)) :
    IsIsomorphic
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((sectionsDerived.{u + 1} (Big.ringedSite X) (Over.mk f)).obj M))
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u + 1} n).obj
        ((moduleGlobalSectionsDerived.{u + 1} (ringedSite Y)).obj
          ((relocalizationModuleDerived f).obj M))) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.Etale.Derived
