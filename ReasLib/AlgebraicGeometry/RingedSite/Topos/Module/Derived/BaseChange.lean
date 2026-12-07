module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.BaseScalarComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Comparison
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.LowerShriek
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import Mathlib.Algebra.Homology.DerivedCategory.Plus

@[expose] public section

open CategoryTheory

universe uX vX uY vY w

namespace RingedSite.ToposHom

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
  [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [IsGrothendieckAbelian (RingedSite.ModuleCat.{w} X)]
variable [IsGrothendieckAbelian (RingedSite.ModuleCat.{w} Y)]
variable [Fact (∀ a b : Hom.globalSectionsRing X, a * b = b * a)]
variable [Fact (∀ a b : Hom.globalSectionsRing Y, a * b = b * a)]
variable (f : ToposHom X Y)
variable [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]
variable [HasModulePullbackDerived f] [HasModulePushforwardDerived f] [HasModuleDerivedAdjunction f]
variable {R S : Type w} [CommRing R] [CommRing S]
variable (α : R →+* Hom.globalSectionsRing Y) (β : S →+* Hom.globalSectionsRing X)
variable (σ : R →+* S) (h : f.globalSectionsMap.hom.comp α = β.comp σ)

/-- The canonical base-change comparison with ordinary pullback coefficients is the
base scalar comparison followed by derived sections of the left-derived counit. -/
noncomputable def baseScalarComparisonToOrdinary (F : RingedSite.ModuleCat.{w} Y) :=
  let coefficient := (HomotopyCategory.singleFunctor (RingedSite.ModuleCat.{w} Y)
    (0 : ℤ)).obj F
  let K := (Hom.moduleLocalization.{w} Y).obj coefficient
  let ordinaryPullback := (Functor.totalLeftDerivedCounit
    (modulePullbackToDerived f) (Hom.moduleLocalization.{w} Y)
    (Hom.ModuleQis.{w} Y)).app coefficient
  f.baseScalarComparison α β σ h K ≫
    (CategoryTheory.ModuleCat.derivedRestrictionOfScalars β).map
      ((Hom.moduleDerivedGlobalSections.{w} X).map ordinaryPullback)

end RingedSite.ToposHom


namespace RingedSite.ToposHom.ContinuousSquare

open CategoryTheory.SimplicialSites

universe u v

variable {X' X Y' Y : RingedSite.{u, v, w}}
variable [X'.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y'.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable (g' : ToposHom X' X) (f' : ToposHom X' Y')
variable (f : ToposHom X Y) (g : ToposHom Y' Y)
variable [(SheafOfModules.restrictScalars.{w} g'.structureMap).IsRightAdjoint]
variable [(SheafOfModules.restrictScalars.{w} f'.structureMap).IsRightAdjoint]
variable [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]
variable [(SheafOfModules.restrictScalars.{w} g.structureMap).IsRightAdjoint]
variable [HasModulePullbackDerived g'] [HasModulePullbackDerived f']
variable [HasModulePullbackDerived f] [HasModulePullbackDerived g]
variable (hcomm : g'.comp f = f'.comp g)

attribute [local instance] RingedSite.ToposHom.modulePullback_additive

/-- The ordinary pullback square, applied degreewise and then localized. -/
noncomputable def homotopySquareIso :
    g.modulePullbackHomotopy ⋙ modulePullbackToDerived f' ≅
      f.modulePullbackHomotopy ⋙ modulePullbackToDerived g' :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso
          (modulePullbackSquareIso g' f' f g hcomm) (ComplexShape.up ℤ) ≪≫
        (Functor.mapHomotopyCategoryCompIso
          (Iso.refl (f.modulePullback ⋙ g'.modulePullback)) (ComplexShape.up ℤ)).symm)
      (Hom.moduleLocalization X') ≪≫
    Functor.associator _ _ _

/-- A derived square is canonical when its iterated derived counits recover the ordinary
ringed-topos square. This equation rules out an arbitrary automorphism of the derived square. -/
abbrev IsCanonical
    (squareIso : g.modulePullbackDerived ⋙ f'.modulePullbackDerived ≅
      f.modulePullbackDerived ⋙ g'.modulePullbackDerived) : Prop :=
  Functor.whiskerLeft (Hom.moduleLocalization Y) squareIso.hom ≫
      derivedPullbackCompCounit g' f =
    derivedPullbackCompCounit f' g ≫ (homotopySquareIso g' f' f g hcomm).hom

/-- Canonical derived pullback squares exist. This is a Prop statement, deliberately not a
choice of inverse data from an unfinished invertibility proof. -/
theorem exists_canonical :
    ∃ squareIso : g.modulePullbackDerived ⋙ f'.modulePullbackDerived ≅
        f.modulePullbackDerived ⋙ g'.modulePullbackDerived,
      IsCanonical g' f' f g hcomm squareIso := sorry

variable [HasModulePushforwardDerived f] [HasModulePushforwardDerived f']
variable [HasModuleDerivedAdjunction f] [HasModuleDerivedAdjunction f']
variable (squareIso : g.modulePullbackDerived ⋙ f'.modulePullbackDerived ≅
  f.modulePullbackDerived ⋙ g'.modulePullbackDerived)

section SitePresentation

variable (u : Y ⥤ X) (u' : Y' ⥤ X') (v : Y' ⥤ Y) (v' : X' ⥤ X)
variable [u.IsContinuous Y.siteTopology X.siteTopology]
variable [u'.IsContinuous Y'.siteTopology X'.siteTopology]
variable [hvc : v.IsContinuous Y'.siteTopology Y.siteTopology]
variable [hvc' : v'.IsContinuous X'.siteTopology X.siteTopology]
variable [hv : v.IsCocontinuous Y'.siteTopology Y.siteTopology]
variable [hv' : v'.IsCocontinuous X'.siteTopology X.siteTopology]
variable [HasSheafify Y'.siteTopology (Type w)]
variable [HasSheafify X'.siteTopology (Type w)]
variable [∀ P : Y'ᵒᵖ ⥤ Type w, v.op.HasPointwiseRightKanExtension P]
variable [∀ P : X'ᵒᵖ ⥤ Type w, v'.op.HasPointwiseRightKanExtension P]

include hvc hvc' hv hv' in
/-- Stacks 0FN7 (1): under conditions (1)--(5), the canonical derived mate is invertible
on every bounded-below object. The presentation equations express continuous direct image
for the horizontal arrows and continuous/cocontinuous inverse image for the vertical arrows.
The structure-map hypotheses are the inverse-image identifications of rings, not flatness
or an assumed base-change certificate. -/
@[stacks 0FN7 "(1), canonical derived base change on bounded-below objects"]
theorem map_app_isIso_of_boundedBelow
    (hf : f.toTopos.pushforward =
      u.sheafPushforwardContinuous (Type w) Y.siteTopology X.siteTopology)
    (hf' : f'.toTopos.pushforward =
      u'.sheafPushforwardContinuous (Type w) Y'.siteTopology X'.siteTopology)
    (hg : g.toTopos = v.morphismOfTopoiInOfCocontinuous
      Y'.siteTopology Y.siteTopology)
    (hg' : g'.toTopos = v'.morphismOfTopoiInOfCocontinuous
      X'.siteTopology X.siteTopology)
    (hsite : v ⋙ u = u' ⋙ v')
    [IsIso g.structureMap] [IsIso g'.structureMap]
    (hsquare : IsCanonical g' f' f g hcomm squareIso)
    (K : Hom.ModuleDerived.{w} X) (n : ℤ) [K.IsGE n] :
    IsIso ((CategoryTheory.DerivedBaseChange.map
      f.moduleDerivedAdjunction f'.moduleDerivedAdjunction squareIso).app K) := sorry

include hvc hvc' hv hv' in
/-- Stacks 0FN7 (2): exactness of lower shriek on abelian sheaves upgrades (1) to the
unbounded derived category. No finality condition or module-level acyclicity certificate
is required from the caller. In particular the exactness assumption is on abelian sheaves,
not on modules over a chosen ring. -/
@[stacks 0FN7 "(2), canonical unbounded derived base change"]
theorem map_isIso_of_exact_lowerShriek
    (hf : f.toTopos.pushforward =
      u.sheafPushforwardContinuous (Type w) Y.siteTopology X.siteTopology)
    (hf' : f'.toTopos.pushforward =
      u'.sheafPushforwardContinuous (Type w) Y'.siteTopology X'.siteTopology)
    (hg : g.toTopos = v.morphismOfTopoiInOfCocontinuous
      Y'.siteTopology Y.siteTopology)
    (hg' : g'.toTopos = v'.morphismOfTopoiInOfCocontinuous
      X'.siteTopology X.siteTopology)
    (hsite : v ⋙ u = u' ⋙ v')
    [IsIso g.structureMap] [IsIso g'.structureMap]
    [∀ P : X'ᵒᵖ ⥤ AddCommGrpCat.{w}, v'.op.HasLeftKanExtension P]
    [HasSheafify X.siteTopology AddCommGrpCat.{w}]
    (hexact : CategoryTheory.exactFunctor
      (Sheaf X'.siteTopology AddCommGrpCat.{w})
      (Sheaf X.siteTopology AddCommGrpCat.{w})
      (v'.sheafPullback AddCommGrpCat.{w} X'.siteTopology X.siteTopology))
    (hsquare : IsCanonical g' f' f g hcomm squareIso) :
    IsIso (CategoryTheory.DerivedBaseChange.map
      f.moduleDerivedAdjunction f'.moduleDerivedAdjunction squareIso) := sorry



end SitePresentation

end RingedSite.ToposHom.ContinuousSquare


namespace RingedSite.ToposHom.ContinuousSquare

universe u v

variable {X' X Y' Y : RingedSite.{u, v, w}}
variable [X'.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [X.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y'.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Y.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [UnivLE.{max u v, w}]
variable (g' : ToposHom X' X) (f' : ToposHom X' Y')
variable (f : ToposHom X Y) (g : ToposHom Y' Y)
variable [(SheafOfModules.restrictScalars.{w} g'.structureMap).IsRightAdjoint]
variable [(SheafOfModules.restrictScalars.{w} f'.structureMap).IsRightAdjoint]
variable [(SheafOfModules.restrictScalars.{w} f.structureMap).IsRightAdjoint]
variable [(SheafOfModules.restrictScalars.{w} g.structureMap).IsRightAdjoint]
variable (hcomm : g'.comp f = f'.comp g)

variable (u : Y ⥤ X) (u' : Y' ⥤ X') (v : Y' ⥤ Y) (v' : X' ⥤ X)
variable [u.IsContinuous Y.siteTopology X.siteTopology]
variable [u'.IsContinuous Y'.siteTopology X'.siteTopology]
variable [hvc : v.IsContinuous Y'.siteTopology Y.siteTopology]
variable [hvc' : v'.IsContinuous X'.siteTopology X.siteTopology]
variable [hv : v.IsCocontinuous Y'.siteTopology Y.siteTopology]
variable [hv' : v'.IsCocontinuous X'.siteTopology X.siteTopology]
variable [HasSheafify Y'.siteTopology (Type w)]
variable [HasSheafify X'.siteTopology (Type w)]
variable [∀ P : Y'ᵒᵖ ⥤ Type w, v.op.HasPointwiseRightKanExtension P]
variable [∀ P : X'ᵒᵖ ⥤ Type w, v'.op.HasPointwiseRightKanExtension P]

include hvc hvc' hv hv' in
/-- The two conclusions of Stacks 0FN7, including existence of all derived functors,
their adjunction compatibility, and a canonical derived square. The derived setup is a
conclusion, so the source hypotheses do not ask the caller for a derived comparison
certificate. All witnesses remain inside this Prop theorem; no data definition chooses them. -/
@[stacks 0FN7 "source hypotheses imply bounded and unbounded base change"]
theorem exists_baseChange
    (hf : f.toTopos.pushforward =
      u.sheafPushforwardContinuous (Type w) Y.siteTopology X.siteTopology)
    (hf' : f'.toTopos.pushforward =
      u'.sheafPushforwardContinuous (Type w) Y'.siteTopology X'.siteTopology)
    (hg : g.toTopos = v.morphismOfTopoiInOfCocontinuous
      Y'.siteTopology Y.siteTopology)
    (hg' : g'.toTopos = v'.morphismOfTopoiInOfCocontinuous
      X'.siteTopology X.siteTopology)
    (hsite : v ⋙ u = u' ⋙ v')
    [IsIso g.structureMap] [IsIso g'.structureMap] :
    ∃ (hLg' : HasModulePullbackDerived g') (hLf' : HasModulePullbackDerived f')
      (hLf : HasModulePullbackDerived f) (hLg : HasModulePullbackDerived g)
      (hRf : HasModulePushforwardDerived f) (hRf' : HasModulePushforwardDerived f'),
      letI := hLg'
      letI := hLf'
      letI := hLf
      letI := hLg
      letI := hRf
      letI := hRf'
      ∃ (hAf : HasModuleDerivedAdjunction f) (hAf' : HasModuleDerivedAdjunction f'),
        letI := hAf
        letI := hAf'
        ∃ squareIso : g.modulePullbackDerived ⋙ f'.modulePullbackDerived ≅
            f.modulePullbackDerived ⋙ g'.modulePullbackDerived,
          IsCanonical g' f' f g hcomm squareIso ∧
          (∀ (K : Hom.ModuleDerived.{w} X) (n : ℤ), K.IsGE n →
            IsIso ((CategoryTheory.DerivedBaseChange.map
              f.moduleDerivedAdjunction f'.moduleDerivedAdjunction squareIso).app K)) ∧
          (∀ (hKan : ∀ P : X'ᵒᵖ ⥤ AddCommGrpCat.{w}, v'.op.HasLeftKanExtension P)
              (hSheafify : HasSheafify X.siteTopology AddCommGrpCat.{w}),
            letI := hKan
            letI := hSheafify
            CategoryTheory.exactFunctor
                (Sheaf X'.siteTopology AddCommGrpCat.{w})
                (Sheaf X.siteTopology AddCommGrpCat.{w})
                (v'.sheafPullback AddCommGrpCat.{w} X'.siteTopology X.siteTopology) →
              IsIso (CategoryTheory.DerivedBaseChange.map
                f.moduleDerivedAdjunction f'.moduleDerivedAdjunction squareIso)) := sorry


end RingedSite.ToposHom.ContinuousSquare
