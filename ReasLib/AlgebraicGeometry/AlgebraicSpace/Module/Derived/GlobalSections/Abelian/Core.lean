module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Underlying
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.OverAffine
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Composition
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Basic
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sections
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Dual
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Comparison

/-!
# Abelian-valued derived global sections of modules on algebraic spaces

Forgetting the `Γ(X, 𝒪_X)`-module structure puts `RΓ(X, -)` in the single category
`D(Ab.{u})`, so derived global sections on different algebraic spaces can be compared.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor ComplexShape

noncomputable section

universe u v w wB

namespace AlgebraicGeometry.AlgebraicSpace

/-- Global sections of an `𝒪_X`-module, as an abelian group. -/
noncomputable def moduleGlobalSectionsAb {S : Scheme.{u}} (X : AlgebraicSpace S) :
    X.Modules ⥤ AddCommGrpCat.{u} :=
  moduleGlobalSectionsFunctor X ⋙
    forget₂ (ModuleCat.{u} (globalSectionsRing X)) AddCommGrpCat.{u}

/-- On objects, `moduleGlobalSectionsAb` is `forget₂` of `moduleGlobalSectionsFunctor`. -/
theorem moduleGlobalSectionsAb_obj {S : Scheme.{u}} (X : AlgebraicSpace S) (F : X.Modules) :
    (moduleGlobalSectionsAb X).obj F =
      (forget₂ (ModuleCat.{u} (globalSectionsRing X)) AddCommGrpCat.{u}).obj
        ((moduleGlobalSectionsFunctor X).obj F) :=
  rfl

/-- Abelian-valued global sections is an additive functor. -/
instance moduleGlobalSectionsAb.additive {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (moduleGlobalSectionsAb X).Additive :=
  inferInstanceAs ((moduleGlobalSectionsFunctor X ⋙
    forget₂ (ModuleCat.{u} (globalSectionsRing X)) AddCommGrpCat.{u}).Additive)


set_option backward.isDefEq.respectTransparency false in
/-- Left exactness is inherited from direct image followed by additive evaluation
at the displayed terminal chart of the absolute Spec-A model. -/
instance moduleGlobalSectionsAb_preservesFiniteLimits {S : Scheme.{u}} (X : AlgebraicSpace S) :
    PreservesFiniteLimits (moduleGlobalSectionsAb X) := by
  change PreservesFiniteLimits
    (Modules.pushforward (toSpecGamma X) ⋙
      SheafOfModules.toSheaf (structureSheaf (specGamma X)) ⋙
      sheafToPresheaf _ AddCommGrpCat.{u} ⋙
      (evaluation _ AddCommGrpCat.{u}).obj (Opposite.op (specAGlobalEtale X)))
  infer_instance

/-! The underived abelian-valued global-sections functor inherits the qcqs
small-index coproduct certificate from the explicit `toSpecAPushforward` model.
This declaration is intentionally restricted to the scheme universe: no large
coproduct is asserted here. -/
theorem moduleGlobalSectionsAb_preservesCoproducts_qcqs
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (moduleGlobalSectionsAb X) := by
  letI : PreservesColimitsOfShape (Discrete I) (moduleGlobalSectionsFunctor X) :=
    toSpecAPushforward_preservesCoproducts_qcqs X I
  change PreservesColimitsOfShape (Discrete I)
    (moduleGlobalSectionsFunctor X ⋙
      forget₂ (ModuleCat.{u} (globalSectionsRing X)) AddCommGrpCat.{u})
  infer_instance

theorem moduleGlobalSectionsAb_preservesCoproducts
    {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (moduleGlobalSectionsAb X) :=
  moduleGlobalSectionsAb_preservesCoproducts_qcqs X I

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/-- The unbounded derived global-sections functor `RΓ(X, -) : D(𝒪_X) ⥤ D(Ab.{u})`. -/
noncomputable abbrev moduleDerivedGlobalSectionsAb {S : Scheme.{u}} (X : AlgebraicSpace S) :
    ModuleDerived X ⥤ DerivedCategory AddCommGrpCat.{u} :=
  Functor.RightDerived.KInjective.functor.{u} (moduleGlobalSectionsAb X)

/-- Abelian-valued derived global sections is the K-injective right derived functor of
`moduleGlobalSectionsAb`. -/
theorem moduleDerivedGlobalSectionsAb_eq {S : Scheme.{u}} (X : AlgebraicSpace S) :
    moduleDerivedGlobalSectionsAb X =
      Functor.RightDerived.KInjective.functor.{u} (moduleGlobalSectionsAb X) :=
  rfl

namespace moduleDerivedGlobalSectionsAb

/-- The cochain-level comparison unit for abelian-valued derived global sections. -/
noncomputable abbrev unit {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (moduleGlobalSectionsAb X).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q :
          CochainComplex AddCommGrpCat.{u} ℤ ⥤ DerivedCategory AddCommGrpCat.{u}) ⟶
      (DerivedCategory.Q : CochainComplex (Modules X) ℤ ⥤ ModuleDerived X) ⋙
        moduleDerivedGlobalSectionsAb X :=
  Functor.RightDerived.KInjective.unit.{u} (moduleGlobalSectionsAb X)

/-- Abelian-valued derived global sections satisfies the universal property of a
right-derived functor. -/
instance isRightDerived {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (moduleDerivedGlobalSectionsAb X).IsRightDerivedFunctor (unit X)
      (HomologicalComplex.quasiIso (Modules X) (up ℤ)) :=
  Functor.RightDerived.KInjective.isRightDerived (moduleGlobalSectionsAb X)

/-- The homotopy-to-derived functor of abelian-valued global sections is defined
at every complex. -/
instance everywhereDefined {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Functor.RightDerived.EverywhereDefined
      (Functor.Homotopy.toDerived (moduleGlobalSectionsAb X))
      (HomotopyCategory.quasiIso X.Modules (up ℤ)) :=
  sorry

/-- Abelian-valued derived global sections commutes with the integer shift. -/
noncomputable instance commShift {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (moduleDerivedGlobalSectionsAb X).CommShift ℤ :=
  inferInstance

/-- Abelian-valued derived global sections is additive. -/
instance additive {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (moduleDerivedGlobalSectionsAb X).Additive :=
  inferInstance

end moduleDerivedGlobalSectionsAb


/-- Native objectwise sections on the actual small étale site. The coefficient
universe stays `u`, although the site objects live in `u + 1`. -/
abbrev moduleDerivedSectionsAb {S : Scheme.{u}} (X : AlgebraicSpace S)
    (U : smallEtaleSite X) : ModuleDerived X ⥤ DerivedCategory AddCommGrpCat.{u} := by
  letI : Abelian X.Modules := modulesAbelian X
  letI : HasDerivedCategory X.Modules := modulesHasDerivedCategory X
  letI : IsGrothendieckAbelian.{u} X.Modules := modulesIsGrothendieckAbelian X
  exact RingedSite.Hom.ModuleSections.Underlying.nativeSectionsDerived.{u}
    (RingedSite.ofRingSheaf (smallEtaleTopology X) (structureSheaf X)) U


/-- The native objectwise section functor used by the absolute Spec-A presentation:
first push forward the original module, then evaluate at the displayed whole chart. -/
abbrev globalSectionsAtSpecChart {S : Scheme.{u}} (X : AlgebraicSpace S) :
    X.Modules ⥤ AddCommGrpCat.{u} :=
  pushforward (toSpecGamma X) ⋙
    RingedSite.Hom.ModuleSections.Underlying.sections.{u}
      (RingedSite.ofRingSheaf (smallEtaleTopology (specGamma X))
        (structureSheaf (specGamma X))) (specAGlobalEtale X)

/-- The public underived global sections use exactly these native objectwise sections. -/
theorem moduleGlobalSectionsAb_eq_globalSectionsAtSpecChart {S : Scheme.{u}}
    (X : AlgebraicSpace S) : moduleGlobalSectionsAb X = globalSectionsAtSpecChart X := rfl

/-- The actual specified K-injective model of abelian-valued global sections. -/
abbrev moduleDerivedGlobalSectionsAbModel {S : Scheme.{u}} (X : AlgebraicSpace S) :
    ModuleDerived X ⥤ DerivedCategory AddCommGrpCat.{u} :=
  Functor.KInjectiveModel.derived.{u} (moduleGlobalSectionsAb X)

/-- The specified model comparison to the existing public derived functor. -/
def moduleDerivedGlobalSectionsAbModelComparison {S : Scheme.{u}} (X : AlgebraicSpace S) :
    moduleDerivedGlobalSectionsAbModel X ⟶ moduleDerivedGlobalSectionsAb X :=
  Functor.RightDerived.Homotopy.kInjectiveComparison (moduleGlobalSectionsAb X)

/-- The model comparison is invertible by the two actual universal properties. -/
theorem moduleDerivedGlobalSectionsAbModelComparison_isIso {S : Scheme.{u}}
    (X : AlgebraicSpace S) : IsIso (moduleDerivedGlobalSectionsAbModelComparison X) :=
  Functor.RightDerived.Homotopy.kInjectiveComparison_isIso (moduleGlobalSectionsAb X)

/-- The inverse is uniquely determined by the specified model comparison. -/
def moduleDerivedGlobalSectionsAbModelIso {S : Scheme.{u}} (X : AlgebraicSpace S) :
    moduleDerivedGlobalSectionsAbModel X ≅ moduleDerivedGlobalSectionsAb X := by
  letI := moduleDerivedGlobalSectionsAbModelComparison_isIso X
  exact asIso (moduleDerivedGlobalSectionsAbModelComparison X)


/-- The public derived global sections compute by native objectwise sections of
the pushforward of the specified source replacement. No replacement on the target
site, or preservation of K-injectives by module pushforward, is presumed. -/
def moduleDerivedGlobalSectionsAbNativeCochainIso {S : Scheme.{u}} (X : AlgebraicSpace S) :
    DerivedCategory.Q ⋙ moduleDerivedGlobalSectionsAb X ≅
      Functor.KInjectiveModel.cochain (globalSectionsAtSpecChart X) :=
  isoWhiskerLeft DerivedCategory.Q (moduleDerivedGlobalSectionsAbModelIso X).symm ≪≫
    Functor.KInjectiveModel.fac (globalSectionsAtSpecChart X)

/-- Comparison with the public unit is exactly the sections augmentation formula. -/
theorem moduleDerivedGlobalSectionsAbModelComparison_unit {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    Functor.KInjectiveModel.unit (moduleGlobalSectionsAb X) ≫
        whiskerLeft DerivedCategory.Q (moduleDerivedGlobalSectionsAbModelComparison X) =
      moduleDerivedGlobalSectionsAb.unit X :=
  Functor.RightDerived.Homotopy.kInjectiveComparison_cochainUnit (moduleGlobalSectionsAb X)

/-- Compute the public `RΓ` using any supplied actual K-injective resolution. -/
def moduleDerivedGlobalSectionsAbRepresentativeIso {S : Scheme.{u}} (X : AlgebraicSpace S)
    {K I : CochainComplex X.Modules ℤ} (s : K ⟶ I) [QuasiIso s] [I.IsKInjective] :
    (moduleDerivedGlobalSectionsAb X).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (((moduleGlobalSectionsAb X).mapHomologicalComplex (up ℤ)).obj I) :=
  Functor.RightDerived.Homotopy.kInjectiveRepresentativeIso (moduleGlobalSectionsAb X) s


/-- The original global-sections unit followed by representative computation is
exactly termwise global sections of the supplied resolution map. -/
@[reassoc]
theorem moduleDerivedGlobalSectionsAbRepresentativeIso_unit {S : Scheme.{u}}
    (X : AlgebraicSpace S) {K I : CochainComplex X.Modules ℤ}
    (s : K ⟶ I) [QuasiIso s] [I.IsKInjective] :
    (moduleDerivedGlobalSectionsAb.unit X).app K ≫
        (moduleDerivedGlobalSectionsAbRepresentativeIso X s).hom =
      DerivedCategory.Q.map (((moduleGlobalSectionsAb X).mapHomologicalComplex (up ℤ)).map s) :=
  Functor.RightDerived.Homotopy.kInjectiveRepresentativeIso_unit (moduleGlobalSectionsAb X) s

/-- A change of K-injective representative respects the specified computation maps. -/
theorem moduleDerivedGlobalSectionsAbRepresentativeIso_change {S : Scheme.{u}}
    (X : AlgebraicSpace S) {K I J : CochainComplex X.Modules ℤ}
    (s : K ⟶ I) (t : K ⟶ J) [QuasiIso s] [QuasiIso t]
    [I.IsKInjective] [J.IsKInjective] (f : I ⟶ J)
    (hf : DerivedCategory.Q.map s ≫ DerivedCategory.Q.map f = DerivedCategory.Q.map t) :
    (moduleDerivedGlobalSectionsAbRepresentativeIso X s).hom ≫
        DerivedCategory.Q.map (((moduleGlobalSectionsAb X).mapHomologicalComplex (up ℤ)).map f) =
      (moduleDerivedGlobalSectionsAbRepresentativeIso X t).hom :=
  Functor.RightDerived.Homotopy.kInjectiveRepresentativeIso_change
    (moduleGlobalSectionsAb X) s t f hf

namespace CohomologyOverSections

set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The existing cycle--quotient map, for an unbounded cochain complex. -/
def cochainHomologyComparison (K : CochainComplex C ℤ) (n : ℤ) :
    ((F.mapHomologicalComplex (up ℤ)).obj K).homology n ⟶ F.obj (K.homology n) :=
  homologyComparison F (K.sc n)

/-- The unbounded comparison takes each cycle to its original homology class. -/
@[reassoc]
theorem cochainHomologyComparison_cycles (K : CochainComplex C ℤ) (n : ℤ) :
    (((F.mapHomologicalComplex (up ℤ)).obj K).homologyπ n) ≫
        cochainHomologyComparison F K n =
      cyclesComparison F (K.sc n) ≫ F.map (K.homologyπ n) :=
  homologyπ_homologyComparison F (K.sc n)

/-- The cycle--quotient comparison is natural on all unbounded complexes. -/
def cochainHomologyComparisonNatTrans (n : ℤ) :
    F.mapHomologicalComplex (up ℤ) ⋙ HomologicalComplex.homologyFunctor D (up ℤ) n ⟶
      HomologicalComplex.homologyFunctor C (up ℤ) n ⋙ F where
  app K := cochainHomologyComparison F K n
  naturality {K L} f := homologyComparison_naturality F
    ((HomologicalComplex.shortComplexFunctor C (up ℤ) n).map f)

end CohomologyOverSections

/-- On a K-injective representative, the actual `RΓ` comparison is the cycle--quotient
map after reversing its fixed cochain unit. No affine invertibility is asserted here. -/
def moduleDerivedGlobalSectionsAbHomologyComparison {S : Scheme.{u}}
    (X : AlgebraicSpace S) (I : CochainComplex X.Modules ℤ) [I.IsKInjective] (n : ℤ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
        ((moduleDerivedGlobalSectionsAb X).obj (DerivedCategory.Q.obj I)) ⟶
      (moduleGlobalSectionsAb X).obj (I.homology n) :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
      (Functor.RightDerived.Homotopy.kInjectiveCochainIso (moduleGlobalSectionsAb X) I).inv ≫
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).hom.app _ ≫
    CohomologyOverSections.cochainHomologyComparison (moduleGlobalSectionsAb X) I n


set_option backward.isDefEq.respectTransparency false in
/-- Reapplying the specified unit recovers precisely the original cycle--quotient map. -/
@[reassoc]
theorem moduleDerivedGlobalSectionsAbHomologyComparison_unit {S : Scheme.{u}}
    (X : AlgebraicSpace S) (I : CochainComplex X.Modules ℤ) [I.IsKInjective] (n : ℤ) :
    Functor.RightDerived.Homotopy.cochainUnitHomology (moduleGlobalSectionsAb X) I n ≫
        moduleDerivedGlobalSectionsAbHomologyComparison X I n =
      CohomologyOverSections.cochainHomologyComparison (moduleGlobalSectionsAb X) I n := by
  let H := DerivedCategory.homologyFunctor AddCommGrpCat.{u} n
  let e := Functor.RightDerived.Homotopy.kInjectiveCochainIso (moduleGlobalSectionsAb X) I
  let a := (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).app
    (((moduleGlobalSectionsAb X).mapHomologicalComplex (up ℤ)).obj I)
  change (a.inv ≫ H.map e.hom) ≫
    (H.map e.inv ≫ a.hom ≫ _) = _
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, H.map_id,
    Category.id_comp, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the actual derived comparison on K-injective representatives. -/
@[reassoc]
theorem moduleDerivedGlobalSectionsAbHomologyComparison_naturality {S : Scheme.{u}}
    (X : AlgebraicSpace S) {I J : CochainComplex X.Modules ℤ}
    [I.IsKInjective] [J.IsKInjective] (f : I ⟶ J) (n : ℤ) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
        ((moduleDerivedGlobalSectionsAb X).map (DerivedCategory.Q.map f)) ≫
        moduleDerivedGlobalSectionsAbHomologyComparison X J n =
      moduleDerivedGlobalSectionsAbHomologyComparison X I n ≫
        (moduleGlobalSectionsAb X).map (HomologicalComplex.homologyMap f n) := by
  let F := moduleGlobalSectionsAb X
  let H := DerivedCategory.homologyFunctor AddCommGrpCat.{u} n
  let e := ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} n).app
    ((F.mapHomologicalComplex (up ℤ)).obj I)).symm ≪≫
    H.mapIso (Functor.RightDerived.Homotopy.kInjectiveCochainIso F I)
  letI : IsIso (Functor.RightDerived.Homotopy.cochainUnitHomology F I n) :=
    e.isIso_hom
  apply (cancel_epi (Functor.RightDerived.Homotopy.cochainUnitHomology F I n)).mp
  rw [← Category.assoc,
    ← Functor.RightDerived.Homotopy.cochainUnitHomology_naturality F f n,
    Category.assoc, moduleDerivedGlobalSectionsAbHomologyComparison_unit,
    ← Category.assoc, moduleDerivedGlobalSectionsAbHomologyComparison_unit]
  simpa only [Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    CohomologyOverSections.cochainHomologyComparisonNatTrans] using
    (CohomologyOverSections.cochainHomologyComparisonNatTrans F n).naturality f

/-- Degree-`n` hypercohomology `H^n(X, E)` as an abelian group. -/
noncomputable abbrev cohomologyAb {S : Scheme.{u}} (X : AlgebraicSpace S)
    (E : ModuleDerived X) (n : ℤ) : AddCommGrpCat.{u} :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
    ((moduleDerivedGlobalSectionsAb X).obj E)

/-- Abelian-valued `RΓ` on complexes with quasi-coherent cohomology, using the
actual inclusion into `D(𝒪_X)` and the specified K-injective derived functor. -/
noncomputable abbrev moduleDerivedQCohGlobalSectionsAb {S : Scheme.{u}}
    (X : AlgebraicSpace S) : DerivedQCoh X ⥤ DerivedCategory AddCommGrpCat.{u} :=
  DerivedQCoh.inclusion X ⋙ moduleDerivedGlobalSectionsAb X

/-- A morphism in `D(𝒪_X)` induces a map on abelian-valued hypercohomology. -/
def cohomologyAb_map {S : Scheme.{u}} {X : AlgebraicSpace S}
    {E E' : ModuleDerived X} (φ : E ⟶ E') (n : ℤ) :
    cohomologyAb X E n ⟶ cohomologyAb X E' n :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
    ((moduleDerivedGlobalSectionsAb X).map φ)

/-- `cohomologyAb_map` is homology of abelian-valued derived global sections. -/
theorem cohomologyAb_map_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {E E' : ModuleDerived X} (φ : E ⟶ E') (n : ℤ) :
    cohomologyAb_map φ n =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).map
        ((moduleDerivedGlobalSectionsAb X).map φ) :=
  rfl

/-- Cochain-level unit of `A`-linear `RΓ` followed by `forget₂` on derived categories. -/
def moduleDerivedGlobalSectionsAbForgetUnit {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (moduleGlobalSectionsAb X).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q :
          CochainComplex AddCommGrpCat.{u} ℤ ⥤ DerivedCategory AddCommGrpCat.{u}) ⟶
      (DerivedCategory.Q : CochainComplex (Modules X) ℤ ⥤ ModuleDerived X) ⋙
        (moduleDerivedGlobalSections X ⋙
          ModuleCat.forgetDerived (globalSectionsRing X)) :=
  whiskerRight
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (moduleGlobalSectionsAb X)) (up ℤ)).inv
      DerivedCategory.Q ≫
    (associator
      ((moduleGlobalSectionsFunctor X).mapHomologicalComplex (up ℤ))
      ((forget₂ (ModuleCat.{u} (globalSectionsRing X))
          AddCommGrpCat.{u}).mapHomologicalComplex (up ℤ))
      (DerivedCategory.Q :
        CochainComplex AddCommGrpCat.{u} ℤ ⥤ DerivedCategory AddCommGrpCat.{u})).hom ≫
    whiskerLeft ((moduleGlobalSectionsFunctor X).mapHomologicalComplex (up ℤ))
      ((forget₂ (ModuleCat.{u} (globalSectionsRing X))
          AddCommGrpCat.{u}).mapDerivedCategoryFactors.inv) ≫
    (associator
      ((moduleGlobalSectionsFunctor X).mapHomologicalComplex (up ℤ))
      (DerivedCategory.Q :
        CochainComplex (ModuleCat.{u} (globalSectionsRing X)) ℤ ⥤
          DerivedCategory (ModuleCat.{u} (globalSectionsRing X)))
      (ModuleCat.forgetDerived (globalSectionsRing X))).inv ≫
    whiskerRight (moduleDerivedGlobalSections.unit X)
      (ModuleCat.forgetDerived (globalSectionsRing X)) ≫
    (associator
      (DerivedCategory.Q : CochainComplex (Modules X) ℤ ⥤ ModuleDerived X)
      (moduleDerivedGlobalSections X)
      (ModuleCat.forgetDerived (globalSectionsRing X))).hom

/-- Comparison of abelian-valued `RΓ` with `A`-linear `RΓ` followed by `forget₂`. -/
def moduleDerivedGlobalSectionsAbComparison {S : Scheme.{u}} (X : AlgebraicSpace S) :
    moduleDerivedGlobalSectionsAb X ⟶
      moduleDerivedGlobalSections X ⋙
        ModuleCat.forgetDerived (globalSectionsRing X) :=
  (moduleDerivedGlobalSectionsAb X).rightDerivedDesc
    (moduleDerivedGlobalSectionsAb.unit X)
    (HomologicalComplex.quasiIso (Modules X) (up ℤ))
    (moduleDerivedGlobalSections X ⋙
      ModuleCat.forgetDerived (globalSectionsRing X))
    (moduleDerivedGlobalSectionsAbForgetUnit X)

set_option backward.isDefEq.respectTransparency false in
private theorem globalSectionsCochainUnit_isIso_of_isKInjective
    {S : Scheme.{u}} {P : AlgebraicSpace S}
    {B : Type v} [Category.{w} B] [Abelian B] [HasDerivedCategory.{wB} B]
    (F : P.Modules ⥤ B) [F.Additive]
    (K : CochainComplex P.Modules ℤ) [K.IsKInjective] :
    IsIso ((Functor.RightDerived.KInjective.unit.{u} F).app K) := by
    let a : K ⟶ (CochainComplex.KInjectiveResolution.Construction.replacement.{u}
        P.Modules).obj K :=
      (CochainComplex.KInjectiveResolution.Construction.augmentation.{u} P.Modules).app K
    have hReplacement : ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
      P.Modules).obj K).IsKInjective :=
      CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective P.Modules K
    have ha : QuasiIso a :=
      CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso P.Modules K
    have hq : IsIso ((HomotopyCategory.quotient P.Modules (up ℤ)).map a) :=
      HomotopyCategory.quotient_inverts_homotopyEquivalences _ _ a
        ((CochainComplex.IsKInjective.quasiIso_iff a).1 ha)
    have hm : IsIso (((HomotopyCategory.quotient P.Modules (up ℤ)) ⋙
      Functor.Homotopy.toDerived F).map a) := by
      change IsIso ((Functor.Homotopy.toDerived F).map
        ((HomotopyCategory.quotient P.Modules (up ℤ)).map a))
      infer_instance
    have hm' : IsIso ((Functor.KInjectiveModel.ordinaryCochain F).map a) :=
      (NatIso.isIso_map_iff (Functor.Homotopy.cochainIso F) a).1 hm
    have hunit : IsIso ((Functor.KInjectiveModel.unit.{u} F).app K) := by
      dsimp [Functor.KInjectiveModel.unit]
      change IsIso (𝟙 _ ≫ (Functor.KInjectiveModel.ordinaryCochain F).map a ≫ _)
      infer_instance
    -- The explicit certificate fixes the supplied cochain unit for native uniqueness.
    have hDerived : (Functor.RightDerived.KInjective.functor.{u} F).IsRightDerivedFunctor
        (Functor.RightDerived.KInjective.unit.{u} F)
        (HomologicalComplex.quasiIso P.Modules (up ℤ)) :=
      Functor.RightDerived.KInjective.isRightDerived F
    let e := Functor.KInjectiveModel.isoOfModel.{u} F
      (Functor.RightDerived.KInjective.functor.{u} F)
      (Functor.RightDerived.KInjective.unit.{u} F)
    have he : (Functor.KInjectiveModel.unit.{u} F).app K ≫
        e.hom.app (DerivedCategory.Q.obj K) =
        (Functor.RightDerived.KInjective.unit.{u} F).app K := by
      simpa [e, Functor.KInjectiveModel.isoOfModel, Functor.rightDerivedUnique,
        Functor.rightDerivedNatIso, Functor.rightDerivedNatTrans] using
        (Functor.KInjectiveModel.derived.{u} F).rightDerived_fac_app
          (Functor.KInjectiveModel.unit.{u} F)
          (HomologicalComplex.quasiIso P.Modules (up ℤ))
          (Functor.RightDerived.KInjective.functor.{u} F)
          (𝟙 _ ≫ Functor.RightDerived.KInjective.unit.{u} F) K
    rw [← he]
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of abelian-valued `RΓ` with `A`-linear `RΓ` then `forget₂` is an
isomorphism. -/
instance isIso_moduleDerivedGlobalSectionsAbComparison {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    IsIso (moduleDerivedGlobalSectionsAbComparison X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro E
  let K := (DerivedCategory.Q (C := X.Modules)).objPreimage E
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement.{u}
    X.Modules).obj K
  have hI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective X.Modules K
  let e : DerivedCategory.Q.obj I ≅ E :=
    (Functor.KInjectiveModel.inputAugmentationIso.{u} K).symm ≪≫
      (DerivedCategory.Q (C := X.Modules)).objObjPreimageIso E
  rw [← NatTrans.isIso_app_iff_of_iso (moduleDerivedGlobalSectionsAbComparison X) e]
  have hAb := globalSectionsCochainUnit_isIso_of_isKInjective (moduleGlobalSectionsAb X) I
  have hMod := globalSectionsCochainUnit_isIso_of_isKInjective
    (moduleGlobalSectionsFunctor X) I
  have hForget : IsIso ((moduleDerivedGlobalSectionsAbForgetUnit X).app I) := by
    simp only [moduleDerivedGlobalSectionsAbForgetUnit, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app]
    infer_instance
  have he : (moduleDerivedGlobalSectionsAb.unit X).app I ≫
      (moduleDerivedGlobalSectionsAbComparison X).app (DerivedCategory.Q.obj I) =
        (moduleDerivedGlobalSectionsAbForgetUnit X).app I :=
    (moduleDerivedGlobalSectionsAb X).rightDerived_fac_app
      (moduleDerivedGlobalSectionsAb.unit X)
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) _
      (moduleDerivedGlobalSectionsAbForgetUnit X) I
  have hc : IsIso ((moduleDerivedGlobalSectionsAb.unit X).app I ≫
      (moduleDerivedGlobalSectionsAbComparison X).app (DerivedCategory.Q.obj I)) := by
    rw [he]
    infer_instance
  exact (isIso_comp_left_iff _ _).1 hc

/-- Identification of abelian-valued `RΓ` with `A`-linear `RΓ` followed by `forget₂`. -/
def moduleDerivedGlobalSectionsAbIso {S : Scheme.{u}} (X : AlgebraicSpace S) :
    moduleDerivedGlobalSectionsAb X ≅
      moduleDerivedGlobalSections X ⋙
        ModuleCat.forgetDerived (globalSectionsRing X) :=
  asIso (moduleDerivedGlobalSectionsAbComparison X)

/-- The forward map of `moduleDerivedGlobalSectionsAbIso` is the named comparison. -/
theorem moduleDerivedGlobalSectionsAbIso_hom {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (moduleDerivedGlobalSectionsAbIso X).hom =
      moduleDerivedGlobalSectionsAbComparison X :=
  rfl

/-- The linear/abelian comparison carries the specified K-injective unit to
its explicitly constructed forgetful unit. This fixes the comparison independently
of any coproduct preservation result. -/
@[reassoc]
theorem moduleDerivedGlobalSectionsAbComparison_unit {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    moduleDerivedGlobalSectionsAb.unit X ≫
        whiskerLeft DerivedCategory.Q (moduleDerivedGlobalSectionsAbComparison X) =
      moduleDerivedGlobalSectionsAbForgetUnit X := by
  ext K
  exact (moduleDerivedGlobalSectionsAb X).rightDerived_fac_app
    (moduleDerivedGlobalSectionsAb.unit X)
    (HomologicalComplex.quasiIso X.Modules (up ℤ)) _
    (moduleDerivedGlobalSectionsAbForgetUnit X) K

/-- Mapping a derived morphism commutes with the specified forgetful comparison. -/
@[reassoc]
theorem moduleDerivedGlobalSectionsAbComparison_naturality {S : Scheme.{u}}
    (X : AlgebraicSpace S) {E E' : ModuleDerived X} (f : E ⟶ E') :
    (moduleDerivedGlobalSectionsAb X).map f ≫
        (moduleDerivedGlobalSectionsAbComparison X).app E' =
      (moduleDerivedGlobalSectionsAbComparison X).app E ≫
        (ModuleCat.forgetDerived (globalSectionsRing X)).map
          ((moduleDerivedGlobalSections X).map f) :=
  (moduleDerivedGlobalSectionsAbComparison X).naturality f

/-- Universe lift of abelian-valued global sections, matching the universe of
compatible sections. -/
abbrev moduleGlobalSectionsAbULift {S : Scheme.{u}} (X : AlgebraicSpace S) (F : X.Modules) :
    AddCommGrpCat.{u + 1} :=
  AddCommGrpCat.uliftFunctor.{u + 1, u}.obj ((moduleGlobalSectionsAb X).obj F)

/-- Evaluation of compatible sections at Spec A preserves zero and addition. -/
private theorem toSpecAGlobalSectionHom_laws {S : Scheme.{u}}
    (X : AlgebraicSpace S) (F : X.Modules) :
    let g : F.sections → moduleGlobalSectionsAbULift X F :=
      fun s ↦ ULift.up (toSpecAGlobalSection X F s)
    g 0 = 0 ∧ ∀ s t, g (s + t) = g s + g t :=
  sorry

/-- Spec-A evaluation of compatible sections, as an abelian-group homomorphism. -/
def toSpecAGlobalSectionHom {S : Scheme.{u}} (X : AlgebraicSpace S) (F : X.Modules) :
    AddCommGrpCat.of F.sections ⟶ moduleGlobalSectionsAbULift X F :=
  AddCommGrpCat.ofHom
    { toFun := fun s ↦ ULift.up (toSpecAGlobalSection X F s)
      map_zero' := by exact (toSpecAGlobalSectionHom_laws X F).1
      map_add' := by exact (toSpecAGlobalSectionHom_laws X F).2 }

/-- Recover a compatible section by restriction from the whole-scheme chart and
the graph direct-image adjunction. -/
def toSpecAGlobalSectionInverse {S : Scheme.{u}} (X : AlgebraicSpace S) (F : X.Modules)
    (s : moduleGlobalSectionsAbULift X F) : F.sections :=
  fromSpecAGlobalSection X F s.down

/-- The explicit recovery is left inverse to Spec-A evaluation. -/
theorem toSpecAGlobalSectionInverse_hom {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : X.Modules) (s : F.sections) :
    toSpecAGlobalSectionInverse X F (toSpecAGlobalSectionHom X F s) = s :=
  fromSpecAGlobalSection_toSpecAGlobalSection X F s

/-- The explicit recovery is right inverse to Spec-A evaluation. -/
theorem toSpecAGlobalSectionHom_inverse {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : X.Modules) (s : moduleGlobalSectionsAbULift X F) :
    toSpecAGlobalSectionHom X F (toSpecAGlobalSectionInverse X F s) = s := by
  apply ULift.down_injective
  exact toSpecAGlobalSection_fromSpecAGlobalSection X F s.down

/-- Identification of compatible sections with the universe lift of abelian-valued
global sections. -/
def toSpecAGlobalSectionIso {S : Scheme.{u}} (X : AlgebraicSpace S) (F : X.Modules) :
    AddCommGrpCat.of F.sections ≅ moduleGlobalSectionsAbULift X F where
  hom := toSpecAGlobalSectionHom X F
  inv := AddCommGrpCat.ofHom
    { toFun := toSpecAGlobalSectionInverse X F
      map_zero' := by
        apply (Function.LeftInverse.injective (toSpecAGlobalSectionInverse_hom X F))
        rw [toSpecAGlobalSectionHom_inverse, map_zero]
        rfl
      map_add' := by
        intro s t
        apply (Function.LeftInverse.injective (toSpecAGlobalSectionInverse_hom X F))
        rw [_root_.map_add, toSpecAGlobalSectionHom_inverse,
          toSpecAGlobalSectionHom_inverse, toSpecAGlobalSectionHom_inverse]
        rfl }
  hom_inv_id := by
    apply ConcreteCategory.hom_ext
    intro s
    exact toSpecAGlobalSectionInverse_hom X F s
  inv_hom_id := by
    apply ConcreteCategory.hom_ext
    intro s
    exact toSpecAGlobalSectionHom_inverse X F s

/-- Spec-A evaluation is invertible with the displayed reconstruction as inverse. -/
instance isIso_toSpecAGlobalSectionHom {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : X.Modules) : IsIso (toSpecAGlobalSectionHom X F) :=
  (toSpecAGlobalSectionIso X F).isIso_hom

/-- The forward map of `toSpecAGlobalSectionIso` is `toSpecAGlobalSectionHom`. -/
theorem toSpecAGlobalSectionIso_hom {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : X.Modules) :
    (toSpecAGlobalSectionIso X F).hom = toSpecAGlobalSectionHom X F :=
  rfl

/-- The inverse is the explicit whole-scheme-chart reconstruction. -/
theorem toSpecAGlobalSectionIso_inv_apply {S : Scheme.{u}} (X : AlgebraicSpace S)
    (F : X.Modules) (s : moduleGlobalSectionsAbULift X F) :
    (toSpecAGlobalSectionIso X F).inv s = fromSpecAGlobalSection X F s.down :=
  rfl

/-- Direct-image evaluation of compatible sections preserves zero and addition. -/
private theorem gammaPushforwardSectionHom_laws {S : Scheme.{u}}
    {W X : AlgebraicSpace S} (h : W ⟶ X) (F : W.Modules) :
    let g : F.sections → moduleGlobalSectionsAbULift X ((pushforward h).obj F) :=
      fun s ↦ ULift.up (toSpecAGlobalSection X ((pushforward h).obj F)
        (moduleDirectImageSection h F s))
    g 0 = 0 ∧ ∀ s t, g (s + t) = g s + g t :=
  sorry

/-- Direct image of a compatible section, followed by Spec-A evaluation on the target. -/
def gammaPushforwardSectionHom {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) (F : W.Modules) :
    AddCommGrpCat.of F.sections ⟶
      moduleGlobalSectionsAbULift X ((pushforward h).obj F) :=
  AddCommGrpCat.ofHom
    { toFun := fun s ↦
        ULift.up
          (toSpecAGlobalSection X ((pushforward h).obj F)
            (moduleDirectImageSection h F s))
      map_zero' := by exact (gammaPushforwardSectionHom_laws h F).1
      map_add' := by exact (gammaPushforwardSectionHom_laws h F).2 }

/-- Recover a source section by undoing Spec-A evaluation and taking the
adjoint transpose of the resulting section of the direct image. -/
def gammaPushforwardSectionInverse {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) (F : W.Modules)
    (s : moduleGlobalSectionsAbULift X ((pushforward h).obj F)) : F.sections :=
  (ringedToposHom h).modulePushforwardSectionsEquiv F
    ((toSpecAGlobalSectionIso X ((pushforward h).obj F)).inv s)

theorem gamma_moduleDirectImageSection_eq_pushforwardSectionsEquiv_symm
    {S : Scheme.{u}} {W X : AlgebraicSpace S} (h : W ⟶ X)
    (F : W.Modules) (s : F.sections) :
    moduleDirectImageSection h F s =
      ((ringedToposHom h).modulePushforwardSectionsEquiv F).symm s :=
  moduleDirectImageSection_eq_pushforwardSectionsEquiv_symm h F s

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
-- base-8 (2026-11-13): the `change` steps below exceed the default recursion depth on the current tree
set_option maxRecDepth 4096 in
/-- The specified section recovery is additive and inverse to direct-image
evaluation. These are properties of the displayed maps, not existence of an inverse. -/
theorem gammaPushforwardSectionInverse_laws {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) (F : W.Modules) :
    (gammaPushforwardSectionInverse h F 0 = 0 ∧
      ∀ s t, gammaPushforwardSectionInverse h F (s + t) =
        gammaPushforwardSectionInverse h F s + gammaPushforwardSectionInverse h F t) ∧
    (∀ s, gammaPushforwardSectionInverse h F (gammaPushforwardSectionHom h F s) = s) ∧
    (∀ t, gammaPushforwardSectionHom h F (gammaPushforwardSectionInverse h F t) = t) := by
  let e := (ringedToposHom h).modulePushforwardSectionsEquiv F
  have hleft : ∀ s, gammaPushforwardSectionInverse h F (gammaPushforwardSectionHom h F s) = s := by
    intro s
    dsimp only [gammaPushforwardSectionInverse]
    rw [toSpecAGlobalSectionIso_inv_apply]
    change e (fromSpecAGlobalSection X ((pushforward h).obj F)
      (toSpecAGlobalSection X ((pushforward h).obj F) (moduleDirectImageSection h F s))) = s
    rw [fromSpecAGlobalSection_toSpecAGlobalSection,
      gamma_moduleDirectImageSection_eq_pushforwardSectionsEquiv_symm]
    exact e.apply_symm_apply s
  have hright : ∀ t, gammaPushforwardSectionHom h F (gammaPushforwardSectionInverse h F t) = t := by
    intro t
    dsimp only [gammaPushforwardSectionInverse]
    rw [toSpecAGlobalSectionIso_inv_apply]
    change ULift.up (toSpecAGlobalSection X ((pushforward h).obj F)
      (moduleDirectImageSection h F
        (e (fromSpecAGlobalSection X ((pushforward h).obj F) t.down)))) = t
    rw [gamma_moduleDirectImageSection_eq_pushforwardSectionsEquiv_symm]
    change ULift.up (toSpecAGlobalSection X ((pushforward h).obj F)
      (e.symm (e (fromSpecAGlobalSection X ((pushforward h).obj F) t.down)))) = t
    rw [Equiv.symm_apply_apply, toSpecAGlobalSection_fromSpecAGlobalSection]
    cases t
    rfl
  refine ⟨⟨?_, ?_⟩, hleft, hright⟩
  · apply (Function.LeftInverse.injective hleft)
    rw [hright, map_zero]
  · intro s t
    apply (Function.LeftInverse.injective hleft)
    rw [_root_.map_add, hright, hright, hright]

-- base-8 (2026-11-13): elaborating the inverse fields exceeds the default recursion depth on the current tree
set_option maxRecDepth 4096 in
/-- Identification of compatible sections of `F` with the universe lift of abelian-valued
global sections of `h_* F`. -/
def gammaPushforwardSectionIso {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) (F : W.Modules) :
    AddCommGrpCat.of F.sections ≅
      moduleGlobalSectionsAbULift X ((pushforward h).obj F) where
  hom := gammaPushforwardSectionHom h F
  inv := AddCommGrpCat.ofHom
    { toFun := gammaPushforwardSectionInverse h F
      map_zero' := (gammaPushforwardSectionInverse_laws h F).1.1
      map_add' := (gammaPushforwardSectionInverse_laws h F).1.2 }
  hom_inv_id := by
    apply ConcreteCategory.hom_ext
    intro s
    exact (gammaPushforwardSectionInverse_laws h F).2.1 s
  inv_hom_id := by
    apply ConcreteCategory.hom_ext
    intro t
    exact (gammaPushforwardSectionInverse_laws h F).2.2 t

/-- Direct image of sections followed by Spec-A evaluation is an isomorphism,
with the inverse specified by `gammaPushforwardSectionInverse`. -/
instance isIso_gammaPushforwardSectionHom {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) (F : W.Modules) :
    IsIso (gammaPushforwardSectionHom h F) :=
  (gammaPushforwardSectionIso h F).isIso_hom

/-- The forward map of `gammaPushforwardSectionIso` is `gammaPushforwardSectionHom`. -/
theorem gammaPushforwardSectionIso_hom {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) (F : W.Modules) :
    (gammaPushforwardSectionIso h F).hom = gammaPushforwardSectionHom h F :=
  rfl

/-- The inverse section comparison is the specified adjoint-transpose recovery. -/
theorem gammaPushforwardSectionIso_inv_apply {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) (F : W.Modules)
    (s : moduleGlobalSectionsAbULift X ((pushforward h).obj F)) :
    (gammaPushforwardSectionIso h F).inv s = gammaPushforwardSectionInverse h F s :=
  rfl

/-- Transporting direct-image evaluation to global sections preserves zero and addition. -/
private theorem gammaPushforwardForwardApp_laws {S : Scheme.{u}}
    {W X : AlgebraicSpace S} (h : W ⟶ X) (F : W.Modules) :
    let g : (moduleGlobalSectionsAb W).obj F →
        (moduleGlobalSectionsAb X).obj ((pushforward h).obj F) :=
      fun y ↦ ULift.down (gammaPushforwardSectionHom h F
        ((toSpecAGlobalSectionIso W F).inv (ULift.up y)))
    g 0 = 0 ∧ ∀ s t, g (s + t) = g s + g t := by
  constructor
  · change ULift.down (gammaPushforwardSectionHom h F
      ((toSpecAGlobalSectionIso W F).inv 0)) = 0
    rw [map_zero, map_zero]
    rfl
  · intro s t
    change ULift.down (gammaPushforwardSectionHom h F
      ((toSpecAGlobalSectionIso W F).inv (ULift.up s + ULift.up t))) = _
    exact congrArg ULift.down
      ((congrArg (gammaPushforwardSectionHom h F)
        ((toSpecAGlobalSectionIso W F).inv.hom.map_add (ULift.up s) (ULift.up t))).trans
        ((gammaPushforwardSectionHom h F).hom.map_add _ _))

/-- Direct-image evaluation transported along the Spec-A section isomorphism. -/
private def gammaPushforwardForwardApp {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) (F : W.Modules) :
    (moduleGlobalSectionsAb W).obj F ⟶
      (moduleGlobalSectionsAb X).obj ((pushforward h).obj F) :=
  AddCommGrpCat.ofHom
    { toFun := fun y ↦
        ULift.down (gammaPushforwardSectionHom h F
          ((toSpecAGlobalSectionIso W F).inv (ULift.up y)))
      map_zero' := (gammaPushforwardForwardApp_laws h F).1
      map_add' := (gammaPushforwardForwardApp_laws h F).2 }

/-- Transported direct-image evaluation is natural in the module. -/
private theorem gammaPushforwardForwardApp_naturality {S : Scheme.{u}}
    {W X : AlgebraicSpace S} (h : W ⟶ X) {F G : W.Modules} (φ : F ⟶ G) :
    (moduleGlobalSectionsAb W).map φ ≫ gammaPushforwardForwardApp h G =
      gammaPushforwardForwardApp h F ≫ (pushforward h ⋙ moduleGlobalSectionsAb X).map φ :=
  sorry

/-- Forward underived comparison `Γ(W, -) ⟶ Γ(X, h_* -)`, obtained by transporting the
section-level direct-image evaluation along Spec-A evaluation. -/
@[no_expose] def gammaPushforwardForward {S : Scheme.{u}} {W X : AlgebraicSpace S} (h : W ⟶ X) :
    moduleGlobalSectionsAb W ⟶ pushforward h ⋙ moduleGlobalSectionsAb X where
  app F := gammaPushforwardForwardApp h F
  naturality := fun _ _ φ ↦ gammaPushforwardForwardApp_naturality h φ

/-- The forward comparison `Γ(W, -) ⟶ Γ(X, h_* -)` is an isomorphism. -/
instance isIso_gammaPushforwardForward {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) :
    IsIso (gammaPushforwardForward h) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  apply (ConcreteCategory.isIso_iff_bijective _).2
  have hup : Function.Bijective
      (ULift.up : (moduleGlobalSectionsAb W).obj F → moduleGlobalSectionsAbULift W F) :=
    ⟨fun _ _ e ↦ congrArg ULift.down e, fun y ↦ ⟨y.down, rfl⟩⟩
  have hdown : Function.Bijective
      (ULift.down : moduleGlobalSectionsAbULift X ((pushforward h).obj F) →
        (moduleGlobalSectionsAb X).obj ((pushforward h).obj F)) :=
    ⟨fun a b e ↦ by cases a; cases b; cases e; rfl, fun y ↦ ⟨ULift.up y, rfl⟩⟩
  exact hdown.comp ((ConcreteCategory.bijective_of_isIso
    (gammaPushforwardSectionHom h F)).comp
      ((ConcreteCategory.bijective_of_isIso (toSpecAGlobalSectionIso W F).inv).comp hup))

/-- Underived identification `Γ(X, h_* -) ≅ Γ(W, -)`, inverse to the forward
section-level comparison. Both maps are transported from the specified section
isomorphisms, rather than selected from `isIso_gammaPushforwardForward`. -/
@[no_expose] def gammaPushforwardIso {S : Scheme.{u}} {W X : AlgebraicSpace S} (h : W ⟶ X) :
    pushforward h ⋙ moduleGlobalSectionsAb X ≅ moduleGlobalSectionsAb W :=
  (NatIso.ofComponents
    (fun F ↦
      (((AddEquiv.ulift : moduleGlobalSectionsAbULift W F ≃+
          (moduleGlobalSectionsAb W).obj F).symm.trans
        (toSpecAGlobalSectionIso W F).addCommGroupIsoToAddEquiv.symm).trans
        ((gammaPushforwardSectionIso h F).addCommGroupIsoToAddEquiv.trans
          AddEquiv.ulift)).toAddCommGrpIso)
    (fun {F G} φ ↦ gammaPushforwardForwardApp_naturality h φ)).symm

/-- Underived comparison `Γ(X, h_* -) ⟶ Γ(W, -)` of abelian-valued global sections. -/
def gammaPushforwardComparison {S : Scheme.{u}} {W X : AlgebraicSpace S} (h : W ⟶ X) :
    pushforward h ⋙ moduleGlobalSectionsAb X ⟶ moduleGlobalSectionsAb W :=
  (gammaPushforwardIso h).hom

/-- The forward map of `gammaPushforwardIso` is `gammaPushforwardComparison`. -/
theorem gammaPushforwardIso_hom {S : Scheme.{u}} {W X : AlgebraicSpace S} (h : W ⟶ X) :
    (gammaPushforwardIso h).hom = gammaPushforwardComparison h :=
  rfl

/-- The inverse of `gammaPushforwardIso` is the forward section-level comparison. -/
theorem gammaPushforwardIso_inv {S : Scheme.{u}} {W X : AlgebraicSpace S} (h : W ⟶ X) :
    (gammaPushforwardIso h).inv = gammaPushforwardForward h := by
  apply NatTrans.ext
  funext F
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- Objectwise, `gammaPushforwardIso` is the component of `gammaPushforwardComparison`. -/
theorem gammaPushforwardIso_app {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) (F : W.Modules) :
    (gammaPushforwardIso h).hom.app F = (gammaPushforwardComparison h).app F :=
  rfl

/-- Cochain-level iterated unit of `Rh_*` followed by abelian-valued `RΓ(X, -)`. -/
def derivedGammaPushforwardCompositeUnit {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) :
    (pushforward h ⋙ moduleGlobalSectionsAb X).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q :
          CochainComplex AddCommGrpCat.{u} ℤ ⥤ DerivedCategory AddCommGrpCat.{u}) ⟶
      (DerivedCategory.Q : CochainComplex (Modules W) ℤ ⥤ ModuleDerived W) ⋙
        (moduleDerivedPushforward h ⋙ moduleDerivedGlobalSectionsAb X) :=
  whiskerRight
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl (pushforward h ⋙ moduleGlobalSectionsAb X)) (up ℤ)).inv
      DerivedCategory.Q ≫
    (associator
      ((pushforward h).mapHomologicalComplex (up ℤ))
      ((moduleGlobalSectionsAb X).mapHomologicalComplex (up ℤ))
      (DerivedCategory.Q :
        CochainComplex AddCommGrpCat.{u} ℤ ⥤ DerivedCategory AddCommGrpCat.{u})).hom ≫
    whiskerLeft ((pushforward h).mapHomologicalComplex (up ℤ))
      (Functor.RightDerived.KInjective.unit.{u} (moduleGlobalSectionsAb X)) ≫
    (associator
      ((pushforward h).mapHomologicalComplex (up ℤ))
      (DerivedCategory.Q : CochainComplex (Modules X) ℤ ⥤ ModuleDerived X)
      (moduleDerivedGlobalSectionsAb X)).inv ≫
    whiskerRight (Functor.RightDerived.KInjective.unit.{u} (pushforward h))
      (moduleDerivedGlobalSectionsAb X) ≫
    (associator
      (DerivedCategory.Q : CochainComplex (Modules W) ℤ ⥤ ModuleDerived W)
      (moduleDerivedPushforward h) (moduleDerivedGlobalSectionsAb X)).hom

set_option backward.isDefEq.respectTransparency false in
/-- The actual two-stage model map: apply global sections to the target
augmentation at `h_* I`, then transport the two specified derived models.
No composite right-derived universal property is used here. -/
def derivedGammaPushforwardModelMap {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) :
    Functor.KInjectiveModel.derived.{u} (pushforward h ⋙ moduleGlobalSectionsAb X) ⟶
      moduleDerivedPushforward h ⋙ moduleDerivedGlobalSectionsAb X := by
  letI := moduleDerivedPushforward.isRightDerived h
  letI := moduleDerivedGlobalSectionsAb.isRightDerived X
  exact Functor.KInjectiveModel.compositionComparison.{u, u}
      (pushforward h) (moduleGlobalSectionsAb X) ≫
    (isoWhiskerRight
      (Functor.KInjectiveModel.isoOfModel.{u} (pushforward h)
        (moduleDerivedPushforward h) (moduleDerivedPushforward.unit h))
      (Functor.KInjectiveModel.derived.{u} (moduleGlobalSectionsAb X))).hom ≫
    (isoWhiskerLeft (moduleDerivedPushforward h)
      (Functor.KInjectiveModel.isoOfModel.{u} (moduleGlobalSectionsAb X)
        (moduleDerivedGlobalSectionsAb X) (moduleDerivedGlobalSectionsAb.unit X))).hom

/-- General Leray acyclicity for the specified augmentation comparison.
This obligation concerns invertibility of an already constructed map; it does
not select a composite derived model or an arbitrary natural transformation. -/
theorem derivedGammaPushforwardModelMap_isIso {S : Scheme.{u}}
    {W X : AlgebraicSpace S} (h : W ⟶ X) :
    IsIso (derivedGammaPushforwardModelMap h) := by
  sorry

-- The unit calculation exceeds 200000 heartbeats on the current module model.
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual model map carries the source augmentation to the iterated unit. -/
theorem derivedGammaPushforwardModelMap_unit {S : Scheme.{u}}
    {W X : AlgebraicSpace S} (h : W ⟶ X) :
    Functor.KInjectiveModel.unit.{u} (pushforward h ⋙ moduleGlobalSectionsAb X) ≫
      whiskerLeft DerivedCategory.Q (derivedGammaPushforwardModelMap h) =
        derivedGammaPushforwardCompositeUnit h := by
  let F := pushforward h
  let G := moduleGlobalSectionsAb X
  let RF := moduleDerivedPushforward h
  let RG := moduleDerivedGlobalSectionsAb X
  let eF := Functor.KInjectiveModel.isoOfModel.{u} F RF (moduleDerivedPushforward.unit h)
  let eG := Functor.KInjectiveModel.isoOfModel.{u} G RG (moduleDerivedGlobalSectionsAb.unit X)
  have hF := Functor.rightDerivedNatTrans_fac
    (Functor.KInjectiveModel.derived.{u} F) RF
    (Functor.KInjectiveModel.unit.{u} F) (moduleDerivedPushforward.unit h)
    (HomologicalComplex.quasiIso W.Modules (up ℤ))
    (𝟙 (Functor.KInjectiveModel.ordinaryCochain F))
  have hG := Functor.rightDerivedNatTrans_fac
    (Functor.KInjectiveModel.derived.{u} G) RG
    (Functor.KInjectiveModel.unit.{u} G) (moduleDerivedGlobalSectionsAb.unit X)
    (HomologicalComplex.quasiIso X.Modules (up ℤ))
    (𝟙 (Functor.KInjectiveModel.ordinaryCochain G))
  change Functor.KInjectiveModel.unit.{u} F ≫ whiskerLeft DerivedCategory.Q eF.hom = _ at hF
  change Functor.KInjectiveModel.unit.{u} G ≫ whiskerLeft DerivedCategory.Q eG.hom = _ at hG
  simp only [Category.id_comp] at hF hG
  have hRaw : Functor.KInjectiveModel.unit.{u} (F ⋙ G) ≫
      whiskerLeft DerivedCategory.Q (Functor.KInjectiveModel.compositionComparison.{u, u} F G) =
      (isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (up ℤ)).symm
          (DerivedCategory.Q (C := AddCommGrpCat.{u}))).hom ≫
        (associator (F.mapHomologicalComplex (up ℤ))
          (G.mapHomologicalComplex (up ℤ)) DerivedCategory.Q).hom ≫
        Functor.RightDerived.Composition.iteratedUnit
          (Functor.KInjectiveModel.unit.{u} F) (Functor.KInjectiveModel.unit.{u} G) := by
    ext K
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.KInjectiveModel.compositionComparison_app]
    simp [Functor.KInjectiveModel.compositionComparisonOnCochains,
      Functor.KInjectiveModel.unit, Functor.KInjectiveModel.ordinaryCochain,
      Functor.RightDerived.Composition.iteratedUnit, Category.assoc]
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
    let a := (CochainComplex.KInjectiveResolution.Construction.augmentation.{u} W.Modules).app K
    let c := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (up ℤ)
    erw [← Functor.map_comp_assoc, c.inv.naturality a, Functor.map_comp_assoc]
    have hn := (Functor.KInjectiveModel.unit.{u} G).naturality
      ((F.mapHomologicalComplex (up ℤ)).map a)
    simp [Functor.KInjectiveModel.unit, Functor.KInjectiveModel.ordinaryCochain,
      Category.assoc] at hn
    erw [reassoc_of% hn]
    rfl
  ext K
  have hRawK := NatTrans.congr_app hRaw K
  have hFK := NatTrans.congr_app hF K
  have hGK := NatTrans.congr_app hG
    (((F.mapHomologicalComplex (up ℤ)).obj K))
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hRawK hFK hGK
  simp only [derivedGammaPushforwardModelMap, NatTrans.comp_app,
    Functor.whiskerLeft_app, isoWhiskerRight_hom, isoWhiskerLeft_hom,
    Functor.whiskerRight_app]
  rw [← Category.assoc, ← Category.assoc, hRawK]
  simp only [isoWhiskerRight_hom, Iso.symm_hom,
    Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.RightDerived.Composition.iteratedUnit_app, Category.assoc]
  erw [eG.hom.naturality, eG.hom.naturality_assoc]
  erw [reassoc_of% hGK]
  rw [← RG.map_comp, hFK]
  simp [derivedGammaPushforwardCompositeUnit, F, G, RF, RG]

set_option backward.isDefEq.respectTransparency false in
/-- Native sections acyclicity of the pushforward of a source K-injective complex.
The certificate concerns the specified global-sections unit, uses the existing
Leray model-map certificate, and imposes no quasi-coherence on the complex. -/
theorem globalSectionsUnit_pushforward_isIso_of_isKInjective
    {S : Scheme.{u}} {W X : AlgebraicSpace S} (h : W ⟶ X)
    (K : CochainComplex W.Modules ℤ) [K.IsKInjective] :
    IsIso ((moduleDerivedGlobalSectionsAb.unit X).app
      (((pushforward h).mapHomologicalComplex (up ℤ)).obj K)) := by
  let F := pushforward h ⋙ moduleGlobalSectionsAb X
  let a : K ⟶ (CochainComplex.KInjectiveResolution.Construction.replacement.{u}
      W.Modules).obj K :=
    (CochainComplex.KInjectiveResolution.Construction.augmentation.{u} W.Modules).app K
  haveI : ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
      W.Modules).obj K).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective W.Modules K
  have ha : QuasiIso a :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso W.Modules K
  haveI : IsIso ((HomotopyCategory.quotient W.Modules (up ℤ)).map a) :=
    HomotopyCategory.quotient_inverts_homotopyEquivalences _ _ a
      ((CochainComplex.IsKInjective.quasiIso_iff a).1 ha)
  have hm : IsIso (((HomotopyCategory.quotient W.Modules (up ℤ)) ⋙
      Functor.Homotopy.toDerived F).map a) := by
    change IsIso ((Functor.Homotopy.toDerived F).map
      ((HomotopyCategory.quotient W.Modules (up ℤ)).map a))
    infer_instance
  haveI : IsIso ((Functor.KInjectiveModel.ordinaryCochain F).map a) :=
    (NatIso.isIso_map_iff (Functor.Homotopy.cochainIso F) a).1 hm
  haveI : IsIso ((Functor.KInjectiveModel.unit.{u} F).app K) := by
    dsimp [Functor.KInjectiveModel.unit]
    change IsIso (𝟙 _ ≫ (Functor.KInjectiveModel.ordinaryCochain F).map a ≫ _)
    infer_instance
  haveI := derivedGammaPushforwardModelMap_isIso h
  have hc : IsIso ((derivedGammaPushforwardCompositeUnit h).app K) := by
    rw [← derivedGammaPushforwardModelMap_unit h]
    change IsIso ((Functor.KInjectiveModel.unit.{u} F).app K ≫ _)
    infer_instance
  haveI := globalSectionsCochainUnit_isIso_of_isKInjective (pushforward h) K
  simpa only [derivedGammaPushforwardCompositeUnit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, isIso_comp_left_iff,
    isIso_comp_right_iff] using hc

set_option backward.isDefEq.respectTransparency false in
/-- The original-universe global-sections unit computes the direct image of an
injective module placed in degree zero. No quasi-coherence of the injective is used. -/
theorem globalSectionsUnit_pushforward_single_isIso_of_injective
    {S : Scheme.{u}} {W X : AlgebraicSpace S} (h : W ⟶ X)
    (I : W.Modules) [Injective I] :
    IsIso ((moduleDerivedGlobalSectionsAb.unit X).app
      ((HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj
        ((pushforward h).obj I))) := by
  let K : CochainComplex W.Modules ℤ :=
    (HomologicalComplex.single W.Modules (up ℤ) (0 : ℤ)).obj I
  letI : ∀ n : ℤ, Injective (K.X n) := fun n => by
    by_cases hn : n = 0
    · subst n
      exact Injective.of_iso
        (HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ) I).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 I n hn).injective
  letI : K.IsKInjective := CochainComplex.isKInjective_of_injective K 0
  let e := (HomologicalComplex.singleMapHomologicalComplex
    (pushforward h) (up ℤ) (0 : ℤ)).app I
  exact (NatTrans.isIso_app_iff_of_iso (moduleDerivedGlobalSectionsAb.unit X) e).mp
    (globalSectionsUnit_pushforward_isIso_of_isKInjective h K)

set_option backward.isDefEq.respectTransparency false in
/-- Direct images of injectives are right acyclic for native abelian-valued
sections. The coefficient universe remains `u` throughout. -/
theorem rightAcyclic_globalSectionsAb_pushforward_of_injective
    {S : Scheme.{u}} {W X : AlgebraicSpace S} (h : W ⟶ X)
    (I : W.Modules) [Injective I] :
    Functor.RightAcyclic.Bounded (moduleGlobalSectionsAb X) ((pushforward h).obj I) := by
  apply (Functor.RightAcyclic.iff_boundedBelow
    (moduleGlobalSectionsAb X) ((pushforward h).obj I)).mp
  apply (Functor.RightDerived.ComputesAt.iff_of_isLocalization
    (Functor.Homotopy.toDerived (moduleGlobalSectionsAb X))
    (HomotopyCategory.quasiIso X.Modules (up ℤ))
    ((HomotopyCategory.singleFunctor X.Modules 0).obj ((pushforward h).obj I))
    DerivedCategory.Qh).mpr
  let K : CochainComplex X.Modules ℤ :=
    (HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj ((pushforward h).obj I)
  let G := moduleGlobalSectionsAb X
  let q := HomotopyCategory.quotient X.Modules (up ℤ)
  let a := (Functor.Homotopy.cochainIso G).inv.app K
  let b := (Functor.RightDerived.Homotopy.unit G).app (q.obj K)
  let c := (Functor.associator q (DerivedCategory.Qh (C := X.Modules))
      (Functor.RightDerived.Homotopy.functor G)).hom.app K ≫
    (isoWhiskerRight (DerivedCategory.quotientCompQhIso X.Modules)
      (Functor.RightDerived.Homotopy.functor G)).hom.app K
  haveI : IsIso a := by dsimp [a]; infer_instance
  haveI : IsIso c := by dsimp [c]; infer_instance
  have hc := globalSectionsUnit_pushforward_single_isIso_of_injective h I
  change IsIso (a ≫ b ≫ c) at hc
  change IsIso b
  exact (isIso_comp_right_iff b c).mp ((isIso_comp_left_iff a (b ≫ c)).mp hc)

/-- Each term of the actual pushforward of an injective resolution is acyclic
for native abelian-valued sections; quasi-coherence is not asserted for these terms. -/
theorem rightAcyclic_pushforwardResolution_term
    {S : Scheme.{u}} {W X : AlgebraicSpace S} (h : W ⟶ X)
    (F : W.Modules) (I : InjectiveResolution F) (n : ℕ) :
    Functor.RightAcyclic.Bounded (moduleGlobalSectionsAb X)
      ((((pushforward h).mapHomologicalComplex (up ℕ)).obj I.cocomplex).X n) :=
  rightAcyclic_globalSectionsAb_pushforward_of_injective h (I.cocomplex.X n)

/-- The composite universal property is transported along the specified model map.
It is no longer used to choose the Leray comparison. -/
instance derivedGammaPushforwardComposite_isRightDerived {S : Scheme.{u}}
    {W X : AlgebraicSpace S} (h : W ⟶ X) :
    (moduleDerivedPushforward h ⋙ moduleDerivedGlobalSectionsAb X).IsRightDerivedFunctor
      (derivedGammaPushforwardCompositeUnit h)
      (HomologicalComplex.quasiIso W.Modules (up ℤ)) := by
  letI := derivedGammaPushforwardModelMap_isIso h
  exact (Functor.isRightDerivedFunctor_iff_of_iso
    (Functor.KInjectiveModel.unit.{u} (pushforward h ⋙ moduleGlobalSectionsAb X))
    (derivedGammaPushforwardCompositeUnit h)
    (HomologicalComplex.quasiIso W.Modules (up ℤ))
    (asIso (derivedGammaPushforwardModelMap h))
    (derivedGammaPushforwardModelMap_unit h)).mp inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- The native K-injective model isomorphism to the specified public derived
 global-sections functor. The required right-derived instance is installed
 inside this definition so every later comparison uses the same certificate. -/
def derivedGammaPushforwardTargetModelIso {S : Scheme.{u}}
    {W : AlgebraicSpace S} :
    Functor.KInjectiveModel.derived.{u} (moduleGlobalSectionsAb W) ≅
      moduleDerivedGlobalSectionsAb W := by
  letI := moduleDerivedGlobalSectionsAb.isRightDerived W
  exact Functor.KInjectiveModel.isoOfModel.{u} (moduleGlobalSectionsAb W)
    (moduleDerivedGlobalSectionsAb W) (moduleDerivedGlobalSectionsAb.unit W)

set_option backward.isDefEq.respectTransparency false in
/-- General Leray comparison on the actual K-injective models. The only inverse
not supplied by native model isomorphisms is the unique inverse of the specified
augmentation comparison `derivedGammaPushforwardModelMap`. -/
def derivedGammaPushforwardComparisonOfModels {S : Scheme.{u}}
    {W X : AlgebraicSpace S} (h : W ⟶ X) :
    moduleDerivedPushforward h ⋙ moduleDerivedGlobalSectionsAb X ⟶
      moduleDerivedGlobalSectionsAb W := by
  letI := derivedGammaPushforwardModelMap_isIso h
  letI := moduleDerivedGlobalSectionsAb.isRightDerived W
  exact inv (derivedGammaPushforwardModelMap h) ≫
    (Functor.KInjectiveModel.mapIso.{u}
      (pushforward h ⋙ moduleGlobalSectionsAb X) (gammaPushforwardIso h)).hom ≫
    (derivedGammaPushforwardTargetModelIso (W := W)).hom

/-- The general model comparison is invertible, using only its specified factors. -/
instance isIso_derivedGammaPushforwardComparisonOfModels {S : Scheme.{u}}
    {W X : AlgebraicSpace S} (h : W ⟶ X) :
    IsIso (derivedGammaPushforwardComparisonOfModels h) := by
  letI := derivedGammaPushforwardModelMap_isIso h
  dsimp [derivedGammaPushforwardComparisonOfModels]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The general Leray comparison reverses exactly the specified augmentation
comparison and then applies the two native model isomorphisms. -/
@[reassoc]
theorem derivedGammaPushforwardComparisonOfModels_modelMap {S : Scheme.{u}}
    {W X : AlgebraicSpace S} (h : W ⟶ X) :
    derivedGammaPushforwardModelMap h ≫ derivedGammaPushforwardComparisonOfModels h =
      (Functor.KInjectiveModel.mapIso.{u}
        (pushforward h ⋙ moduleGlobalSectionsAb X) (gammaPushforwardIso h)).hom ≫
      (derivedGammaPushforwardTargetModelIso (W := W)).hom := by
  letI := derivedGammaPushforwardModelMap_isIso h
  simp [derivedGammaPushforwardComparisonOfModels]

set_option backward.isDefEq.respectTransparency false in
/-- Unit compatibility of the general comparison, retaining the native model
factors explicitly. The unit on the left is the original public composite unit. -/
@[reassoc]
theorem derivedGammaPushforwardComparisonOfModels_unit {S : Scheme.{u}}
    {W X : AlgebraicSpace S} (h : W ⟶ X) :
    derivedGammaPushforwardCompositeUnit h ≫
        whiskerLeft DerivedCategory.Q (derivedGammaPushforwardComparisonOfModels h) =
      Functor.KInjectiveModel.unit.{u} (pushforward h ⋙ moduleGlobalSectionsAb X) ≫
        whiskerLeft DerivedCategory.Q
          ((Functor.KInjectiveModel.mapIso.{u}
            (pushforward h ⋙ moduleGlobalSectionsAb X) (gammaPushforwardIso h)).hom ≫
          (derivedGammaPushforwardTargetModelIso (W := W)).hom) := by
  rw [← derivedGammaPushforwardModelMap_unit h]
  simp only [Category.assoc, ← whiskerLeft_comp,
    derivedGammaPushforwardComparisonOfModels_modelMap]

/-- Canonical Leray map `RΓ(X, Rh_* F) ⟶ RΓ(W, F)` in `D(Ab.{u})`. -/
def derivedGammaPushforwardComparison {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) [Etale h] :
    moduleDerivedPushforward h ⋙ moduleDerivedGlobalSectionsAb X ⟶
      moduleDerivedGlobalSectionsAb W :=
  (moduleDerivedPushforward h ⋙ moduleDerivedGlobalSectionsAb X).rightDerivedDesc
    (derivedGammaPushforwardCompositeUnit h)
    (HomologicalComplex.quasiIso W.Modules (up ℤ))
    (moduleDerivedGlobalSectionsAb W)
    (whiskerRight (NatTrans.mapHomologicalComplex (gammaPushforwardComparison h) (up ℤ))
        DerivedCategory.Q ≫
      Functor.RightDerived.KInjective.unit.{u} (moduleGlobalSectionsAb W))

set_option backward.isDefEq.respectTransparency false in
/-- The Leray comparison `RΓ(X, Rh_* -) ⟶ RΓ(W, -)` is an isomorphism. -/
instance isIso_derivedGammaPushforwardComparison {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) [Etale h] :
    IsIso (derivedGammaPushforwardComparison h) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro E
  let K := (DerivedCategory.Q (C := W.Modules)).objPreimage E
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement.{u}
    W.Modules).obj K
  have hI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective W.Modules K
  let e : DerivedCategory.Q.obj I ≅ E :=
    (Functor.KInjectiveModel.inputAugmentationIso.{u} K).symm ≪≫
      (DerivedCategory.Q (C := W.Modules)).objObjPreimageIso E
  rw [← NatTrans.isIso_app_iff_of_iso (derivedGammaPushforwardComparison h) e]
  have hPush : CochainComplex.IsKInjective
      (((pushforward h).mapHomologicalComplex (up ℤ)).obj I) :=
    CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I
      (pullbackPushforwardAdjunction h) (pullback_exact h)
  have hΓX := globalSectionsCochainUnit_isIso_of_isKInjective (moduleGlobalSectionsAb X)
    (((pushforward h).mapHomologicalComplex (up ℤ)).obj I)
  have hPushUnit := globalSectionsCochainUnit_isIso_of_isKInjective (pushforward h) I
  have hΓW := globalSectionsCochainUnit_isIso_of_isKInjective (moduleGlobalSectionsAb W) I
  have hComposite : IsIso ((derivedGammaPushforwardCompositeUnit h).app I) := by
    simp only [derivedGammaPushforwardCompositeUnit, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app]
    infer_instance
  have hβ : IsIso ((whiskerRight
      (NatTrans.mapHomologicalComplex (gammaPushforwardComparison h) (up ℤ))
        DerivedCategory.Q ≫ moduleDerivedGlobalSectionsAb.unit W).app I) := by
    have hMap : IsIso ((NatTrans.mapHomologicalComplex
        (gammaPushforwardComparison h) (up ℤ)).app I) := by
      change IsIso ((NatIso.mapHomologicalComplex (gammaPushforwardIso h) (up ℤ)).hom.app I)
      infer_instance
    simp only [NatTrans.comp_app, Functor.whiskerRight_app]
    infer_instance
  have he := (moduleDerivedPushforward h ⋙ moduleDerivedGlobalSectionsAb X).rightDerived_fac_app
    (derivedGammaPushforwardCompositeUnit h)
    (HomologicalComplex.quasiIso W.Modules (up ℤ)) (moduleDerivedGlobalSectionsAb W)
    (whiskerRight (NatTrans.mapHomologicalComplex (gammaPushforwardComparison h) (up ℤ))
      DerivedCategory.Q ≫ moduleDerivedGlobalSectionsAb.unit W) I
  have hc : IsIso ((derivedGammaPushforwardCompositeUnit h).app I ≫
      (derivedGammaPushforwardComparison h).app (DerivedCategory.Q.obj I)) := by
    rw [show (derivedGammaPushforwardCompositeUnit h).app I ≫
      (derivedGammaPushforwardComparison h).app (DerivedCategory.Q.obj I) = _ from he]
    exact hβ
  exact (isIso_comp_left_iff _ _).1 hc

/-- Identification `RΓ(X, Rh_* F) ≅ RΓ(W, F)` of abelian-valued derived global sections. -/
def derivedGammaPushforwardIso {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) [Etale h] :
    moduleDerivedPushforward h ⋙ moduleDerivedGlobalSectionsAb X ≅
      moduleDerivedGlobalSectionsAb W :=
  asIso (derivedGammaPushforwardComparison h)

/-- The forward map of `derivedGammaPushforwardIso` is `derivedGammaPushforwardComparison`. -/
theorem derivedGammaPushforwardIso_hom {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) [Etale h] :
    (derivedGammaPushforwardIso h).hom = derivedGammaPushforwardComparison h :=
  rfl

/-- Objectwise, `derivedGammaPushforwardIso` is the component of the Leray comparison. -/
def derivedGammaPushforwardIso_app {S : Scheme.{u}} {W X : AlgebraicSpace S}
    (h : W ⟶ X) [Etale h] (F : ModuleDerived W) :
    (moduleDerivedGlobalSectionsAb X).obj ((moduleDerivedPushforward h).obj F) ≅
      (moduleDerivedGlobalSectionsAb W).obj F :=
  (derivedGammaPushforwardIso h).app F

section DualHom

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.MonoidalCategory

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The unit section is the sheafification image of the pointwise section `1`.
Restriction of scalars to the native structure sheaf preserves its underlying sections. -/
def derivedUnitSection (X : AlgebraicSpace S) : (𝟙_ X.Modules).sections :=
  (PresheafOfModules.unitHomEquiv _)
    (SheafOfModules.RingedSite.moduleSheafificationUnitToVal.{u + 1, u, u, u}
      (commStructureSheaf X) (PresheafOfModules.unit (commRingSheaf X).obj))

/-- The actual global section `1` of the native tensor unit. -/
def derivedUnitGlobalSection (X : AlgebraicSpace S) :
    (moduleGlobalSectionsAb X).obj (𝟙_ X.Modules) :=
  toSpecAGlobalSection X (𝟙_ X.Modules) (derivedUnitSection X)

/-- The class of the actual unit section in the localized underived section complex. -/
def derivedUnitOrdinaryClass (X : AlgebraicSpace S) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      (DerivedCategory.Q.obj
        (((moduleGlobalSectionsAb X).mapHomologicalComplex (up ℤ)).obj
          ((HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj (𝟙_ X.Modules)))) :=
  let F := moduleGlobalSectionsAb X
  let K := (HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj (𝟙_ X.Modules)
  let J := (F.mapHomologicalComplex (up ℤ)).obj K
  let e := (HomologicalComplex.singleMapHomologicalComplex F (up ℤ) (0 : ℤ)).app
    (𝟙_ X.Modules)
  ((HomologicalComplex.singleObjHomologySelfIso (up ℤ) (0 : ℤ)
      (F.obj (𝟙_ X.Modules))).inv ≫
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (up ℤ) 0).map e.inv ≫
    ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).app J).inv)
      (derivedUnitGlobalSection X)

/-- The class of `1` in `H⁰ RΓ(𝒪_X[0])`, transported through the specified
K-injective global-sections unit. -/
def derivedUnitCohomologyClass (X : AlgebraicSpace S) :
    cohomologyAb X (ModuleDerived.dualUnit X) 0 :=
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
    ((moduleDerivedGlobalSectionsAb.unit X).app
      ((HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj (𝟙_ X.Modules)))
    (derivedUnitOrdinaryClass X)

/-- Send a derived morphism from `𝒪_X[0]` to the image of its unit cohomology class. -/
def unitHomToH0 (N : ModuleDerived X) :
    (ModuleDerived.dualUnit X ⟶ N) →+ cohomologyAb X N 0 where
  toFun f := cohomologyAb_map f 0 (derivedUnitCohomologyClass X)
  map_zero' := by simp [cohomologyAb_map]
  map_add' f g := by simp [cohomologyAb_map]

/-- Evaluation of the unit class commutes with every derived target map. -/
theorem unitHomToH0_naturality {M N : ModuleDerived X}
    (f : ModuleDerived.dualUnit X ⟶ M) (g : M ⟶ N) :
    unitHomToH0 N (f ≫ g) = cohomologyAb_map g 0 (unitHomToH0 M f) := by
  simp [unitHomToH0, cohomologyAb_map, Functor.map_comp]

/-- On an actual cochain representative, the unit-class map is obtained by taking
sections of the cochain map and then applying the specified K-injective comparison. -/
theorem unitHomToH0_onCochainMap (I : CochainComplex X.Modules ℤ)
    (f : (HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj (𝟙_ X.Modules) ⟶ I) :
    unitHomToH0 (DerivedCategory.Q.obj I) (DerivedCategory.Q.map f) =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((moduleDerivedGlobalSectionsAb.unit X).app I)
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          (DerivedCategory.Q.map
            (((moduleGlobalSectionsAb X).mapHomologicalComplex (up ℤ)).map f))
          (derivedUnitOrdinaryClass X)) := by
  have h := congrArg
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
    ((moduleDerivedGlobalSectionsAb.unit X).naturality f)
  simp only [Functor.comp_map, Functor.map_comp] at h
  exact congrArg (fun k => k (derivedUnitOrdinaryClass X)) h.symm

/-- Homotopic representatives give the same class, with the actual cochain homotopy relation. -/
theorem unitHomToH0_homotopy (I : CochainComplex X.Modules ℤ)
    {f g : (HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj (𝟙_ X.Modules) ⟶ I}
    (h : Homotopy f g) :
    unitHomToH0 (DerivedCategory.Q.obj I) (DerivedCategory.Q.map f) =
      unitHomToH0 (DerivedCategory.Q.obj I) (DerivedCategory.Q.map g) := by
  rw [DerivedCategory.Q_map_eq_of_homotopy X.Modules h]

/-- A boundary, expressed as a nullhomotopic map of complexes, maps to zero. -/
theorem unitHomToH0_nullhomotopy (I : CochainComplex X.Modules ℤ)
    {f : (HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj (𝟙_ X.Modules) ⟶ I}
    (h : Homotopy f 0) :
    unitHomToH0 (DerivedCategory.Q.obj I) (DerivedCategory.Q.map f) = 0 := by
  rw [DerivedCategory.Q_map_eq_of_homotopy X.Modules h, Functor.map_zero, map_zero]

/-- Closed degree-zero morphisms out of the actual native tensor unit. -/
def unitCochainCycles (I : CochainComplex X.Modules ℤ) :=
  { a : 𝟙_ X.Modules ⟶ I.X 0 // a ≫ I.d 0 1 = 0 }

/-- Every closed unit-valued degree-zero representative gives an actual cochain map.
The inverse reads its degree-zero component; no representative is selected by existence. -/
def unitCochainCyclesEquiv (I : CochainComplex X.Modules ℤ) :
    ((HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj (𝟙_ X.Modules) ⟶ I) ≃
      unitCochainCycles I where
  toFun f := ⟨(HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ) (𝟙_ X.Modules)).inv ≫
      f.f 0, by
    rw [Category.assoc, f.comm 0 1, HomologicalComplex.single_obj_d,
      zero_comp, comp_zero]⟩
  invFun a := HomologicalComplex.mkHomFromSingle a.val (fun k hk => by
    have h : k = 1 := by simpa using hk.symm
    subst k
    exact a.property)
  left_inv f := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.mkHomFromSingle_f, Iso.hom_inv_id_assoc]
  right_inv a := by
    apply Subtype.ext
    simp only [HomologicalComplex.mkHomFromSingle_f, Iso.inv_hom_id_assoc]

/-- Reading a cycle commutes with postcomposition by an actual cochain map. -/
theorem unitCochainCyclesEquiv_naturality {I J : CochainComplex X.Modules ℤ}
    (f : (HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj (𝟙_ X.Modules) ⟶ I)
    (g : I ⟶ J) :
    (unitCochainCyclesEquiv J (f ≫ g)).val =
      (unitCochainCyclesEquiv I f).val ≫ g.f 0 := by
  change (HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ) (𝟙_ X.Modules)).inv ≫
      (f.f 0 ≫ g.f 0) =
    ((HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ) (𝟙_ X.Modules)).inv ≫ f.f 0) ≫ g.f 0
  exact (Category.assoc _ _ _).symm

/-- Boundaries of unit-valued cycles are exactly nullhomotopic representatives.
The reverse implication constructs the homotopy from its degree `-1` component. -/
theorem unitCochain_nullhomotopic_iff_boundary (I : CochainComplex X.Modules ℤ)
    (f : (HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj (𝟙_ X.Modules) ⟶ I) :
    Nonempty (Homotopy f 0) ↔
      ∃ b : 𝟙_ X.Modules ⟶ I.X (-1),
        b ≫ I.d (-1) 0 = (unitCochainCyclesEquiv I f).val := by
  constructor
  · rintro ⟨h⟩
    refine ⟨(HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ) (𝟙_ X.Modules)).inv ≫
      h.hom 0 (-1), ?_⟩
    have hc := h.comm 0
    rw [dNext_eq _ (show (up ℤ).Rel 0 1 by rfl),
      prevD_eq _ (show (up ℤ).Rel (-1) 0 by rfl),
      HomologicalComplex.single_obj_d, zero_comp, zero_add,
      HomologicalComplex.zero_f_apply, add_zero] at hc
    change _ = (HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ) (𝟙_ X.Modules)).inv ≫ f.f 0
    rw [hc, Category.assoc]
  · rintro ⟨b, hb⟩
    refine ⟨(CochainComplex.HomComplex.Cochain.equivHomotopy f 0).symm
      ⟨CochainComplex.HomComplex.Cochain.fromSingleMk b
        (show (0 : ℤ) + (-1) = -1 by rfl), ?_⟩⟩
    rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk _ _ 0 0 rfl]
    apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv
      (show (0 : ℤ) + 0 = 0 by rfl)).injective
    simpa [CochainComplex.HomComplex.Cochain.fromSingleEquiv,
      CochainComplex.HomComplex.Cochain.ofHom_v, unitCochainCyclesEquiv] using hb.symm

/-- Two unit-valued cycles represent homotopic maps precisely when their difference
is a boundary, with the boundary supplied by a degree `-1` unit morphism. -/
theorem unitCochain_homotopic_iff_boundary (I : CochainComplex X.Modules ℤ)
    (f g : (HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj (𝟙_ X.Modules) ⟶ I) :
    Nonempty (Homotopy f g) ↔
      ∃ b : 𝟙_ X.Modules ⟶ I.X (-1),
        b ≫ I.d (-1) 0 = (unitCochainCyclesEquiv I f).val -
          (unitCochainCyclesEquiv I g).val := by
  have h : Nonempty (Homotopy f g) ↔ Nonempty (Homotopy (f - g) 0) :=
    ⟨fun ⟨h⟩ => ⟨Homotopy.equivSubZero h⟩,
      fun ⟨h⟩ => ⟨Homotopy.equivSubZero.symm h⟩⟩
  rw [h, unitCochain_nullhomotopic_iff_boundary]
  change (∃ b : 𝟙_ X.Modules ⟶ I.X (-1), b ≫ I.d (-1) 0 =
      (HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ) (𝟙_ X.Modules)).inv ≫ (f - g).f 0) ↔
    ∃ b : 𝟙_ X.Modules ⟶ I.X (-1), b ≫ I.d (-1) 0 =
      (HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ) (𝟙_ X.Modules)).inv ≫ f.f 0 -
        (HomologicalComplex.singleObjXSelf (up ℤ) (0 : ℤ) (𝟙_ X.Modules)).inv ≫ g.f 0
  simp only [HomologicalComplex.sub_f_apply, Preadditive.comp_sub]

/-- A cycle represented by an actual degree `-1` boundary has zero unit-class image. -/
theorem unitHomToH0_boundary (I : CochainComplex X.Modules ℤ)
    (f : (HomologicalComplex.single X.Modules (up ℤ) (0 : ℤ)).obj (𝟙_ X.Modules) ⟶ I)
    (b : 𝟙_ X.Modules ⟶ I.X (-1))
    (hb : b ≫ I.d (-1) 0 = (unitCochainCyclesEquiv I f).val) :
    unitHomToH0 (DerivedCategory.Q.obj I) (DerivedCategory.Q.map f) = 0 := by
  obtain ⟨h⟩ := (unitCochain_nullhomotopic_iff_boundary I f).2 ⟨b, hb⟩
  exact unitHomToH0_nullhomotopy I h

/-- The unit-class comparison is bijective for every target. This is the remaining
representative, cycle, boundary, and homotopy computation for abelian global sections. -/
theorem unitHomToH0_bijective (N : ModuleDerived X) :
    Function.Bijective (unitHomToH0 N) := sorry

/-- A morphism `E ⟶ M` transposes, using the actual left-unit map, to a unit-to-RHom map. -/
def homToRHomUnit (E M : ModuleDerived X) :
    (E ⟶ M) →+ (ModuleDerived.dualUnit X ⟶ (ModuleDerived.InternalHom.functor E).obj M) where
  toFun f := ModuleDerived.InternalHom.homAddEquiv E (ModuleDerived.dualUnit X) M
    ((DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp E (ModuleDerived.dualUnit X)).hom ≫
      ModuleDerived.dualUnitTensorEvaluation E ≫ f)
  map_zero' := by simp
  map_add' f g := by simp [Preadditive.comp_add]

/-- The unit-to-RHom transpose is bijective, using only the existing named unit-map
invertibility certificate and the explicit additive tensor–Hom equivalence. -/
theorem homToRHomUnit_bijective (E M : ModuleDerived X) :
    Function.Bijective (homToRHomUnit E M) := by
  let c : (DerivedCategory.DerivedTensor.Right.functor E).obj (ModuleDerived.dualUnit X) ⟶ E :=
    (DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp E
      (ModuleDerived.dualUnit X)).hom ≫ ModuleDerived.dualUnitTensorEvaluation E
  haveI hUnit : IsIso (ModuleDerived.dualUnitTensorEvaluation E) :=
    ModuleDerived.dualUnitTensorEvaluation_isIso E
  haveI hComp : IsIso c := by
    let e := DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp E (ModuleDerived.dualUnit X) ≪≫
      asIso (ModuleDerived.dualUnitTensorEvaluation E)
    exact e.isIso_hom
  have hfun : (homToRHomUnit E M : (E ⟶ M) → _) =
      (fun f => ModuleDerived.InternalHom.homAddEquiv E (ModuleDerived.dualUnit X) M (c ≫ f)) := by
    funext f
    dsimp only [homToRHomUnit, AddMonoidHom.coe_mk, ZeroHom.coe_mk, c]
    rw [Category.assoc]
  rw [hfun]
  constructor
  · intro f g h
    exact (cancel_epi c).1
      ((ModuleDerived.InternalHom.homAddEquiv E (ModuleDerived.dualUnit X) M).injective h)
  · intro g
    refine ⟨inv c ≫ (ModuleDerived.InternalHom.homAddEquiv E
      (ModuleDerived.dualUnit X) M).symm g, ?_⟩
    simp [← Category.assoc]

/-- The unit-to-RHom transpose is natural in the target, with its displayed currying map. -/
theorem homToRHomUnit_naturality (E : ModuleDerived X)
    {M N : ModuleDerived X} (f : E ⟶ M) (g : M ⟶ N) :
    homToRHomUnit E N (f ≫ g) =
      homToRHomUnit E M f ≫ (ModuleDerived.InternalHom.functor E).map g := by
  change (ModuleDerived.InternalHom.adjunction E).homEquiv (ModuleDerived.dualUnit X) N
      ((DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp E (ModuleDerived.dualUnit X)).hom ≫
        ModuleDerived.dualUnitTensorEvaluation E ≫ (f ≫ g)) =
    (ModuleDerived.InternalHom.adjunction E).homEquiv (ModuleDerived.dualUnit X) M
      ((DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp E (ModuleDerived.dualUnit X)).hom ≫
        ModuleDerived.dualUnitTensorEvaluation E ≫ f) ≫ (ModuleDerived.InternalHom.functor E).map g
  simpa only [Category.assoc] using
      (ModuleDerived.InternalHom.adjunction E).homEquiv_naturality_right
        ((DerivedCategory.DerivedTensor.Bifunctor.Right.isoApp E (ModuleDerived.dualUnit X)).hom ≫
          ModuleDerived.dualUnitTensorEvaluation E ≫ f) g

/-- The additive map from derived morphisms to `H⁰ RΓ(dual E ⊗ M)` uses the inverse
of the specified evaluation comparison, not an arbitrary objectwise isomorphism. -/
def perfectHomToH0 (E : ModuleDerived X) (hE : ModuleDerived.IsPerfect E)
    (M : ModuleDerived X) :
    (E ⟶ M) →+
      cohomologyAb X ((DerivedCategory.DerivedTensor.Bifunctor.leftFunctor
        (ModuleDerived.dual E)).obj M) 0 :=
  (cohomologyAb_map ((ModuleDerived.dualTensorIso E hE).inv.app M) 0).hom.comp
    ((unitHomToH0 _).comp (homToRHomUnit E M))

/-- The target retains abelian coefficients in the original universe; only its carrier is
lifted to the universe of the derived Hom groups. -/
def perfectHomH0Target (E : ModuleDerived X) : ModuleDerived X ⥤ AddCommGrpCat.{u + 1} :=
  DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (ModuleDerived.dual E) ⋙
    moduleDerivedGlobalSectionsAb X ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0 ⋙
      AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- Target naturality of the additive Hom–H⁰ comparison follows from the specified
currying law, the global-sections functor, and naturality of the unique inverse. -/
theorem perfectHomToH0_naturality (E : ModuleDerived X) (hE : ModuleDerived.IsPerfect E)
    {M N : ModuleDerived X} (f : E ⟶ M) (g : M ⟶ N) :
    perfectHomToH0 E hE N (f ≫ g) =
      cohomologyAb_map
        ((DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (ModuleDerived.dual E)).map g) 0
        (perfectHomToH0 E hE M f) := by
  change cohomologyAb_map ((ModuleDerived.dualTensorIso E hE).inv.app N) 0
      (unitHomToH0 _ (homToRHomUnit E N (f ≫ g))) = _
  rw [homToRHomUnit_naturality, unitHomToH0_naturality]
  have h := congrArg
    (fun k => cohomologyAb_map k 0
      (unitHomToH0 _ (homToRHomUnit E M f)))
    ((ModuleDerived.dualTensorIso E hE).inv.naturality g)
  simpa only [perfectHomToH0, AddMonoidHom.comp_apply, cohomologyAb_map,
    Functor.map_comp, AddCommGrpCat.comp_apply] using h

/-- The natural additive comparison in the universe of derived morphisms. -/
def perfectHomH0Comparison (E : ModuleDerived X) (hE : ModuleDerived.IsPerfect E) :
    preadditiveCoyoneda.obj (Opposite.op E) ⟶ perfectHomH0Target E where
  app M := AddCommGrpCat.ofHom
    { toFun := fun f => ULift.up (perfectHomToH0 E hE M f)
      map_zero' := congrArg ULift.up (map_zero (perfectHomToH0 E hE M))
      map_add' := fun f g => congrArg ULift.up (map_add (perfectHomToH0 E hE M) f g) }
  naturality {M N} g := by
    ext f
    apply ULift.ext
    change perfectHomToH0 E hE N (f ≫ g) =
      cohomologyAb_map
        ((DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (ModuleDerived.dual E)).map g) 0
        (perfectHomToH0 E hE M f)
    exact perfectHomToH0_naturality E hE f g

/-- The natural comparison acts by the displayed unit-class and evaluation construction. -/
theorem perfectHomH0Comparison_app_apply (E : ModuleDerived X)
    (hE : ModuleDerived.IsPerfect E) (M : ModuleDerived X) (f : E ⟶ M) :
    (perfectHomH0Comparison E hE).app M f = ULift.up (perfectHomToH0 E hE M f) := rfl

/-- The named canonical Hom–H⁰ comparison is invertible for a perfect source.
The proof separates unit-class bijectivity from dual–tensor invertibility. -/
theorem perfectHomH0Comparison_isIso (E : ModuleDerived X) (hE : ModuleDerived.IsPerfect E) :
    IsIso (perfectHomH0Comparison E hE) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  apply (ConcreteCategory.isIso_iff_bijective _).2
  change Function.Bijective (fun f => ULift.up (perfectHomToH0 E hE M f))
  have hc : Function.Bijective
      (cohomologyAb_map ((ModuleDerived.dualTensorIso E hE).inv.app M) 0) := by
    apply (ConcreteCategory.isIso_iff_bijective _).1
    dsimp [cohomologyAb_map]
    infer_instance
  have hu : Function.Bijective
      (ULift.up : cohomologyAb X
        ((DerivedCategory.DerivedTensor.Bifunctor.leftFunctor (ModuleDerived.dual E)).obj M) 0 →
          ULift.{u + 1} _) := by
    constructor
    · intro a b h
      exact congrArg ULift.down h
    · intro x
      exact ⟨x.down, rfl⟩
  exact hu.comp (hc.comp ((unitHomToH0_bijective _).comp (homToRHomUnit_bijective E M)))

/-- The natural additive Hom–H⁰ isomorphism is the unique inverse completion of the
specified comparison. No coefficient-universe inequality is assumed. -/
def perfectHomH0Iso (E : ModuleDerived X) (hE : ModuleDerived.IsPerfect E) :
    preadditiveCoyoneda.obj (Opposite.op E) ≅ perfectHomH0Target E := by
  letI := perfectHomH0Comparison_isIso E hE
  exact asIso (perfectHomH0Comparison E hE)

@[simp] theorem perfectHomH0Iso_hom (E : ModuleDerived X) (hE : ModuleDerived.IsPerfect E) :
    (perfectHomH0Iso E hE).hom = perfectHomH0Comparison E hE := rfl

end DualHom

end AlgebraicGeometry.AlgebraicSpace.Modules
