module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FirstChern
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CupProduct
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.UnderlyingComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Existence
public import ReasLib.Algebra.Homology.Embedding.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.LogarithmicForms

variable {X S : Scheme.{u}}

/-- Additive hypercohomology of the relative de Rham complex. -/
abbrev additiveCohomology (f : X ⟶ S) (degree : ℤ) : AddCommGrpCat.{u} :=
  Functor.RightDerived.Homotopy.cochainCohomology
    (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    ((additiveComplex f).extend embeddingUpNat) degree

/-- Logarithmic one-forms concentrated in degree one, extended to integer degrees. -/
abbrev singleLogarithmicComplex (f : X ⟶ S) :=
  ((HomologicalComplex.single _ (up ℕ) 1).obj
    (logarithmicForms f 1 : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})).extend
      embeddingUpNat

/-- The shifted single of logarithmic one-forms realizes the target of a first Ext class. -/
def singleLogarithmicShiftIso (f : X ⟶ S) :
    ((DerivedCategory.singleFunctor
      (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).obj
        (logarithmicForms f 1))⟦(1 : ℤ)⟧ ≅
      (DerivedCategory.Q.obj (singleLogarithmicComplex f))⟦(2 : ℤ)⟧ :=
  (shiftFunctor _ (1 : ℤ)).mapIso
      (((DerivedCategory.singleFunctors
        (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})).shiftIso 1 0 1 rfl).app
          (logarithmicForms f 1)).symm ≪≫
    ((shiftFunctorAdd _ (1 : ℤ) (1 : ℤ)).app _).symm ≪≫
      (shiftFunctor _ (2 : ℤ)).mapIso
        (DerivedCategory.Q.mapIso
          (HomologicalComplex.extendSingleIso embeddingUpNat
            (logarithmicForms f 1 : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
            1 (1 : ℤ) rfl).symm)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The shifted logarithmic inclusion is the actual extended cochain inclusion, with the
canonical shift-composition comparison. -/
theorem singleLogarithmicShiftIso_hom_comp (f : X ⟶ S) :
    (LogarithmicForms.singleLogarithmicShiftIso f).hom ≫
        (DerivedCategory.Q.map
          (HomologicalComplex.extendMap (LogarithmicForms.toDeRham f 1) embeddingUpNat))⟦(2 : ℤ)⟧' =
      (FirstChern.logarithmicInclusion f)⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' _ (1 : ℤ) 1 2 (by decide)).inv.app
          (ClassRepresentative.additiveObject f) := by
  let A := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let L : A := logarithmicForms f 1
  let e := HomologicalComplex.extendSingleIso embeddingUpNat L (1 : ℕ) (1 : ℤ) rfl
  let g := DerivedCategory.Q.map e.inv ≫ DerivedCategory.Q.map
    (HomologicalComplex.extendMap (LogarithmicForms.toDeRham f 1) embeddingUpNat)
  let a := ((DerivedCategory.singleFunctors A).shiftIso 1 0 1 rfl).inv.app L
  have h : (g⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd (DerivedCategory A) (1 : ℤ) 1).inv.app _ =
      (shiftFunctorAdd (DerivedCategory A) (1 : ℤ) 1).inv.app _ ≫ g⟦(2 : ℤ)⟧' :=
    (shiftFunctorAdd (DerivedCategory A) (1 : ℤ) 1).inv.naturality g
  dsimp only [LogarithmicForms.singleLogarithmicShiftIso, FirstChern.logarithmicInclusion,
    DerivedCategory.singleFunctorIsoCompQ]
  erw [Category.id_comp]
  erw [(shiftFunctor (DerivedCategory A) (1 : ℤ)).map_comp a (g⟦(1 : ℤ)⟧')]
  erw [(shiftFunctor (DerivedCategory A) (1 : ℤ)).map_comp
    (DerivedCategory.Q.map e.inv)
    (DerivedCategory.Q.map
      (HomologicalComplex.extendMap (LogarithmicForms.toDeRham f 1) embeddingUpNat))]
  erw [(shiftFunctor (DerivedCategory A) (1 : ℤ)).map_comp
    ((DerivedCategory.Q.map e.inv)⟦(1 : ℤ)⟧')
    ((DerivedCategory.Q.map
      (HomologicalComplex.extendMap (LogarithmicForms.toDeRham f 1) embeddingUpNat))⟦(1 : ℤ)⟧')]
  repeat' erw [Category.assoc]
  simpa [LogarithmicForms.singleLogarithmicShiftIso, FirstChern.logarithmicInclusion,
    DerivedCategory.singleFunctorIsoCompQ, shiftFunctorAdd', Functor.map_comp,
    Category.assoc, a, g, e, L, A] using
    congrArg (fun k ↦ a⟦(1 : ℤ)⟧' ≫ k) h.symm

/-- The distinguished degree-zero derived section of the constant integer sheaf. -/
abbrev integerDerivedSection (X : Scheme.{u}) :=
  Sheaf.integerDerivedSection (Opens.grothendieckTopology X)

/-- The Ext realization of first logarithmic cohomology in degree-two hypercohomology. -/
def singleCohomologyComparison (f : X ⟶ S) :
    AddCommGrpCat.of (H f 1 1) ⟶
      Functor.RightDerived.Homotopy.cochainCohomology
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
        (singleLogarithmicComplex f) 2 :=
  AddCommGrpCat.ofHom
    ((Sheaf.derivedIntegerEvaluation (Opens.grothendieckTopology X)
        (DerivedCategory.Q.obj (singleLogarithmicComplex f)) 2).comp
      ((Preadditive.rightComp _ (singleLogarithmicShiftIso f).hom).comp
        Abelian.Ext.homAddEquiv.toAddMonoidHom))

/-- First logarithmic sheaf cohomology agrees with the degree-two hypercohomology of its
single complex through the additive, pointwise-derived global-sections construction. -/
theorem singleCohomologyComparison_isIso (f : X ⟶ S) :
    IsIso (singleCohomologyComparison f) := sorry

-- Local instance justification (defeq pin): the comparison is built in the coefficient-module derived-category presentation used by de Rham cohomology.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory
  SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory

-- Local instance justification (defeq pin): the module-valued and additive global-sections models use their named canonical additive and total-derived structures.
attribute [local instance] RingedSite.Hom.moduleGlobalSectionsFunctor_additive
  RingedSite.Hom.moduleGlobalSectionsAdditiveFunctor_additive
  RingedSite.Hom.moduleGlobalSectionsToDerived_hasRightDerivedFunctor
  RingedSite.Hom.moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor
  derivedGlobalSections_additive derivedGlobalSections_hasPointwiseRightDerived

/-- The coefficient-forgetting homotopy comparison, at the de Rham coefficient site. -/
abbrev moduleSectionsForgetIso (f : X ⟶ S) :=
  ModuleSections.globalModuleForgetIso.{u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)

/-- The coefficient-forgetting derived comparison, at the de Rham coefficient site. -/
abbrev moduleSectionsForgetComparison (f : X ⟶ S) :=
  ModuleSections.globalModuleForgetComparison.{u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)

/-- The coefficient-forgetting bridge for any coefficient-module cochain complex.
This is the generic form of `moduleSectionsForgetComparison`; the complex and the
cohomological degree are intentionally explicit so the same construction applies to
the full de Rham complex, brutal stages, and single complexes. -/
abbrev moduleSectionsForgetComparisonOn (f : X ⟶ S)
    (K : CochainComplex
      (RingedSite.ModuleCat.{u}
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) ℤ)
    (degree : ℤ) :=
  ModuleSections.globalComplexForgetComparison.{u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) K degree

/-- Hypercohomology of the actual underlying additive complex maps to the
underlying group of coefficient-module hypercohomology. -/
abbrev forgetCohomologyComparisonOn (f : X ⟶ S)
    (K : CochainComplex
      (RingedSite.ModuleCat.{u}
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) ℤ)
    (degree : ℤ) :=
  ModuleSections.globalUnderlyingComplexForgetComparison.{u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) K degree

/-- The module-valued comparison is invertible for any coefficient-module complex. -/
theorem moduleSectionsForgetComparisonOn_isIso (f : X ⟶ S)
    (K : CochainComplex
      (RingedSite.ModuleCat.{u}
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) ℤ)
    (degree : ℤ) : IsIso (moduleSectionsForgetComparisonOn f K degree) := by
  exact ModuleSections.globalComplexForgetComparison_isIso _ K degree

/-- The additive-sheaf comparison is invertible for any coefficient-module complex. -/
theorem forgetCohomologyComparisonOn_isIso (f : X ⟶ S)
    (K : CochainComplex
      (RingedSite.ModuleCat.{u}
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) ℤ)
    (degree : ℤ) : IsIso (forgetCohomologyComparisonOn f K degree) := by
  exact ModuleSections.globalUnderlyingComplexForgetComparison_isIso _ K degree

/-- The coefficient-forgetting comparison commutes with every coefficient-module
cochain morphism. -/
theorem moduleSectionsForgetComparisonOn_naturality (f : X ⟶ S)
    {K L : CochainComplex
      (RingedSite.ModuleCat.{u}
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) ℤ}
    (g : K ⟶ L) (degree : ℤ) :
    Functor.RightDerived.Homotopy.cochainCohomologyMap
          (moduleGlobalSectionsAdditiveFunctor.{u}
            (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) g degree ≫
        moduleSectionsForgetComparisonOn f L degree =
      moduleSectionsForgetComparisonOn f K degree ≫
        (forget₂ (ModuleCat.{u} (RingedSite.Hom.globalSectionsRing
          (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))) AddCommGrpCat.{u}).map
          (@Functor.RightDerived.Homotopy.cochainCohomologyMap
          (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) inferInstance inferInstance
            (moduleCat_hasDerivedCategory.{u, u, u, u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
          (ModuleCat.{u} (RingedSite.Hom.globalSectionsRing (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))) inferInstance inferInstance
            (ModuleCat.hasDerivedCategory (RingedSite.Hom.globalSectionsRing (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)))
          (moduleGlobalSectionsFunctor.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
          (moduleGlobalSectionsFunctor_additive.{u, u, u, u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
          (moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor.{u, u, u, u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
          K L g degree) := by
  exact ModuleSections.globalComplexForgetComparison_naturality _ g degree

/-- The additive-sheaf comparison commutes with every coefficient-module cochain
morphism, so it applies in particular to brutal-stage inclusions. -/
theorem forgetCohomologyComparisonOn_naturality (f : X ⟶ S)
    {K L : CochainComplex
      (RingedSite.ModuleCat.{u}
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) ℤ}
    (g : K ⟶ L) (degree : ℤ) :
    Functor.RightDerived.Homotopy.cochainCohomologyMap
          (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (((underlyingAbelianSheafFunctor.{u}
            (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).mapHomologicalComplex
              (up ℤ)).map g) degree ≫
        forgetCohomologyComparisonOn f L degree =
      forgetCohomologyComparisonOn f K degree ≫
        (forget₂ (ModuleCat.{u} (RingedSite.Hom.globalSectionsRing
          (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))) AddCommGrpCat.{u}).map
          (@Functor.RightDerived.Homotopy.cochainCohomologyMap
          (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) inferInstance inferInstance
            (moduleCat_hasDerivedCategory.{u, u, u, u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
          (ModuleCat.{u} (RingedSite.Hom.globalSectionsRing (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))) inferInstance inferInstance
            (ModuleCat.hasDerivedCategory (RingedSite.Hom.globalSectionsRing (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)))
          (moduleGlobalSectionsFunctor.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
          (moduleGlobalSectionsFunctor_additive.{u, u, u, u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
          (moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor.{u, u, u, u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
          K L g degree) := by
  exact ModuleSections.globalUnderlyingComplexForgetComparison_naturality _ g degree

/-- The coefficient-module complex extended to integer degrees. -/
abbrev coefficientComplex (f : X ⟶ S) :=
  (RingedSpace.DeRham.complex f.toLRSHom.toShHom).extend embeddingUpNat

/-- The actual Hodge truncation, retaining the coefficient-module structure. -/
abbrev truncatedComplex (f : X ⟶ S) (p : ℤ) :=
  CochainComplex.Brutal.Stage.obj (coefficientComplex f) p

/-- Forget coefficients termwise, without changing the complex or its differential. -/
abbrev underlyingComplexOn (f : X ⟶ S)
    (K : CochainComplex (RingedSite.ModuleCat.{u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)) ℤ) :=
  ((underlyingAbelianSheafFunctor.{u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).mapHomologicalComplex (up ℤ)).obj K

/-- Inclusion of logarithmic one-forms into the active term of the actual truncation. -/
def logarithmicTruncatedTerm (f : X ⟶ S) :
    (logarithmicForms f 1 : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ⟶
      (underlyingComplexOn f (truncatedComplex f 1)).X 1 :=
  (logarithmicForms f 1).arrow ≫
    (underlyingAbelianSheafFunctor.{u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).map
        ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).extendXIso
          embeddingUpNat (i := 1) rfl).inv ≫
    (underlyingAbelianSheafFunctor.{u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).map
        (CochainComplex.Brutal.Stage.xIso (coefficientComplex f) 1 1 le_rfl).inv

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Closed logarithmic forms remain closed in the brutal truncation. -/
theorem logarithmicTruncatedTerm_closed (f : X ⟶ S) (k : ℤ)
    (h : (up ℤ).Rel 1 k) :
    logarithmicTruncatedTerm f ≫ (underlyingComplexOn f (truncatedComplex f 1)).d 1 k = 0 := by
  have hk : k = 2 := by
    change (1 : ℤ) + 1 = k at h
    omega
  subst k
  let F := underlyingAbelianSheafFunctor.{u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)
  let K := RingedSpace.DeRham.complex f.toLRSHom.toShHom
  let e := K.extendXIso embeddingUpNat (i := 1) rfl
  let t₁ := CochainComplex.Brutal.Stage.xIso (coefficientComplex f) 1 1 le_rfl
  let t₂ := CochainComplex.Brutal.Stage.xIso (coefficientComplex f) 1 2 (by decide)
  have hc : (logarithmicForms f 1).arrow ≫ F.map e.inv ≫
      F.map ((coefficientComplex f).d 1 2) = 0 := by
    erw [HomologicalComplex.extend_d_eq K embeddingUpNat (i := 1) (j := 2) rfl rfl]
    simp only [Functor.map_comp, Category.assoc]
    rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans
      (by rw [show (logarithmicForms f 1).arrow ≫ F.map (K.d 1 2) = 0 from
        closed f 1 2 (by decide), zero_comp])
  apply (cancel_mono (F.map t₂.hom)).mp
  change ((logarithmicForms f 1).arrow ≫ F.map e.inv ≫ F.map t₁.inv) ≫
    F.map ((truncatedComplex f 1).d 1 2) ≫ F.map t₂.hom = _
  simpa only [Functor.map_comp, Category.assoc, zero_comp] using
    (congrArg (fun g ↦ (logarithmicForms f 1).arrow ≫ F.map e.inv ≫ F.map g)
      (CochainComplex.Brutal.Stage.d_via_xIso (coefficientComplex f) 1
        le_rfl (by decide) (by decide))).trans hc

/-- The logarithmic single complex maps explicitly into the actual coefficient truncation
with coefficients forgotten. -/
def toTruncatedComplex (f : X ⟶ S) :
    singleLogarithmicComplex f ⟶ underlyingComplexOn f (truncatedComplex f 1) :=
  (HomologicalComplex.extendSingleIso embeddingUpNat
    (logarithmicForms f 1 : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    1 (1 : ℤ) rfl).hom ≫
  HomologicalComplex.mkHomFromSingle (logarithmicTruncatedTerm f)
    (logarithmicTruncatedTerm_closed f)

/-- The explicit map `O_Xˣ[-1] → σ≥1 Ω`: apply `dlog` in degree one and then the
closed logarithmic inclusion. The source is the integer single complex in degree one. -/
def unitsDlogToTruncated (f : X ⟶ S) :
    (CochainComplex.singleFunctor _ (1 : ℤ)).obj (Sheaf.unitsAddSheaf X.sheaf) ⟶
      underlyingComplexOn f (truncatedComplex f 1) :=
  (CochainComplex.singleFunctor _ (1 : ℤ)).map (dlog f) ≫
    (HomologicalComplex.extendSingleIso embeddingUpNat
      (logarithmicForms f 1 : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      1 (1 : ℤ) rfl).inv ≫ toTruncatedComplex f

/-- The degree translation `H¹(O_Xˣ) → H²(O_Xˣ[-1])` uses the canonical
single-object and composition-of-shifts isomorphisms. -/
def unitsSingleShiftIso (X : Scheme.{u}) :
    ((DerivedCategory.singleFunctor
      (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).obj
        (Sheaf.unitsAddSheaf X.sheaf))⟦(1 : ℤ)⟧ ≅
      (DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor _ (1 : ℤ)).obj
          (Sheaf.unitsAddSheaf X.sheaf)))⟦(2 : ℤ)⟧ :=
  (shiftFunctor _ (1 : ℤ)).mapIso
    (((DerivedCategory.singleFunctors
      (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})).shiftIso
        1 0 1 rfl).app (Sheaf.unitsAddSheaf X.sheaf)).symm ≪≫
    ((shiftFunctorAdd _ (1 : ℤ) (1 : ℤ)).app _).symm

/-- The canonical degree-two hypercohomology realization of first units cohomology. -/
def unitsSingleCohomologyComparison (X : Scheme.{u}) :=
  AddCommGrpCat.ofHom
    ((Sheaf.derivedIntegerEvaluation (Opens.grothendieckTopology X)
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ (1 : ℤ)).obj
        (Sheaf.unitsAddSheaf X.sheaf))) 2).comp
      ((Preadditive.rightComp _ (unitsSingleShiftIso X).hom).comp
        Abelian.Ext.homAddEquiv.toAddMonoidHom))

/-- Apply the actual `O_Xˣ[-1] → σ≥1 Ω` cochain map to units cohomology and then
use the arbitrary-complex bridge. -/
def unitsToTruncatedCohomology (f : X ⟶ S) :=
  unitsSingleCohomologyComparison X ≫
    Functor.RightDerived.Homotopy.cochainCohomologyMap
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      (unitsDlogToTruncated f) 2 ≫
    forgetCohomologyComparisonOn f (truncatedComplex f 1) 2

/-- Realization in the actual truncated hypercohomology, using the arbitrary-complex bridge. -/
def canonicalToTruncatedCohomology (f : X ⟶ S) :=
  singleCohomologyComparison f ≫
    Functor.RightDerived.Homotopy.cochainCohomologyMap
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      (toTruncatedComplex f) 2 ≫
    forgetCohomologyComparisonOn f (truncatedComplex f 1) 2

/-- Projection of a brutal truncation to its first term has zero incoming differential. -/
theorem truncatedProjection_closed (f : X ⟶ S) (a : ℕ) (i : ℤ)
    (h : (up ℤ).Rel i (a : ℤ)) :
    (truncatedComplex f a).d i a ≫
      ((CochainComplex.Brutal.Stage.xIso (coefficientComplex f) a a le_rfl).hom ≫
        ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).extendXIso
          embeddingUpNat (i := a) rfl).hom) = 0 := by
  apply (CochainComplex.Brutal.Stage.isZero_X (coefficientComplex f) a i ?_).eq_of_src
  change i + 1 = (a : ℤ) at h
  omega

/-- The canonical cochain projection `σ≥a Ω → Ωᵃ[-a]`, with its active component
identified by the stage and extension isomorphisms. This includes `a = 0`. -/
def truncatedProjection (f : X ⟶ S) (a : ℕ) :
    truncatedComplex f a ⟶
      (CochainComplex.singleFunctor _ (a : ℤ)).obj
        ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).X a) :=
  HomologicalComplex.mkHomToSingle
    ((CochainComplex.Brutal.Stage.xIso (coefficientComplex f) a a le_rfl).hom ≫
      ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).extendXIso
        embeddingUpNat (i := a) rfl).hom)
    (truncatedProjection_closed f a)

/-- The active component of the projection is the identity on the relative form,
through the canonical stage, extension and single-term identifications. -/
@[simp]
theorem truncatedProjection_f (f : X ⟶ S) (a : ℕ) :
    (truncatedProjection f a).f a =
      ((CochainComplex.Brutal.Stage.xIso (coefficientComplex f) a a le_rfl).hom ≫
        ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).extendXIso
          embeddingUpNat (i := a) rfl).hom) ≫
      (HomologicalComplex.singleObjXSelf (up ℤ) (a : ℤ)
        ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).X a)).inv :=
  HomologicalComplex.mkHomToSingle_f _ _

/-- Explicit degree translation for additive sheaf hypercohomology of a single complex.
Both directions are supplied by canonical shift isomorphisms. -/
def additiveSingleShiftCohomologyIso (f : X ⟶ S)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (p q : ℤ) :
    Functor.RightDerived.Homotopy.cochainCohomology
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      ((CochainComplex.singleFunctor _ (0 : ℤ)).obj F) q ≅
    Functor.RightDerived.Homotopy.cochainCohomology
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      ((CochainComplex.singleFunctor _ p).obj F) (p + q) :=
  let A := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let R := Functor.RightDerived.Homotopy.functor
    (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).mapIso
    (R.mapIso (((DerivedCategory.singleFunctors A).shiftIso p 0 p (add_zero p)).symm.app F)) ≪≫
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} q).mapIso
    ((R.commShiftIso p).app ((DerivedCategory.singleFunctor A p).obj F)) ≪≫
  ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).shiftIso p q (p + q) rfl).app
    (R.obj ((DerivedCategory.singleFunctor A p).obj F))

/-- The additive-to-coefficient comparison used by representative recovery. -/
abbrev forgetCohomologyComparison (f : X ⟶ S) (degree : ℤ) :=
  ClassRepresentative.forgetCohomologyComparison f degree

/-- The existing full de Rham comparison is the arbitrary-complex bridge after
the canonical change-of-coefficients/extension-by-zero comparison. -/
theorem forgetCohomologyComparison_eq (f : X ⟶ S) (degree : ℤ) :
    forgetCohomologyComparison f degree =
      Functor.RightDerived.Homotopy.cochainCohomologyMap
          (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          (embeddingUpNat.mapAppIso
            (underlyingAbelianSheafFunctor.{u}
              (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
            (RingedSpace.DeRham.complex f.toLRSHom.toShHom)).inv degree ≫
        forgetCohomologyComparisonOn f
          ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).extend embeddingUpNat) degree := by
  unfold forgetCohomologyComparisonOn
  rw [ModuleSections.globalUnderlyingComplexForgetComparison_def]
  let site := RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom
  let K := (RingedSpace.DeRham.complex f.toLRSHom.toShHom).extend embeddingUpNat
  let F := underlyingAbelianSheafFunctor.{u} site
  let R := Functor.RightDerived.Homotopy.functor
    (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  let H := DerivedCategory.homologyFunctor AddCommGrpCat.{u} degree
  let a := DerivedCategory.Q.map
    (embeddingUpNat.mapAppIso F (RingedSpace.DeRham.complex f.toLRSHom.toShHom)).inv
  let b := F.mapDerivedCategoryFactors.inv.app K
  let c := (ModuleSections.globalAppIso.{u} site (DerivedCategory.Q.obj K)).inv
  let d := (ModuleSections.globalModuleForgetComparison.{u} site).app (DerivedCategory.Q.obj K)
  let e := (Functor.MapDerivedCategory.homologyIso
    (forget₂ (ModuleCat.{u} (coefficientRing f)) AddCommGrpCat.{u})
    ((moduleDerivedGlobalSections.{u} site).obj (DerivedCategory.Q.obj K)) degree).hom
  change H.map (R.map (a ≫ b) ≫ c ≫ d) ≫ e =
    H.map (R.map a) ≫ (H.map (R.map b ≫ c ≫ d) ≫ e)
  rw [R.map_comp]
  simp only [Functor.map_comp, Category.assoc]

/-- Forgetting the coefficient-module structure does not change de Rham hypercohomology. -/
theorem forgetCohomologyComparison_isIso (f : X ⟶ S) (degree : ℤ) :
    IsIso (forgetCohomologyComparison f degree) := by
  rw [forgetCohomologyComparison_eq]
  refine IsIso.comp_isIso' ?_ (forgetCohomologyComparisonOn_isIso f
    ((RingedSpace.DeRham.complex f.toLRSHom.toShHom).extend embeddingUpNat) degree)
  exact ((Functor.RightDerived.Homotopy.cochainCohomologyFunctor
    (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}) degree).mapIso
      (embeddingUpNat.mapAppIso
        (underlyingAbelianSheafFunctor.{u}
          (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))
        (RingedSpace.DeRham.complex f.toLRSHom.toShHom)).symm).isIso_hom

/-- The canonical realization of a logarithmic first-cohomology class through the actual
logarithmic-to-de Rham cochain map. -/
def canonicalToDeRhamCohomology (f : X ⟶ S) : H f 1 1 →+ cohomology f 2 :=
  (singleCohomologyComparison f ≫
    Functor.RightDerived.Homotopy.cochainCohomologyMap
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      (HomologicalComplex.extendMap (toDeRham f 1) embeddingUpNat) 2 ≫
    forgetCohomologyComparison f 2).hom

/-- Realize a logarithmic first-cohomology class by evaluating its additive de Rham
representative on the constant integer section `1` under derived global sections. -/
def toDeRhamCohomology (f : X ⟶ S) : H f 1 1 →+ cohomology f 2 :=
  AddMonoidHom.mk'
    (fun ξ ↦ ClassRepresentative.inverse f 2 (FirstChern.logarithmicRepresentative f ξ))
    (fun ξ η ↦ by
      rw [FirstChern.logarithmicRepresentative_add, ClassRepresentative.inverse_add])

/-- The realization through the logarithmic cochain map agrees with realization through
additive representatives. This compares the two fixed constructions, for every class. -/
theorem canonicalToDeRhamCohomology_eq_toDeRhamCohomology (f : X ⟶ S) :
    canonicalToDeRhamCohomology f = toDeRhamCohomology f := by
  ext ξ
  change (ClassRepresentative.forgetCohomologyComparison f 2).hom
      (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 2).map
        ((Functor.RightDerived.Homotopy.functor
          (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).map
            (DerivedCategory.Q.map
              (HomologicalComplex.extendMap (LogarithmicForms.toDeRham f 1) embeddingUpNat)))).hom
        (Sheaf.derivedIntegerEvaluation (Opens.grothendieckTopology X)
          (DerivedCategory.Q.obj (LogarithmicForms.singleLogarithmicComplex f)) 2
            (Abelian.Ext.hom ξ ≫ (LogarithmicForms.singleLogarithmicShiftIso f).hom))) =
    (ClassRepresentative.forgetCohomologyComparison f 2).hom
      (Sheaf.derivedIntegerEvaluation (Opens.grothendieckTopology X)
        (ClassRepresentative.additiveObject f) 2 (FirstChern.logarithmicRepresentative f ξ))
  rw [← Sheaf.derivedIntegerEvaluation_naturality]
  congr 2
  simpa [FirstChern.logarithmicRepresentative, ShiftedHom.comp, Category.assoc] using
    congrArg (fun k ↦ Abelian.Ext.hom ξ ≫ k) (singleLogarithmicShiftIso_hom_comp f)

/-- The logarithmic realization is recovered from its canonical additive representative. -/
theorem toDeRhamCohomology_def (f : X ⟶ S) (ξ : H f 1 1) :
    toDeRhamCohomology f ξ =
      ClassRepresentative.inverse f 2 (FirstChern.logarithmicRepresentative f ξ) := rfl

end AlgebraicGeometry.Scheme.DeRham.LogarithmicForms
