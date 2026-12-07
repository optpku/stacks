module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Topology.Sheaf.Derived.Basic
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Square
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying additive sheaves and closed-support derived functors

This leaf compares derived closed-support constructions for module sheaves with the corresponding
right-derived constructions on their underlying sheaves of additive groups.  A bundled closed
subset owns all closedness data, and the exact derived forgetful functors are named separately so
downstream statements do not rebuild them locally.
-/

@[expose] public section

open CategoryTheory TopologicalSpace ComplexShape
attribute [local instance] AlgebraicGeometry.RingedSpace.moduleUnderlyingSheaf_additive
attribute [local instance] AlgebraicGeometry.RingedSpace.moduleUnderlyingSheaf_preservesFiniteLimits
attribute [local instance] AlgebraicGeometry.RingedSpace.moduleUnderlyingSheaf_preservesFiniteColimits

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.Derived.Underlying

variable (X : RingedSpace.{u}) (Z : Closeds X)

/-- Forget an ambient derived module to its underlying derived additive sheaf. -/
@[stacks 0G74 "underlying additive sheaf of a derived module"]
abbrev ambientForget :
    AlgebraicGeometry.RingedSpace.ModuleDerived X ⥤
      DerivedCategory (X.carrier.Sheaf AddCommGrpCat.{u}) :=
  (moduleUnderlyingSheaf X).mapDerivedCategory

/-- Forget a derived module on `Z` to its underlying derived additive sheaf on `Z`. -/
@[stacks 0G74 "underlying additive sheaf of a closed-subset derived module"]
abbrev closedForget :
    ModuleDerived X Z ⥤
      DerivedCategory ((TopCat.of (Z : Set X)).Sheaf AddCommGrpCat.{u}) :=
  (closedSubsetModuleUnderlyingSheaf X (Z : Set X)).mapDerivedCategory

/-- Module-valued derived sections with support, followed by forgetting the module structure. -/
@[stacks 0G74 "underlying additive derived sections with support"]
abbrev moduleLocalCohomology :
    AlgebraicGeometry.RingedSpace.ModuleDerived X ⥤
      DerivedCategory ((TopCat.of (Z : Set X)).Sheaf AddCommGrpCat.{u}) :=
  SectionsWithSupport.derived X Z ⋙ closedForget X Z

/-- Derived sections with support of the underlying additive sheaf. -/
@[stacks 0G74 "additive derived sections with support"]
abbrev abelianLocalCohomology :
    AlgebraicGeometry.RingedSpace.ModuleDerived X ⥤
      DerivedCategory ((TopCat.of (Z : Set X)).Sheaf AddCommGrpCat.{u}) :=
  ambientForget X ⋙ Functor.RightDerived.Cochain.functor
    (TopCat.Sheaf.ClosedSubset.SectionsWithSupport.functor Z.isClosed)

/-- The underived comparison is the adjoint transpose of the module supported-section
counit after forgetting scalars. Thus it respects the inclusion into the ambient sheaf. -/
def localCohomologyUnderivedApp (M : X.Modules) :
    (closedSubsetModuleUnderlyingSheaf X Z).obj
        ((SectionsWithSupport.functor X Z).obj M) ⟶
      (TopCat.Sheaf.ClosedSubset.SectionsWithSupport.functor Z.isClosed).obj
        ((moduleUnderlyingSheaf X).obj M) :=
  (TopCat.Sheaf.ClosedSubset.SectionsWithSupport.adjunction
    (C := AddCommGrpCat.{u}) Z.isClosed).homEquiv _ _
      ((moduleUnderlyingSheaf X).map
        ((SectionsWithSupport.adjunction X Z).counit.app M))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the underived adjoint-transpose comparison. -/
theorem localCohomologyUnderivedApp_naturality {M N : X.Modules} (f : M ⟶ N) :
    (closedSubsetModuleUnderlyingSheaf X Z).map
        ((SectionsWithSupport.functor X Z).map f) ≫ localCohomologyUnderivedApp X Z N =
      localCohomologyUnderivedApp X Z M ≫
        (TopCat.Sheaf.ClosedSubset.SectionsWithSupport.functor Z.isClosed).map
          ((moduleUnderlyingSheaf X).map f) := by
  unfold localCohomologyUnderivedApp
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  congr 1
  change (moduleUnderlyingSheaf X).map
      ((pushforward X Z).map ((SectionsWithSupport.functor X Z).map f)) ≫ _ = _
  simpa only [Functor.map_comp, Functor.comp_map, Functor.id_map] using
    congrArg ((moduleUnderlyingSheaf X).map) ((SectionsWithSupport.adjunction X Z).counit.naturality f)

/-- The canonical underived forgetful comparison for supported sections. -/
def localCohomologyUnderivedComparison :
    SectionsWithSupport.functor X Z ⋙ closedSubsetModuleUnderlyingSheaf X Z ⟶
      moduleUnderlyingSheaf X ⋙
        TopCat.Sheaf.ClosedSubset.SectionsWithSupport.functor Z.isClosed where
  app := localCohomologyUnderivedApp X Z
  naturality := fun _ _ f ↦ localCohomologyUnderivedApp_naturality X Z f

/-- Forgetting scalars commutes with closed direct image. The underived square is
literal on sections; the derived square is its exact localization lift. -/
def pushforwardForgetIso :
    closedForget X Z ⋙ TopCat.Sheaf.ClosedSubset.Derived.pushforward Z ≅
      Pushforward.derived X Z ⋙ ambientForget X :=
  ExactFunctor.MapDerivedCategory.squareIso
    (ExactFunctor.of (closedSubsetModuleUnderlyingSheaf X Z))
    (TopCat.Sheaf.ClosedSubset.Derived.pushforwardExact Z)
    (ExactFunctor.of (pushforward X Z))
    (ExactFunctor.of (moduleUnderlyingSheaf X))
    (ObjectProperty.isoMk _ (Iso.refl _))

/-- Forget the module support counit, using the canonical direct-image square. -/
def localCohomologyCounit :
    moduleLocalCohomology X Z ⋙ TopCat.Sheaf.ClosedSubset.Derived.pushforward Z ⟶
      ambientForget X :=
  Functor.whiskerLeft (SectionsWithSupport.derived X Z) (pushforwardForgetIso X Z).hom ≫
    Functor.whiskerRight (Derived.adjunction X Z).counit (ambientForget X)

/-- The actual derived local-cohomology comparison is the additive adjoint transpose
of the forgotten module support counit. Its map is fixed before asserting invertibility. -/
def localCohomologyComparison :
    moduleLocalCohomology X Z ⟶ abelianLocalCohomology X Z :=
  Functor.whiskerLeft (moduleLocalCohomology X Z)
      (TopCat.Sheaf.ClosedSubset.Derived.adjunction Z).unit ≫
    Functor.whiskerRight (localCohomologyCounit X Z)
      (TopCat.Sheaf.ClosedSubset.Derived.sectionsWithSupport Z)

set_option backward.isDefEq.respectTransparency false in
/-- The specified derived comparison preserves the supported-section inclusion.
This counit identity is the normalization used to compare Čech factorization maps. -/
theorem localCohomologyComparison_counit (K : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    (TopCat.Sheaf.ClosedSubset.Derived.pushforward Z).map
        ((localCohomologyComparison X Z).app K) ≫
      (TopCat.Sheaf.ClosedSubset.Derived.adjunction Z).counit.app
        ((ambientForget X).obj K) =
    (pushforwardForgetIso X Z).hom.app ((SectionsWithSupport.derived X Z).obj K) ≫
      (ambientForget X).map ((Derived.adjunction X Z).counit.app K) := by
  let a := TopCat.Sheaf.ClosedSubset.Derived.adjunction Z
  have he : (localCohomologyComparison X Z).app K =
      a.homEquiv _ _ ((localCohomologyCounit X Z).app K) := by
    rw [a.homEquiv_unit]
    rfl
  rw [he]
  calc
    _ = (a.homEquiv _ _).symm
        (a.homEquiv _ _ ((localCohomologyCounit X Z).app K)) :=
      (a.homEquiv_counit _ _ _).symm
    _ = (localCohomologyCounit X Z).app K := (a.homEquiv _ _).symm_apply_apply _

/-- The normalization equation identifying a derived comparison with the underived
forgetful comparison and the two derived units, on every cochain complex. -/
def LocalCohomologyComparisonCompatible
    (τ : moduleLocalCohomology X Z ⟶ abelianLocalCohomology X Z) : Prop :=
  ∀ I : CochainComplex X.Modules ℤ,
    (closedForget X Z).map ((SectionsWithSupport.unit X Z).app I) ≫
        τ.app (DerivedCategory.Q.obj I) =
      (closedSubsetModuleUnderlyingSheaf X Z).mapDerivedCategoryFactors.hom.app
          (((SectionsWithSupport.functor X Z).mapHomologicalComplex (up ℤ)).obj I) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (localCohomologyUnderivedComparison X Z)
            (up ℤ)).app I) ≫
        (Functor.RightDerived.Cochain.unit
          (TopCat.Sheaf.ClosedSubset.SectionsWithSupport.functor Z.isClosed)).app
            (((moduleUnderlyingSheaf X).mapHomologicalComplex (up ℤ)).obj I) ≫
        (Functor.RightDerived.Cochain.functor
          (TopCat.Sheaf.ClosedSubset.SectionsWithSupport.functor Z.isClosed)).map
            ((moduleUnderlyingSheaf X).mapDerivedCategoryFactors.inv.app I)

/-- Normalization of the specified adjoint-transpose comparison by the cochain units. -/
theorem localCohomologyComparison_compatible :
    LocalCohomologyComparisonCompatible X Z (localCohomologyComparison X Z) := sorry

/-- The specified canonical comparison is invertible (Stacks 0G74 (2)). -/
theorem localCohomologyComparison_isIso : IsIso (localCohomologyComparison X Z) := sorry

/-- The canonical local-cohomology comparison exists and is invertible, with its
normalization retained. The witness is the specified adjoint transpose, not selected data. -/
@[stacks 0G74 "(2): canonical underlying additive local-cohomology comparison"]
theorem localCohomology_comparison_exists :
    ∃ τ : moduleLocalCohomology X Z ⟶ abelianLocalCohomology X Z,
      LocalCohomologyComparisonCompatible X Z τ ∧ IsIso τ :=
  ⟨localCohomologyComparison X Z, localCohomologyComparison_compatible X Z,
    localCohomologyComparison_isIso X Z⟩

/-- The normalized canonical local-cohomology isomorphism. The only inverse used
is that of the specified comparison; its invertibility is a named proof obligation. -/
def localCohomologyIso : moduleLocalCohomology X Z ≅ abelianLocalCohomology X Z :=
  letI := localCohomologyComparison_isIso X Z
  asIso (localCohomologyComparison X Z)

/-- Forgetting module structure commutes with derived sections with support, at the functor
level. -/
@[stacks 0G74 "underlying additive comparison for derived sections with support"]
theorem localCohomology_isomorphic :
    IsIsomorphic (moduleLocalCohomology X Z) (abelianLocalCohomology X Z) := by
  obtain ⟨τ, _, hτ⟩ := localCohomology_comparison_exists X Z
  letI := hτ
  exact ⟨asIso τ⟩

/-- Forgetting module structure commutes with derived sections with support at every ambient
derived module. -/
@[stacks 0G74 "underlying additive comparison for derived sections with support"]
theorem localCohomology_obj_isomorphic
    (K : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    IsIsomorphic
      ((moduleLocalCohomology X Z).obj K)
      ((abelianLocalCohomology X Z).obj K) := by
  obtain ⟨e⟩ := localCohomology_isomorphic X Z
  exact ⟨e.app K⟩

/-- Module-valued derived global sections with support, followed by forgetting the coefficient
module structure. -/
@[stacks 0G74 "underlying additive derived global sections with support"]
abbrev moduleGlobalSections :
    AlgebraicGeometry.RingedSpace.ModuleDerived X ⥤ DerivedCategory AddCommGrpCat.{u} :=
  GlobalSectionsWithSupport.derived X Z ⋙
    ModuleCat.forgetDerived (globalSectionsRing X)

/-- Derived global sections with support of the underlying additive sheaf. -/
@[stacks 0G74 "additive derived global sections with support"]
abbrev abelianGlobalSections :
    AlgebraicGeometry.RingedSpace.ModuleDerived X ⥤ DerivedCategory AddCommGrpCat.{u} :=
  ambientForget X ⋙ Functor.RightDerived.Cochain.functor
    (TopCat.Sheaf.ClosedSubset.GlobalSectionsWithSupport.functor Z.isClosed)

/-- Apply global sections to the underived local comparison, using the canonical
module-global-sections forgetful isomorphism. -/
def globalSectionsUnderivedApp (M : X.Modules) :
    (forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}).obj
        ((GlobalSectionsWithSupport.functor X Z).obj M) ⟶
      (TopCat.Sheaf.ClosedSubset.GlobalSectionsWithSupport.functor Z.isClosed).obj
        ((moduleUnderlyingSheaf X).obj M) :=
  (Module.Derived.GlobalSections.additiveIso X).hom.app
      ((pushforward X Z).obj ((SectionsWithSupport.functor X Z).obj M)) ≫
    (Sheaf.Γ (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}).map
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.subsetInclusion (Z : Set X))).map
        (localCohomologyUnderivedApp X Z M))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the underived global-sections comparison. -/
theorem globalSectionsUnderivedApp_naturality {M N : X.Modules} (f : M ⟶ N) :
    (forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}).map
        ((GlobalSectionsWithSupport.functor X Z).map f) ≫ globalSectionsUnderivedApp X Z N =
      globalSectionsUnderivedApp X Z M ≫
        (TopCat.Sheaf.ClosedSubset.GlobalSectionsWithSupport.functor Z.isClosed).map
          ((moduleUnderlyingSheaf X).map f) := by
  let α : GlobalSectionsWithSupport.functor X Z ⋙
        forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u} ⟶
      moduleUnderlyingSheaf X ⋙
        TopCat.Sheaf.ClosedSubset.GlobalSectionsWithSupport.functor Z.isClosed :=
    Functor.whiskerLeft (SectionsWithSupport.functor X Z ⋙ pushforward X Z)
        (Module.Derived.GlobalSections.additiveIso X).hom ≫
      Functor.whiskerRight (localCohomologyUnderivedComparison X Z)
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} (TopCat.subsetInclusion (Z : Set X)) ⋙
          Sheaf.Γ (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})
  exact α.naturality f

/-- The canonical underived forgetful comparison for global sections with support. -/
def globalSectionsUnderivedComparison :
    GlobalSectionsWithSupport.functor X Z ⋙
        forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u} ⟶
      moduleUnderlyingSheaf X ⋙
        TopCat.Sheaf.ClosedSubset.GlobalSectionsWithSupport.functor Z.isClosed where
  app := globalSectionsUnderivedApp X Z
  naturality := fun _ _ f ↦ globalSectionsUnderivedApp_naturality X Z f

/-- The derived global-sections comparison must lift the specified underived forgetful
comparison through the canonical derived units. -/
def GlobalSectionsComparisonCompatible
    (τ : moduleGlobalSections X Z ⟶ abelianGlobalSections X Z) : Prop :=
  ∀ I : CochainComplex X.Modules ℤ,
    (ModuleCat.forgetDerived (globalSectionsRing X)).map
        ((GlobalSectionsWithSupport.unit X Z).app I) ≫
        τ.app (DerivedCategory.Q.obj I) =
      (forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}).mapDerivedCategoryFactors.hom.app
          (((GlobalSectionsWithSupport.functor X Z).mapHomologicalComplex (up ℤ)).obj I) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (globalSectionsUnderivedComparison X Z)
            (up ℤ)).app I) ≫
        (Functor.RightDerived.Cochain.unit
          (TopCat.Sheaf.ClosedSubset.GlobalSectionsWithSupport.functor Z.isClosed)).app
            (((moduleUnderlyingSheaf X).mapHomologicalComplex (up ℤ)).obj I) ≫
        (Functor.RightDerived.Cochain.functor
          (TopCat.Sheaf.ClosedSubset.GlobalSectionsWithSupport.functor Z.isClosed)).map
            ((moduleUnderlyingSheaf X).mapDerivedCategoryFactors.inv.app I)

/-- The canonical global-sections comparison exists and is invertible, with its normalization
specified by the underived comparison and derived units. No witness is selected as data. -/
@[stacks 0G74 "(1): canonical underlying additive global-sections comparison"]
theorem globalSections_comparison_exists :
    ∃ τ : moduleGlobalSections X Z ⟶ abelianGlobalSections X Z,
      GlobalSectionsComparisonCompatible X Z τ ∧ IsIso τ := sorry

/-- Forgetting module structure commutes with derived global sections with support, at the
functor level. -/
@[stacks 0G74 "underlying additive comparison for derived global sections with support"]
theorem globalSections_isomorphic :
    IsIsomorphic (moduleGlobalSections X Z) (abelianGlobalSections X Z) := by
  obtain ⟨τ, _, hτ⟩ := globalSections_comparison_exists X Z
  letI := hτ
  exact ⟨asIso τ⟩

/-- Forgetting module structure commutes with derived global sections with support at every
ambient derived module. -/
@[stacks 0G74 "underlying additive comparison for derived global sections with support"]
theorem globalSections_obj_isomorphic
    (K : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    IsIsomorphic
      ((moduleGlobalSections X Z).obj K)
      ((abelianGlobalSections X Z).obj K) := by
  obtain ⟨e⟩ := globalSections_isomorphic X Z
  exact ⟨e.app K⟩

end AlgebraicGeometry.RingedSpace.ClosedSubset.Derived.Underlying
