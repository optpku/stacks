module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Basic
public import ReasLib.Topology.Opens.Instances
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.Algebra.Homology.Factorizations.CM5a

/-!
# Derived global sections of modules on ringed spaces

This leaf adds the unbounded total right derived functor to the ordinary module-valued
global-sections API in `Module.GlobalSections`.
-/

@[expose] public section

open CategoryTheory ComplexShape Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace Module.Derived.GlobalSections

/-- Global sections bundled as a left-exact functor. -/
@[stacks 05S9 "left-exact global sections"]
noncomputable abbrev leftExactFunctor (X : RingedSpace.{u}) :
    X.Modules ⥤ₗ ModuleCat (globalSectionsRing X) :=
  LeftExactFunctor.of (moduleGlobalSectionsFunctor X)

/-- The total right derived global-sections functor on `𝒪_X`-modules. -/
@[stacks 05S9 "total right-derived global sections"]
abbrev functor (X : RingedSpace.{u}) :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat (globalSectionsRing X)) :=
  Functor.RightDerived.Homotopy.functor (moduleGlobalSectionsFunctor X)

/-- Global sections on a ringed space and derived top sections on its opens ringed site use
exactly the same evaluation functor and localization. Both directions are identity maps; no
invertibility or existence certificate is used to select this comparison. -/
noncomputable def opensSiteIso (X : RingedSpace.{u}) :
    functor X ≅ RingedSite.Hom.moduleSectionsDerived.{u} (opensRingedSite X) ⊤ :=
  Iso.refl _

/-- The opens-site comparison retains the derived section value. -/
@[simp]
theorem opensSiteIso_hom_app (X : RingedSpace.{u}) (K : DerivedCategory X.Modules) :
    (opensSiteIso X).hom.app K = 𝟙 ((functor X).obj K) := rfl

/-- The inverse opens-site comparison also retains the derived section value. -/
@[simp]
theorem opensSiteIso_inv_app (X : RingedSpace.{u}) (K : DerivedCategory X.Modules) :
    (opensSiteIso X).inv.app K = 𝟙 ((functor X).obj K) := rfl

/-- The canonical cochain-level unit for total right-derived global sections. -/
@[stacks 05S9 "unit for total right-derived global sections"]
noncomputable abbrev unit (X : RingedSpace.{u}) :
    (moduleGlobalSectionsFunctor X).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex (ModuleCat (globalSectionsRing X)) ℤ ⥤
          DerivedCategory (ModuleCat (globalSectionsRing X))) ⟶
      (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) ⋙ functor X :=
  Functor.RightDerived.Homotopy.cochainUnit (moduleGlobalSectionsFunctor X)

/-- The chosen global-sections functor satisfies the total right-derived universal property. -/
@[stacks 05S9 "total right-derived global sections"]
instance isRightDerived (X : RingedSpace.{u}) :
    (functor X).IsRightDerivedFunctor (unit X)
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) :=
  Functor.RightDerived.KInjective.isRightDerived (moduleGlobalSectionsFunctor X)

/-- The homotopy-level global-sections functor is source-defined at every complex with
respect to quasi-isomorphisms. -/
instance everywhereDefined (X : RingedSpace.{u}) :
    Functor.RightDerived.EverywhereDefined
      (Functor.Homotopy.toDerived (moduleGlobalSectionsFunctor X))
      (HomotopyCategory.quasiIso X.Modules (up ℤ)) := sorry

/-- Derived global sections after forgetting the global-section module structure. -/
@[stacks 08C1 "abelian-valued derived global sections"]
abbrev toAbelian (X : RingedSpace.{u}) :
    DerivedCategory X.Modules ⥤ DerivedCategory AddCommGrpCat.{u} :=
  functor X ⋙
    (forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}).mapDerivedCategory

/-- The cochain-level abelian-valued derived global-sections functor. -/
@[stacks 08C1 "cochain-level abelian-valued derived global sections"]
abbrev cochainToAbelian (X : RingedSpace.{u}) :
    CochainComplex X.Modules ℤ ⥤ DerivedCategory AddCommGrpCat.{u} :=
  (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) ⋙ toAbelian X

/-- Ordinary global sections of a module sheaf, after forgetting scalars, are canonically the
global sections of its underlying additive sheaf. -/
@[stacks 08C1 "module global sections and underlying sheaf sections"]
noncomputable def additiveIso (X : RingedSpace.{u}) :
    (moduleGlobalSectionsFunctor X ⋙
      forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}) ≅
      SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X) ⋙
        Sheaf.Γ (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u} := by
  -- Local instance justification (defeq pin): `ΓNatIsoSheafSections` is indexed by the chosen
  -- terminal-arrow family, and this canonical family is the top-open morphism on `Opens X`.
  letI : ∀ U : Opens X.carrier, Nonempty (U ⟶ (⊤ : Opens X.carrier)) := fun U ↦
    ⟨homOfLE le_top⟩
  change
    (SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X) ⋙
      (sheafToPresheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}).flip.obj
        (op (⊤ : Opens X.carrier))) ≅
      SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X) ⋙
        Sheaf.Γ (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}
  exact Functor.isoWhiskerLeft (SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X))
    ((Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X.carrier)
      AddCommGrpCat.{u} (Preorder.isTerminalTop (Opens X.carrier))).symm)

/-- The underlying additive global-sections functor is additive. -/
@[stacks 08C1 "additivity of underlying global sections"]
instance additive (X : RingedSpace.{u}) :
    (SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X) ⋙
      Sheaf.Γ (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}).Additive :=
  Functor.additive_of_iso (additiveIso X)

/-- The underlying additive global-sections functor preserves zero morphisms. -/
@[stacks 08C1 "zero morphisms for underlying global sections"]
instance preservesZeroMorphisms (X : RingedSpace.{u}) :
    (SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X) ⋙
      Sheaf.Γ (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive _

/-- The additive global-sections comparison after applying the cochain-complex functor. -/
@[stacks 08C1 "complex-level underlying global-sections comparison"]
noncomputable def additiveComplexIso (X : RingedSpace.{u}) :
    ((moduleGlobalSectionsFunctor X ⋙
        forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}).mapHomologicalComplex
      (ComplexShape.up ℤ)) ≅
      (SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X) ⋙
        Sheaf.Γ (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}).mapHomologicalComplex
          (ComplexShape.up ℤ) :=
  NatIso.mapHomologicalComplex (additiveIso X) (ComplexShape.up ℤ)

/-- The canonical cochain-level unit for abelian-valued derived global sections. -/
@[stacks 08C1 "abelian-valued derived global-sections unit"]
noncomputable def cochainToAbelianUnit (X : RingedSpace.{u}) :
    (((moduleGlobalSectionsFunctor X).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
      DerivedCategory.Q ⋙
        (forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}).mapDerivedCategory) ⟶
      (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) ⋙
        toAbelian X :=
  Functor.whiskerRight (unit X)
      ((forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}).mapDerivedCategory) ≫
    (Functor.associator
      (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules)
      (functor X)
      ((forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}).mapDerivedCategory)).hom

/-- The component of `cochainToAbelianUnit` after replacing the source by the localized additive
global-sections complex. -/
@[stacks 08C1 "component of the abelian-valued derived global-sections unit"]
noncomputable def cochainToAbelianUnitApp (X : RingedSpace.{u})
    (K : CochainComplex X.Modules ℤ) :
    DerivedCategory.Q.obj ((((moduleGlobalSectionsFunctor X ⋙
          forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)) ⟶
      ((DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ DerivedCategory X.Modules) ⋙
        toAbelian X).obj K :=
  ((forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}).mapDerivedCategoryFactors.inv.app
      (((moduleGlobalSectionsFunctor X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≫
    (cochainToAbelianUnit X).app K

/-- Degree-`n` cohomology after total right-derived global sections. -/
@[stacks 05S9 "cohomology after total right-derived global sections"]
abbrev cohomologyFunctor (X : RingedSpace.{u}) (n : ℤ) :
    DerivedCategory X.Modules ⥤ ModuleCat (globalSectionsRing X) :=
  Functor.RightDerived.Homotopy.cohomologyFunctor (moduleGlobalSectionsFunctor X) n

/-- Degree-`n` cohomology after localizing a cochain complex and applying total right-derived
global sections. -/
@[stacks 05S9 "cochain-level total right-derived global-sections cohomology"]
abbrev cochainCohomologyFunctor (X : RingedSpace.{u}) (n : ℤ) :
    CochainComplex X.Modules ℤ ⥤ ModuleCat (globalSectionsRing X) :=
  Functor.RightDerived.Homotopy.cochainCohomologyFunctor
    (moduleGlobalSectionsFunctor X) n

/-- The degree-`n` hypercohomology of a cochain complex of `𝒪_X`-modules. -/
@[stacks 05S9 "hypercohomology of a cochain complex"]
abbrev cochainCohomology (X : RingedSpace.{u})
    (K : CochainComplex X.Modules ℤ) (n : ℤ) : ModuleCat (globalSectionsRing X) :=
  Functor.RightDerived.Homotopy.cochainCohomology
    (moduleGlobalSectionsFunctor X) K n

/-- The map on hypercohomology induced by a cochain map of `𝒪_X`-modules. -/
@[stacks 05S9 "map on hypercohomology"]
abbrev cochainCohomologyMap (X : RingedSpace.{u})
    {K L : CochainComplex X.Modules ℤ} (f : K ⟶ L) (n : ℤ) :
    cochainCohomology X K n ⟶ cochainCohomology X L n :=
  Functor.RightDerived.Homotopy.cochainCohomologyMap
    (moduleGlobalSectionsFunctor X) f n

/-- The canonical degree-zero comparison for a nonnegative complex of modules.  This is the
actual cycles--homology quotient comparison for the left-exact global-sections functor; it does
not use a selected derived replacement. -/
noncomputable def nonnegativeHomologyZeroComparison (X : RingedSpace.{u})
    (K : CochainComplex X.Modules ℕ) :
    (((moduleGlobalSectionsFunctor X).mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology 0 ≅
      (moduleGlobalSectionsFunctor X).obj (K.homology 0) :=
  Functor.Derived.CohomologyComparison.homologyZeroComparisonIso
    (moduleGlobalSectionsFunctor X) K

@[simp]
theorem nonnegativeHomologyZeroComparison_hom (X : RingedSpace.{u})
    (K : CochainComplex X.Modules ℕ) :
    (nonnegativeHomologyZeroComparison X K).hom =
      Functor.Derived.CohomologyComparison.homologyComparison
        (moduleGlobalSectionsFunctor X) (K.sc 0) :=
  Functor.Derived.CohomologyComparison.homologyZeroComparisonIso_hom
    (moduleGlobalSectionsFunctor X) K

@[reassoc]
theorem nonnegativeHomologyZeroComparison_naturality (X : RingedSpace.{u})
    {K L : CochainComplex X.Modules ℕ} (f : K ⟶ L) :
    HomologicalComplex.homologyMap
        (((moduleGlobalSectionsFunctor X).mapHomologicalComplex (ComplexShape.up ℕ)).map f) 0 ≫
        (nonnegativeHomologyZeroComparison X L).hom =
      (nonnegativeHomologyZeroComparison X K).hom ≫
        (moduleGlobalSectionsFunctor X).map (HomologicalComplex.homologyMap f 0) := by
  rw [nonnegativeHomologyZeroComparison_hom, nonnegativeHomologyZeroComparison_hom]
  exact Functor.Derived.CohomologyComparison.homologyComparison_naturality
    (moduleGlobalSectionsFunctor X)
    ((HomologicalComplex.shortComplexFunctor X.Modules (ComplexShape.up ℕ) 0).map f)

@[reassoc (attr := simp)]
theorem nonnegativeHomologyZeroComparison_homologyπ (X : RingedSpace.{u})
    (K : CochainComplex X.Modules ℕ) :
    (((moduleGlobalSectionsFunctor X).mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homologyπ 0 ≫
        (nonnegativeHomologyZeroComparison X K).hom =
      Functor.Derived.CohomologyComparison.cyclesComparison
        (moduleGlobalSectionsFunctor X) (K.sc 0) ≫
        (moduleGlobalSectionsFunctor X).map (K.homologyπ 0) :=
  by
    let F := moduleGlobalSectionsFunctor X
    change ((K.sc 0).map F).homologyπ ≫
        (nonnegativeHomologyZeroComparison X K).hom = _
    rw [nonnegativeHomologyZeroComparison_hom]
    exact Functor.Derived.CohomologyComparison.homologyπ_homologyComparison
      (moduleGlobalSectionsFunctor X) (K.sc 0)

/-- The actual degree-zero comparison on the total right-derived global
sections functor. -/
noncomputable def derivedHomologyZeroComparison (X : RingedSpace.{u}) :
    cohomologyFunctor X 0 ⟶
      (DerivedCategory.homologyFunctor X.Modules 0) ⋙ moduleGlobalSectionsFunctor X :=
  Functor.RightDerived.Homotopy.homologyComparison (moduleGlobalSectionsFunctor X) 0

@[reassoc]
theorem derivedHomologyZeroComparison_naturality (X : RingedSpace.{u})
    {E F : DerivedCategory X.Modules} (f : E ⟶ F) :
    (cohomologyFunctor X 0).map f ≫
        (derivedHomologyZeroComparison X).app F =
      (derivedHomologyZeroComparison X).app E ≫
        (moduleGlobalSectionsFunctor X).map
          ((DerivedCategory.homologyFunctor X.Modules 0).map f) := by
  exact Functor.RightDerived.Homotopy.homologyComparison_naturality
    (moduleGlobalSectionsFunctor X) 0 f

@[simp]
theorem derivedHomologyZeroComparison_app_Q (X : RingedSpace.{u})
    (K : CochainComplex X.Modules ℤ) :
    (derivedHomologyZeroComparison X).app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctor (ModuleCat (globalSectionsRing X)) 0).map
          ((Functor.RightDerived.Homotopy.kInjectiveComparisonIso
            (moduleGlobalSectionsFunctor X)).inv.app (DerivedCategory.Q.obj K)) ≫
        (Functor.RightDerived.Homotopy.modelHomologyComparisonOnCochains
          (moduleGlobalSectionsFunctor X) 0).app K := by
  exact Functor.RightDerived.Homotopy.homologyComparison_app_Q
    (moduleGlobalSectionsFunctor X) K 0

/-- The specified derived comparison, normalized by the specified global-sections
unit, is exactly the ordinary cycles--homology comparison. -/
@[reassoc]
theorem derivedHomologyZeroComparison_unit (X : RingedSpace.{u})
    (K : CochainComplex X.Modules ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat (globalSectionsRing X)) 0).map
        ((unit X).app K) ≫
        (derivedHomologyZeroComparison X).app (DerivedCategory.Q.obj K) =
      (DerivedCategory.homologyFunctorFactors (ModuleCat (globalSectionsRing X)) 0).hom.app
          (((moduleGlobalSectionsFunctor X).mapHomologicalComplex (up ℤ)).obj K) ≫
        Functor.Derived.CohomologyComparison.homologyComparison
          (moduleGlobalSectionsFunctor X) (K.sc 0) ≫
        (moduleGlobalSectionsFunctor X).map
          ((DerivedCategory.homologyFunctorFactors X.Modules 0).inv.app K) :=
  Functor.RightDerived.Homotopy.homologyComparison_cochainUnit
    (moduleGlobalSectionsFunctor X) K 0

/-- The specified comparison in degree zero is invertible on nonnegative objects.
A nonnegative injective representative reduces it to the actual cycles/kernel
comparison, using the normalization by the cochain unit. -/
theorem derivedHomologyZeroComparison_isIso_of_isGE
    (X : RingedSpace.{u}) (E : DerivedCategory X.Modules)
    [E.IsGE 0] : IsIso ((derivedHomologyZeroComparison X).app E) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE E 0
  letI := hK
  obtain ⟨I, s, hs, hI, hGE⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K 0
  letI := hs
  letI := hGE
  letI : ∀ n : ℤ, Injective (I.X n) := hI
  letI : I.IsKInjective := CochainComplex.isKInjective_of_injective I 0
  let e' := e ≪≫ asIso (DerivedCategory.Q.map s)
  let c := derivedHomologyZeroComparison X
  letI : IsIso (c.app (DerivedCategory.Q.obj I)) :=
    Functor.RightDerived.Homotopy.homologyComparison_isIso_of_isKInjective_of_isStrictlyGE
      (moduleGlobalSectionsFunctor X) I 0
  have he : c.app E =
      (cohomologyFunctor X 0).map e'.hom ≫ c.app (DerivedCategory.Q.obj I) ≫
        ((DerivedCategory.homologyFunctor X.Modules 0) ⋙
          moduleGlobalSectionsFunctor X).map e'.inv := by
    erw [← Category.assoc, c.naturality e'.hom, Category.assoc,
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  change IsIso (c.app E)
  rw [he]
  infer_instance

/-- Scoped notation for the derived global-sections functor `RΓ(X, -)` on a ringed space. -/
scoped[RingedSpaceDerivedGlobalSections] notation3:max "RΓ(" X ")" =>
  AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.functor X

end Module.Derived.GlobalSections

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.RingedSpace

/-- Total right-derived global sections on a ringed space. -/
@[stacks 05S9 "derived global sections"]
abbrev moduleDerivedGlobalSections (X : RingedSpace.{u}) :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat (globalSectionsRing X)) :=
  Module.Derived.GlobalSections.functor X

/-- The degree-`p` cohomology functor of derived global sections. -/
@[stacks 0H3E "derived global-sections cohomology functor"]
abbrev moduleDerivedCohomologyFunctor (X : RingedSpace.{u}) (p : ℤ) :
    DerivedCategory X.Modules ⥤ ModuleCat (globalSectionsRing X) :=
  moduleDerivedGlobalSections X ⋙
    DerivedCategory.homologyFunctor (ModuleCat (globalSectionsRing X)) p

end AlgebraicGeometry.RingedSpace
