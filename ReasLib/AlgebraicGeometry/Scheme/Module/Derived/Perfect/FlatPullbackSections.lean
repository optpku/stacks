module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Functorial
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FlatPullbackSections

open RingedSpace.ModuleDerived CategoryTheory.HomotopyColimit

/-- Derived global sections over `Spec A`, regarded as an object of `D(A)` through the
canonical isomorphism `A ≅ Γ(Spec A, 𝒪)`. -/
noncomputable def baseSections {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A)) :
    RingedSpace.ModuleDerived X.toRingedSpace ⥤ DerivedCategory (ModuleCat A) :=
  Modules.Kunneth.globalSectionsOver x ⋙
    ModuleCat.derivedRestrictionOfScalars
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

/-- A strict complex model for derived sections over the base. The replacement is the
library's specified functorial K-injective construction, applied before taking sections. -/
def baseCochainSections {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A)) :
    CochainComplex X.toRingedSpace.Modules ℤ ⥤ CochainComplex (ModuleCat A) ℤ :=
  CochainComplex.KInjectiveResolution.Construction.replacement X.toRingedSpace.Modules ⋙
    (RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙
    (ModuleCat.restrictScalars x.appTop.hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    (ModuleCat.restrictScalars
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Ordinary sections over the base, applied to cochain complexes without resolving. -/
abbrev ordinaryCochainSections {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A)) :=
  (RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙
    (ModuleCat.restrictScalars x.appTop.hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    (ModuleCat.restrictScalars
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The ordinary-to-derived section unit over the base, with both exact scalar restrictions. -/
def ordinaryCochainComparison {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A)) (K : CochainComplex X.toRingedSpace.Modules ℤ) :
    DerivedCategory.Q.obj ((ordinaryCochainSections x).obj K) ⟶
      (baseSections x).obj (DerivedCategory.Q.obj K) :=
  let S := (RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let T := ModuleCat.restrictScalars x.appTop.hom
  let U := ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  U.mapDerivedCategoryFactors.inv.app ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (S.obj K)) ≫
    U.mapDerivedCategory.map
      (T.mapDerivedCategoryFactors.inv.app (S.obj K) ≫
        T.mapDerivedCategory.map
          ((RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace).app K))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary section-unit comparison is natural before resolving the input. -/
@[reassoc]
theorem ordinaryCochainComparison_naturality {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A))
    {K L : CochainComplex X.toRingedSpace.Modules ℤ} (a : K ⟶ L) :
    DerivedCategory.Q.map ((ordinaryCochainSections x).map a) ≫
        ordinaryCochainComparison x L =
      ordinaryCochainComparison x K ≫ (baseSections x).map (DerivedCategory.Q.map a) := by
  let S := (RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let T := ModuleCat.restrictScalars x.appTop.hom
  let U := ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  let c : ordinaryCochainSections x ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ baseSections x :=
    Functor.whiskerLeft (S ⋙ T.mapHomologicalComplex (ComplexShape.up ℤ))
        U.mapDerivedCategoryFactors.inv ≫
      Functor.whiskerRight
        (Functor.whiskerLeft S T.mapDerivedCategoryFactors.inv ≫
          Functor.whiskerRight (RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace)
            T.mapDerivedCategory) U.mapDerivedCategory
  exact c.naturality a

/-- Localize the specified replacement augmentation. This inverts a proved
quasi-isomorphism, rather than selecting a resolution from an existence assertion. -/
def replacementIso {X : Scheme.{u}} (K : CochainComplex X.toRingedSpace.Modules ℤ) :
    DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj
      ((CochainComplex.KInjectiveResolution.Construction.replacement
        X.toRingedSpace.Modules).obj K) :=
  Functor.KInjectiveModel.inputAugmentationIso
    (C := X.toRingedSpace.Modules) K

/-- Compare the strict section complex with derived sections using the derived-section unit
on the specified replacement and the localized augmentation. -/
def baseCochainComparison {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A)) (K : CochainComplex X.toRingedSpace.Modules ℤ) :
    DerivedCategory.Q.obj ((baseCochainSections x).obj K) ⟶
      (baseSections x).obj (DerivedCategory.Q.obj K) :=
  let R := CochainComplex.KInjectiveResolution.Construction.replacement X.toRingedSpace.Modules
  let S := (RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let T := ModuleCat.restrictScalars x.appTop.hom
  let U := ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  U.mapDerivedCategoryFactors.inv.app ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (S.obj (R.obj K))) ≫
    U.mapDerivedCategory.map
      (T.mapDerivedCategoryFactors.inv.app (S.obj (R.obj K)) ≫
        T.mapDerivedCategory.map
          ((RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace).app (R.obj K) ≫
            (RingedSpace.Module.Derived.GlobalSections.functor X.toRingedSpace).map
              (replacementIso K).inv))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The section-complex comparison commutes with actual cochain maps. -/
@[reassoc]
theorem baseCochainComparison_naturality {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A))
    {K L : CochainComplex X.toRingedSpace.Modules ℤ} (a : K ⟶ L) :
    DerivedCategory.Q.map ((baseCochainSections x).map a) ≫ baseCochainComparison x L =
      baseCochainComparison x K ≫ (baseSections x).map (DerivedCategory.Q.map a) := by
  let R := CochainComplex.KInjectiveResolution.Construction.replacement X.toRingedSpace.Modules
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation X.toRingedSpace.Modules
  have hη : DerivedCategory.Q.map (R.map a) ≫ (replacementIso L).inv =
      (replacementIso K).inv ≫ DerivedCategory.Q.map a := by
    apply (cancel_mono (replacementIso L).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply (cancel_epi (replacementIso K).hom).mp
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    change DerivedCategory.Q.map (η.app K) ≫ DerivedCategory.Q.map (R.map a) =
      DerivedCategory.Q.map a ≫ DerivedCategory.Q.map (η.app L)
    rw [← Functor.map_comp, ← Functor.map_comp, ← η.naturality a]
    rfl
  have hcomp (M : CochainComplex X.toRingedSpace.Modules ℤ) :
      baseCochainComparison x M = ordinaryCochainComparison x (R.obj M) ≫
        (baseSections x).map (replacementIso M).inv := by
    dsimp only [baseCochainComparison, ordinaryCochainComparison, baseSections, R,
      Modules.Kunneth.globalSectionsOver, ModuleCat.derivedRestrictionOfScalars,
      Functor.comp_map]
    simp only [Functor.map_comp, Category.assoc]
  rw [hcomp K, hcomp L]
  change DerivedCategory.Q.map ((ordinaryCochainSections x).map (R.map a)) ≫ _ = _
  rw [← Category.assoc, ordinaryCochainComparison_naturality, Category.assoc,
    ← Functor.map_comp, hη, Functor.map_comp, ← Category.assoc]

/-- K-injectivity of the specified replacement makes its section-unit comparison invertible.
This property is only used to invert this fixed comparison (D1). -/
theorem baseCochainComparison_isIso {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A)) (K : CochainComplex X.toRingedSpace.Modules ℤ) :
    IsIso (baseCochainComparison x K) := by
  dsimp [baseCochainComparison]
  letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
    X.toRingedSpace.Modules K
  have hunit : IsIso ((RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace).app
      ((CochainComplex.KInjectiveResolution.Construction.replacement X.toRingedSpace.Modules).obj K)) :=
    Functor.RightDerived.Homotopy.cochainUnit_isIso
      (RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace)
      ((CochainComplex.KInjectiveResolution.Construction.replacement
        X.toRingedSpace.Modules).obj K)
  have hmap : IsIso ((RingedSpace.Module.Derived.GlobalSections.functor X.toRingedSpace).map
      (replacementIso K).inv) :=
    Functor.map_isIso _ _
  have hcomp : IsIso ((RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace).app
      ((CochainComplex.KInjectiveResolution.Construction.replacement X.toRingedSpace.Modules).obj K) ≫
      (RingedSpace.Module.Derived.GlobalSections.functor X.toRingedSpace).map
        (replacementIso K).inv) :=
    IsIso.comp_isIso' hunit hmap
  letI : IsIso ((RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace).app
      ((CochainComplex.KInjectiveResolution.Construction.replacement X.toRingedSpace.Modules).obj K) ≫
      (RingedSpace.Module.Derived.GlobalSections.functor X.toRingedSpace).map
        (replacementIso K).inv) := hcomp
  letI : IsIso ((ModuleCat.restrictScalars
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategoryFactors.inv.app
      (((ModuleCat.restrictScalars x.appTop.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement
              X.toRingedSpace.Modules).obj K)))) :=
    ((ModuleCat.restrictScalars
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategoryFactors.app
      (((ModuleCat.restrictScalars x.appTop.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement
              X.toRingedSpace.Modules).obj K)))).isIso_inv
  letI : IsIso ((ModuleCat.restrictScalars x.appTop.hom).mapDerivedCategoryFactors.inv.app
      (((RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          ((CochainComplex.KInjectiveResolution.Construction.replacement
            X.toRingedSpace.Modules).obj K))) :=
    ((ModuleCat.restrictScalars x.appTop.hom).mapDerivedCategoryFactors.app
      (((RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          ((CochainComplex.KInjectiveResolution.Construction.replacement
            X.toRingedSpace.Modules).obj K))).isIso_inv
  have hTmap : IsIso ((ModuleCat.restrictScalars x.appTop.hom).mapDerivedCategory.map
      (((RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace).app
        ((CochainComplex.KInjectiveResolution.Construction.replacement
          X.toRingedSpace.Modules).obj K)) ≫
        (RingedSpace.Module.Derived.GlobalSections.functor X.toRingedSpace).map
          (replacementIso K).inv)) := by
    letI : IsIso ((RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace).app
        ((CochainComplex.KInjectiveResolution.Construction.replacement
          X.toRingedSpace.Modules).obj K) ≫
        (RingedSpace.Module.Derived.GlobalSections.functor X.toRingedSpace).map
          (replacementIso K).inv) := hcomp
    exact @Functor.map_isIso _ _ _ _ _ _
      (ModuleCat.restrictScalars x.appTop.hom).mapDerivedCategory
      (((RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace).app
        ((CochainComplex.KInjectiveResolution.Construction.replacement
          X.toRingedSpace.Modules).obj K)) ≫
        (RingedSpace.Module.Derived.GlobalSections.functor X.toRingedSpace).map
          (replacementIso K).inv) hcomp
  letI : IsIso ((ModuleCat.restrictScalars x.appTop.hom).mapDerivedCategoryFactors.inv.app
      (((RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          ((CochainComplex.KInjectiveResolution.Construction.replacement
            X.toRingedSpace.Modules).obj K)) ≫
      (ModuleCat.restrictScalars x.appTop.hom).mapDerivedCategory.map
        (((RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace).app
          ((CochainComplex.KInjectiveResolution.Construction.replacement
            X.toRingedSpace.Modules).obj K)) ≫
          (RingedSpace.Module.Derived.GlobalSections.functor X.toRingedSpace).map
            (replacementIso K).inv)) :=
    IsIso.comp_isIso' (by infer_instance) hTmap
  have hUmap : IsIso ((ModuleCat.restrictScalars
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategory.map
        (((ModuleCat.restrictScalars x.appTop.hom).mapDerivedCategoryFactors.inv.app
          (((RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
              ((CochainComplex.KInjectiveResolution.Construction.replacement
                X.toRingedSpace.Modules).obj K))) ≫
          (ModuleCat.restrictScalars x.appTop.hom).mapDerivedCategory.map
            (((RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace).app
              ((CochainComplex.KInjectiveResolution.Construction.replacement
                X.toRingedSpace.Modules).obj K)) ≫
              (RingedSpace.Module.Derived.GlobalSections.functor X.toRingedSpace).map
                (replacementIso K).inv))) := by
    apply Functor.map_isIso
  letI : IsIso ((ModuleCat.restrictScalars
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategoryFactors.inv.app
      (((ModuleCat.restrictScalars x.appTop.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement
              X.toRingedSpace.Modules).obj K))) ≫
      (ModuleCat.restrictScalars
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategory.map
        (((ModuleCat.restrictScalars x.appTop.hom).mapDerivedCategoryFactors.inv.app
          (((RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
              ((CochainComplex.KInjectiveResolution.Construction.replacement
                X.toRingedSpace.Modules).obj K))) ≫
          (ModuleCat.restrictScalars x.appTop.hom).mapDerivedCategory.map
            (((RingedSpace.Module.Derived.GlobalSections.unit X.toRingedSpace).app
              ((CochainComplex.KInjectiveResolution.Construction.replacement
                X.toRingedSpace.Modules).obj K)) ≫
              (RingedSpace.Module.Derived.GlobalSections.functor X.toRingedSpace).map
                (replacementIso K).inv))) :=
    IsIso.comp_isIso' (by infer_instance) hUmap
  exact IsIso.comp_isIso'
    ((ModuleCat.restrictScalars
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).mapDerivedCategoryFactors.app
      (((ModuleCat.restrictScalars x.appTop.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((RingedSpace.moduleGlobalSectionsFunctor X.toRingedSpace).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement
              X.toRingedSpace.Modules).obj K)))).isIso_inv
    hUmap

/-- Evaluating `baseSections x` is derived global sections over the base followed by the
canonical restriction of scalars to `A`. -/
theorem baseSections_obj {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A))
    (K : RingedSpace.ModuleDerived X.toRingedSpace) :
    (baseSections x).obj K =
      (ModuleCat.derivedRestrictionOfScalars
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom).obj
          ((Modules.Kunneth.globalSectionsOver x).obj K) := sorry

/-- The functor `K ↦ RΓ(U, Lf^*K)` from `D_QCoh(𝒪_X)` to `D(A)`. -/
noncomputable def pullbackFunctor {A : Type u} [CommRing A] {X U : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A)) (f : U ⟶ X) :
    ModuleDerived.Quasicoherent X ⥤ DerivedCategory (ModuleCat A) :=
  ModuleDerived.Quasicoherent.inclusion X ⋙ Modules.Kunneth.pullbackDerived f ⋙
    baseSections (f ≫ x)

/-- Evaluating `pullbackFunctor x f` gives derived pullback along `f` followed by derived
global sections over `A`. -/
theorem pullbackFunctor_obj {A : Type u} [CommRing A] {X U : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A)) (f : U ⟶ X)
    (K : ModuleDerived.Quasicoherent X) :
    (pullbackFunctor x f).obj K =
      (baseSections (f ≫ x)).obj
        ((Modules.Kunneth.pullbackDerived f).obj
          ((ModuleDerived.Quasicoherent.inclusion X).obj K)) := sorry

/-- The sequential functor diagram whose `n`th term sends `K` to
`RΓ(X, RHom(Lₙ, K))`, regarded in `D(A)`. -/
noncomputable def rHomDiagram {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A))
    [KFlat.HomotopyTensorDescends X.toRingedSpace]
    [KFlat.TensorDescends X.toRingedSpace]
    [KFlat.IsLocalization X.toRingedSpace]
    [MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)]
    (L : ℕᵒᵖ ⥤ RingedSpace.ModuleDerived X.toRingedSpace) :
    ℕ ⥤ (ModuleDerived.Quasicoherent X ⥤ DerivedCategory (ModuleCat A)) :=
  L.rightOp ⋙ MonoidalClosed.internalHom ⋙
    (Functor.whiskeringRight
      (RingedSpace.ModuleDerived X.toRingedSpace)
      (RingedSpace.ModuleDerived X.toRingedSpace)
      (DerivedCategory (ModuleCat A))).obj (baseSections x) ⋙
    (Functor.whiskeringLeft
      (ModuleDerived.Quasicoherent X)
      (RingedSpace.ModuleDerived X.toRingedSpace)
      (DerivedCategory (ModuleCat A))).obj (ModuleDerived.Quasicoherent.inclusion X)

/-- Evaluating `rHomDiagram x L` at `n` and `K` gives derived global sections of the
internal Hom from `Lₙ` to the underlying derived module of `K`. -/
theorem rHomDiagram_obj_obj {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A))
    [KFlat.HomotopyTensorDescends X.toRingedSpace]
    [KFlat.TensorDescends X.toRingedSpace]
    [KFlat.IsLocalization X.toRingedSpace]
    [MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)]
    (L : ℕᵒᵖ ⥤ RingedSpace.ModuleDerived X.toRingedSpace) (n : ℕ)
    (K : ModuleDerived.Quasicoherent X) :
    ((rHomDiagram x L).obj n).obj K =
      (baseSections x).obj
        (((MonoidalClosed.internalHom).obj (Opposite.op (L.obj (Opposite.op n)))).obj
          ((ModuleDerived.Quasicoherent.inclusion X).obj K)) := sorry

/-- The sequential functor diagram whose `n`th term sends `K` to
`RΓ(X, Eₙ ⊗ᴸ K)`, regarded in `D(A)`. -/
noncomputable def tensorDiagram {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A))
    [KFlat.HomotopyTensorDescends X.toRingedSpace]
    [Tensor.Has X.toRingedSpace]
    (E : ℕ ⥤ RingedSpace.ModuleDerived X.toRingedSpace) :
    ℕ ⥤ (ModuleDerived.Quasicoherent X ⥤ DerivedCategory (ModuleCat A)) :=
  E ⋙ Tensor.curried X.toRingedSpace ⋙
    (Functor.whiskeringRight
      (RingedSpace.ModuleDerived X.toRingedSpace)
      (RingedSpace.ModuleDerived X.toRingedSpace)
      (DerivedCategory (ModuleCat A))).obj (baseSections x) ⋙
    (Functor.whiskeringLeft
      (ModuleDerived.Quasicoherent X)
      (RingedSpace.ModuleDerived X.toRingedSpace)
      (DerivedCategory (ModuleCat A))).obj (ModuleDerived.Quasicoherent.inclusion X)

/-- Evaluating `tensorDiagram x E` at `n` and `K` gives derived global sections of
`Eₙ ⊗ᴸ K`. -/
theorem tensorDiagram_obj_obj {A : Type u} [CommRing A] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A))
    [KFlat.HomotopyTensorDescends X.toRingedSpace]
    [Tensor.Has X.toRingedSpace]
    (E : ℕ ⥤ RingedSpace.ModuleDerived X.toRingedSpace) (n : ℕ)
    (K : ModuleDerived.Quasicoherent X) :
    ((tensorDiagram x E).obj n).obj K =
      (baseSections x).obj
        (Tensor.obj (E.obj n)
          ((ModuleDerived.Quasicoherent.inclusion X).obj K)) := sorry

/-- For a flat finitely presented map `f : U ⟶ X`, with `X` finitely presented over `A`,
there is a direct system `E : ℕ ⥤ D(𝒪_X)` of perfect objects such that
`K ↦ RΓ(U, Lf^*K)` is functorially the sequential homotopy colimit of
`K ↦ RΓ(X, Eₙ ⊗ᴸ K)` in `D(A)`. -/
@[stacks 0CRR]
theorem exists_perfect_tensor {A : Type u} [CommRing A] {X U : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A)) (f : U ⟶ X)
    [Scheme.Hom.FinitePresentation x] [Flat f] [Scheme.Hom.FinitePresentation f]
    [KFlat.HomotopyTensorDescends X.toRingedSpace]
    [Tensor.Has X.toRingedSpace] :
    ∃ E : ℕ ⥤ RingedSpace.ModuleDerived X.toRingedSpace,
      (∀ n : ℕ, IsPerfect (E.obj n)) ∧
        Functorial.IsOf
          (tensorDiagram x E) (pullbackFunctor x f) := sorry

/-- For a flat finitely presented map `f : U ⟶ X`, with `X` finitely presented over `A`,
there is an inverse system `L : ℕᵒᵖ ⥤ D(𝒪_X)` of perfect objects such that
`K ↦ RΓ(U, Lf^*K)` is functorially its sequential `RHom` homotopy-colimit presentation
in `D(A)`. -/
@[stacks 0CRR]
theorem exists_perfect_rHom {A : Type u} [CommRing A] {X U : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of A)) (f : U ⟶ X)
    [Scheme.Hom.FinitePresentation x] [Flat f] [Scheme.Hom.FinitePresentation f]
    [KFlat.HomotopyTensorDescends X.toRingedSpace]
    [KFlat.TensorDescends X.toRingedSpace]
    [KFlat.IsLocalization X.toRingedSpace]
    [MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)] :
    ∃ L : ℕᵒᵖ ⥤ RingedSpace.ModuleDerived X.toRingedSpace,
      (∀ n : ℕ, IsPerfect (L.obj (Opposite.op n))) ∧
        Functorial.IsOf
          (rHomDiagram x L) (pullbackFunctor x f) := sorry

end AlgebraicGeometry.Scheme.FlatPullbackSections
