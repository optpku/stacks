module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Underlying
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.UnderlyingComparison
public import ReasLib.CategoryTheory.Sites.GlobalSections.RightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.Topology.Sheaf.GlobalSections.ConstantInteger
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSiteTensorUnit
public import ReasLib.Algebra.Homology.Embedding.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open AlgebraicGeometry RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.LogarithmicForms

/-- The unbounded derived global-sections functor on additive sheaves is additive. -/
theorem derivedGlobalSections_additive (X : Scheme.{u}) :
    (Functor.RightDerived.Homotopy.functor
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).Additive := sorry

/-- Additive global sections have pointwise right-derived values at quasi-isomorphisms. -/
theorem derivedGlobalSections_hasPointwiseRightDerived (X : Scheme.{u}) :
    (Functor.Homotopy.toDerived
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).HasPointwiseRightDerivedFunctor
        (HomotopyCategory.quasiIso
          (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (up ℤ)) := sorry

attribute [instance] derivedGlobalSections_additive derivedGlobalSections_hasPointwiseRightDerived

end AlgebraicGeometry.Scheme.DeRham.LogarithmicForms

namespace AlgebraicGeometry.Scheme.DeRham.ClassRepresentative

-- Local instance justification (defeq pin): the coefficient localization is the same canonical module-sheaf presentation used by CanonicalAction.unitObject and DerivedPushforward.derivedComplex.
attribute [local instance] SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Forgetting coefficients induces an exact functor to the standard derived category of
additive sheaves on the same space. -/
noncomputable abbrev additiveForget :
    RingedSite.Hom.ModuleDerived.{u} (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) ⥤
      DerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  (RingedSite.Hom.underlyingAbelianSheafFunctor.{u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).mapDerivedCategory

/-- The constant integer sheaf placed in degree zero in the additive derived category. -/
noncomputable abbrev integerObject (X : Scheme.{u}) :=
  (DerivedCategory.singleFunctor
    (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).obj
      (TopCat.Sheaf.constantIntegerSheaf X)

/-- The localization of the actual additive relative de Rham complex extended by zero. -/
noncomputable abbrev additiveObject :
    DerivedCategory (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  DerivedCategory.Q.obj ((LogarithmicForms.additiveComplex f).extend embeddingUpNat)

/-- Exact forgetting commutes with the localization and extension of the de Rham complex. -/
noncomputable def additiveComplexIso :
    (additiveForget f).obj (DerivedPushforward.derivedComplex f) ≅ additiveObject f :=
  let M := RingedSpace.DeRham.Modules f.toLRSHom.toShHom
  let F := RingedSite.Hom.underlyingAbelianSheafFunctor.{u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)
  let N := RingedSpace.DeRham.complex f.toLRSHom.toShHom
  let K := N.extend embeddingUpNat
  (additiveForget f).mapIso ((DerivedCategory.quotientCompQhIso M).app K) ≪≫
    F.mapDerivedCategoryFactors.app K ≪≫
      DerivedCategory.Q.mapIso (embeddingUpNat.mapAppIso F N)

/-- The forgotten coefficient unit is the additive derived single of its underlying sheaf. -/
noncomputable def coefficientUnitIso :
    (additiveForget f).obj (CanonicalAction.unitObject f) ≅
      (DerivedCategory.singleFunctor
        (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) 0).obj
          ((RingedSite.Hom.underlyingAbelianSheafFunctor.{u}
            (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).obj
              (𝟙_ (RingedSpace.DeRham.Modules f.toLRSHom.toShHom))) :=
  let M := RingedSpace.DeRham.Modules f.toLRSHom.toShHom
  let F := RingedSite.Hom.underlyingAbelianSheafFunctor.{u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)
  (additiveForget f).mapIso
    ((DerivedCategory.quotientCompQhIso M).app (CanonicalAction.unitComplex f) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ M 0).app (𝟙_ M)).symm) ≪≫
    (F.mapDerivedCategorySingleFunctor 0).app (𝟙_ M)

/-- The integer unit sends the constant integer one to the coefficient section one. -/
noncomputable def integerUnit :
    integerObject X ⟶ (additiveForget f).obj (CanonicalAction.unitObject f) :=
  let J := Opens.grothendieckTopology X
  let O := RingedSpace.DeRham.coefficients f.toLRSHom.toShHom
  let F := RingedSite.Hom.underlyingAbelianSheafFunctor.{u}
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)
  let oneMap := (TopCat.Sheaf.constantIntegerHomEquivTopSection X
    (F.obj (SheafOfModules.RingedSite.unitModule J O))).symm
      (1 : O.obj.obj (Opposite.op (⊤ : X.Opens)))
  (DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat.{u}) 0).map
    (oneMap ≫ F.map (SheafOfModules.RingedSite.unitIsoTensorUnit (J := J) (𝒪 := O)).hom) ≫
      (coefficientUnitIso f).inv

/-- A de Rham class gives its shifted additive representative by evaluation on the unit. -/
noncomputable def map (n : ℤ) (ξ : cohomology f n) :
    ShiftedHom (integerObject X) (additiveObject f) n :=
  integerUnit f ≫ (additiveForget f).map (CanonicalAction.unitClass f n ξ) ≫
    ((additiveForget f).commShiftIso n).hom.app (DerivedPushforward.derivedComplex f) ≫
      (additiveComplexIso f).hom⟦n⟧'

/-- Evaluation on the integer unit preserves addition of de Rham classes. -/
theorem map_add (n : ℤ) (ξ η : cohomology f n) :
    map f n (ξ + η) = map f n ξ + map f n η := by
  -- Match the derived-global-sections shift fixed by `CanonicalAction.map`.
  letI := CanonicalAction.globalSections_hasPointwiseRightDerived f
  letI := CanonicalAction.globalCommShift f
  let L := SheafOfModules.RingedSite.DifferentialGradedModule.DerivedCategory.Qh (deRhamDGA f)
  let W := SheafOfModules.RingedSite.DifferentialGradedModule.Homotopy.quasiIso (deRhamDGA f)
  -- The additive homotopy forgetful functor descends through the fixed localization.
  letI : (ClassAction.forget f).Additive :=
    (Localization.functor_additive_iff L W (ClassAction.forget f)).2
      (Functor.additive_of_iso (Localization.fac (ClassAction.forgetHomotopy f)
        (ClassAction.forgetHomotopy_inverts f) L).symm)
  have h : ClassAction.dgLift f n (ξ + η) =
      ClassAction.dgLift f n ξ + ClassAction.dgLift f n η := by
    change (ClassAction.classEquiv f n) (ULift.up ξ + ULift.up η) = _
    exact _root_.map_add (ClassAction.classEquiv f n) _ _
  simp only [map, CanonicalAction.unitClass, CanonicalAction.map, ClassAction.map, h,
    Functor.shiftedHomMap, ShiftedHom.map, Functor.map_add,
    Preadditive.comp_add, Preadditive.add_comp]

/-- Evaluation on the integer unit identifies de Rham cohomology with additive representatives. -/
theorem map_bijective (n : ℤ) : Function.Bijective (map f n) := sorry

/-- The fixed realization map, bundled as an additive homomorphism. -/
noncomputable def mapAddHom (n : ℤ) :
    cohomology f n →+ ShiftedHom (integerObject X) (additiveObject f) n :=
  AddMonoidHom.mk' (map f n) (map_add f n)

/-- The fixed additive realization morphism. The universe lift places its source in the
same additive-group category as the derived morphism group. -/
noncomputable def mapMorphism (n : ℤ) :
    AddCommGrpCat.of (ULift.{u + 1, u} (cohomology f n)) ⟶
      AddCommGrpCat.of (ShiftedHom (integerObject X) (additiveObject f) n) :=
  AddCommGrpCat.ofHom
    { toFun := fun ξ ↦ map f n ξ.down
      map_zero' := (mapAddHom f n).map_zero
      map_add' := fun ξ η ↦ map_add f n ξ.down η.down }

/-- Invertibility of the fixed realization morphism is precisely the existing
realization-bijectivity obligation, with a harmless universe lift. -/
theorem mapMorphism_isIso (n : ℤ) : IsIso (mapMorphism f n) := by
  apply (ConcreteCategory.isIso_iff_bijective (mapMorphism f n)).2
  exact (map_bijective f n).comp (Equiv.ulift.bijective)

-- The comparison uses the same coefficient-module presentation and sections structures
-- as the de Rham cohomology object.
attribute [local instance] moduleGlobalSectionsFunctor_additive
  moduleGlobalSectionsAdditiveFunctor_additive moduleGlobalSectionsToDerived_hasRightDerivedFunctor
  moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor

/-- The comparison from additive de Rham hypercohomology to the underlying additive group
of coefficient-module de Rham cohomology. -/
def forgetCohomologyComparison (f : X ⟶ S) (degree : ℤ) :
    Functor.RightDerived.Homotopy.cochainCohomology
      (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})
      ((LogarithmicForms.additiveComplex f).extend embeddingUpNat) degree ⟶
      (forget₂ (ModuleCat.{u} (coefficientRing f)) AddCommGrpCat.{u}).obj
        (cohomology f degree) :=
  let site := RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom
  let forget := forget₂ (ModuleCat.{u} (coefficientRing f)) AddCommGrpCat.{u}
  let complex := (RingedSpace.DeRham.complex f.toLRSHom.toShHom).extend embeddingUpNat
  let derived := DerivedCategory.Q.obj complex
  (DerivedCategory.homologyFunctor AddCommGrpCat.{u} degree).map
    ((Functor.RightDerived.Homotopy.functor
        (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u})).map
      (DerivedCategory.Q.map
        (embeddingUpNat.mapAppIso (underlyingAbelianSheafFunctor.{u} site)
          (RingedSpace.DeRham.complex f.toLRSHom.toShHom)).inv ≫
        (underlyingAbelianSheafFunctor.{u} site).mapDerivedCategoryFactors.inv.app complex) ≫
      (ModuleSections.globalAppIso.{u} site derived).inv ≫
        (RingedSite.Hom.ModuleSections.globalModuleForgetComparison.{u}
          (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).app derived) ≫
    (Functor.MapDerivedCategory.homologyIso forget
      ((moduleDerivedGlobalSections.{u} site).obj derived) degree).hom

/-- Recover a representative by derived evaluation at the integer section `1`, followed
by the forward coefficient-forgetting comparison. No inverse of `mapMorphism` is used. -/
noncomputable def inverseAddHom (n : ℤ) :
    ShiftedHom (integerObject X) (additiveObject f) n →+ cohomology f n :=
  (forgetCohomologyComparison f n).hom.comp
    (Sheaf.derivedIntegerEvaluation (Opens.grothendieckTopology X) (additiveObject f) n)

/-- The explicit recovery formula for an additive de Rham representative. -/
noncomputable def inverse (n : ℤ) :
    ShiftedHom (integerObject X) (additiveObject f) n → cohomology f n :=
  inverseAddHom f n

/-- The recovery function evaluates the representative on `1` and applies the forward
coefficient comparison, in every integer degree. -/
theorem inverse_apply (n : ℤ) (φ : ShiftedHom (integerObject X) (additiveObject f) n) :
    inverse f n φ = (forgetCohomologyComparison f n).hom
      (Sheaf.derivedIntegerEvaluation (Opens.grothendieckTopology X) (additiveObject f) n φ) := rfl

/-- Recovering the representative of a de Rham class returns that class.
This is the compatibility of evaluation at `1` with the specified regular DG-module lift. -/
theorem inverse_map (n : ℤ) (ξ : cohomology f n) :
    inverse f n (map f n ξ) = ξ := sorry

/-- Every additive representative is realized by its recovered de Rham class. -/
theorem map_inverse (n : ℤ) (φ : ShiftedHom (integerObject X) (additiveObject f) n) :
    map f n (inverse f n φ) = φ := by
  obtain ⟨ξ, rfl⟩ := (map_bijective f n).surjective φ
  rw [inverse_map]

/-- Recovering additive representatives preserves addition. -/
theorem inverse_add (n : ℤ)
    (φ ψ : ShiftedHom (integerObject X) (additiveObject f) n) :
    inverse f n (φ + ψ) = inverse f n φ + inverse f n ψ :=
  (inverseAddHom f n).map_add φ ψ

/-- Recovering the zero representative gives the zero de Rham class. -/
@[simp]
theorem inverse_zero (n : ℤ) : inverse f n 0 = 0 :=
  (inverseAddHom f n).map_zero

/-- Recovery commutes with additive inverses in every integer degree. -/
@[simp]
theorem inverse_neg (n : ℤ)
    (φ : ShiftedHom (integerObject X) (additiveObject f) n) :
    inverse f n (-φ) = -inverse f n φ :=
  (inverseAddHom f n).map_neg φ

/-- Recovery commutes with subtraction of additive representatives. -/
theorem inverse_sub (n : ℤ)
    (φ ψ : ShiftedHom (integerObject X) (additiveObject f) n) :
    inverse f n (φ - ψ) = inverse f n φ - inverse f n ψ :=
  (inverseAddHom f n).map_sub φ ψ

/-- The specified realization isomorphism has the explicit recovery map as its inverse.
Its two data fields are supplied independently of the inverse-law proofs. -/
noncomputable def mapIso (n : ℤ) :
    AddCommGrpCat.of (ULift.{u + 1, u} (cohomology f n)) ≅
      AddCommGrpCat.of (ShiftedHom (integerObject X) (additiveObject f) n) where
  hom := mapMorphism f n
  inv := AddCommGrpCat.ofHom
    ((AddEquiv.ulift : ULift.{u + 1, u} (cohomology f n) ≃+ cohomology f n).symm.toAddMonoidHom.comp
      (inverseAddHom f n))
  hom_inv_id := by
    apply ConcreteCategory.hom_ext
    intro ξ
    change ULift.up (inverse f n (map f n ξ.down)) = ξ
    exact congrArg ULift.up (inverse_map f n ξ.down)
  inv_hom_id := by
    apply ConcreteCategory.hom_ext
    intro φ
    exact map_inverse f n φ

end AlgebraicGeometry.Scheme.DeRham.ClassRepresentative
