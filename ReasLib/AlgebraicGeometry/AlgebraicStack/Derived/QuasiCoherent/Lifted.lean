module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Lifted
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.QuasiCoherent
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Fppf.DerivedUniverseLift
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient

/-!
# The lifted derived category of quasi-coherent modules
-/

@[expose] public section
open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ObjectProperty CategoryTheory.Limits RingedSite.Hom
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicStack
variable {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]

/-- The standard derived-category construction at the larger carrier universe. -/
instance liftedFppfModulesHasDerivedCategory :
    HasDerivedCategory.{u + 2} (LiftedFppfModules X) :=
  HasDerivedCategory.standard (LiftedFppfModules X)

/-- The ambient derived category at the same universe as `QC(X)`. -/
abbrev LiftedModuleDerived := DerivedCategory (LiftedFppfModules X)

/-- Cochain complexes of the actual lifted module sheaves. -/
abbrev LiftedModuleComplex := CochainComplex (LiftedFppfModules X) ℤ

/-- Localization of lifted module complexes at quasi-isomorphisms. -/
abbrev LiftedModuleDerived.localization :
    LiftedModuleComplex X ⥤ LiftedModuleDerived X := DerivedCategory.Q

namespace CoefficientLift

omit [AlgebraicStack X] in
/-- Reuse the finite-limit preservation certificate of the canonical owner. -/
theorem modules_preservesFiniteLimits : PreservesFiniteLimits (modules X) :=
  fppfModuleUniverseLift.preservesFiniteLimits X

omit [AlgebraicStack X] in
/-- Reuse the finite-colimit preservation certificate of the canonical owner. -/
theorem modules_preservesFiniteColimits : PreservesFiniteColimits (modules X) :=
  fppfModuleUniverseLift.preservesFiniteColimits X

/-- Apply the explicit module comparison in every degree, including differentials. -/
def complexes : ModuleComplex X ⥤ LiftedModuleComplex X :=
  (modules X).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The coefficient comparison on the ambient derived categories. -/
def derived : ModuleDerived X ⥤ LiftedModuleDerived X :=
  (modules X).mapDerivedCategory

/-- The derived coefficient lift has the canonical shift comparison. -/
instance derived_commShift : (derived X).CommShift ℤ := by
  change (modules X).mapDerivedCategory.CommShift ℤ
  infer_instance

/-- The ambient coefficient lift preserves distinguished triangles. -/
instance derived_isTriangulated : (derived X).IsTriangulated := by
  change (modules X).mapDerivedCategory.IsTriangulated
  infer_instance

/-- Compatibility with localization of actual cochain complexes. -/
def localizationIso :
    ModuleDerived.localization X ⋙ derived X ≅
      complexes X ⋙ LiftedModuleDerived.localization X :=
  (modules X).mapDerivedCategoryFactors

/-- The canonical homology comparison before localization, natural in the complex. -/
def complexesHomologyIso (n : ℤ) :
    complexes X ⋙ HomologicalComplex.homologyFunctor (LiftedFppfModules X)
        (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor (fppfModules X) (ComplexShape.up ℤ) n ⋙
        modules X :=
  HomologicalComplex.mapHomologyFunctorIso (modules X) n

/-- The canonical cohomology comparison after localization, in every integer degree. -/
def homologyIso (n : ℤ) :
    derived X ⋙ DerivedCategory.homologyFunctor (LiftedFppfModules X) n ≅
      DerivedCategory.homologyFunctor (fppfModules X) n ⋙ modules X :=
  Functor.MapDerivedCategory.homologyFunctorIso (modules X) n

end CoefficientLift

/-- The cohomology-in subcategory for the genuine lifted `LQCoh^{fbc}` property. -/
abbrev LiftedDerivedLQCohFbc := DerivedCategory.CohomologyIn (liftedLqcohFbc X)

/-- Lifted `LQCoh^{fbc}` is a weak Serre class. -/
instance liftedLqcohFbc_isWeakSerreClass : IsWeakSerreClass (liftedLqcohFbc X) := sorry

/-- Cohomology in lifted `LQCoh^{fbc}` is a triangulated subcategory. -/
instance liftedDerivedLQCohFbc_isTriangulated :
    (DerivedCategory.cohomologyIn (liftedLqcohFbc X)).IsTriangulated :=
  inferInstance

/-- The inclusion of the cohomology-in subcategory into the ambient derived category. -/
abbrev LiftedDerivedLQCohFbc.inclusion :
    LiftedDerivedLQCohFbc X ⥤ LiftedModuleDerived X :=
  (DerivedCategory.cohomologyIn (liftedLqcohFbc X)).ι

/-- The actual parasitic cohomology subcategory of lifted `D_LQCoh^{fbc}`. -/
abbrev liftedDerivedParasitic : ObjectProperty (LiftedDerivedLQCohFbc X) :=
  (DerivedCategory.cohomologyIn (liftedParasiticModules X)).inverseImage
    (LiftedDerivedLQCohFbc.inclusion X)

/-- Parasitic cohomology in lifted `D_LQCoh^{fbc}` is triangulated. -/
instance liftedDerivedParasitic_isTriangulated :
    (liftedDerivedParasitic X).IsTriangulated := sorry

/-- The Verdier quotient of lifted locally quasi-coherent flat-base-change cohomology
by parasitic cohomology. -/
abbrev LiftedDerivedQCoh := ObjectProperty.verdierQuotient (liftedDerivedParasitic X)

/-- The canonical localization by parasitic cohomology. -/
abbrev LiftedDerivedQCoh.quotientFunctor :
    LiftedDerivedLQCohFbc X ⥤ LiftedDerivedQCoh X :=
  ObjectProperty.verdierQuotientFunctor (liftedDerivedParasitic X)

namespace CoefficientLift

/-- Coefficient lift preserves the cohomology-in subcategory. -/
theorem derived_mem (K : DerivedLQCohFbc X) :
    DerivedCategory.cohomologyIn (liftedLqcohFbc X) ((derived X).obj K.obj) := by
  intro n
  exact (liftedLqcohFbc X).prop_of_iso ((homologyIso X n).app K.obj).symm
    ((modules_lqcohFbc_iff X _).mpr (K.property n))

/-- Restrict the actual ambient comparison to locally quasi-coherent
flat-base-change cohomology. -/
def lqcoh : DerivedLQCohFbc X ⥤ LiftedDerivedLQCohFbc X :=
  (DerivedCategory.cohomologyIn (liftedLqcohFbc X)).lift
    (DerivedLQCohFbc.inclusion X ⋙ derived X) (derived_mem X)

/-- Restrict the ambient shift comparison to the cohomology-in subcategory. -/
instance lqcoh_commShift : (lqcoh X).CommShift ℤ := by
  unfold lqcoh
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The restricted coefficient lift preserves distinguished triangles. -/
instance lqcoh_isTriangulated : (lqcoh X).IsTriangulated := by
  exact ObjectProperty.isTriangulated_lift
    (DerivedCategory.cohomologyIn (liftedLqcohFbc X))
    (DerivedLQCohFbc.inclusion X ⋙ derived X) (derived_mem X)

/-- The inclusion square is the identity square on ambient objects and maps. -/
def inclusionIso :
    lqcoh X ⋙ LiftedDerivedLQCohFbc.inclusion X ≅
      DerivedLQCohFbc.inclusion X ⋙ derived X := Iso.refl _

/-- Parasitic cohomology is preserved by the specified coefficient comparison. -/
theorem lqcoh_parasitic (K : DerivedLQCohFbc X) (hK : derivedParasitic X K) :
    liftedDerivedParasitic X ((lqcoh X).obj K) := by
  intro n U x hx
  exact ((modules_parasitic_iff X _).mpr (hK n) x hx).of_iso
    ((SheafOfModules.evaluation (liftedFppfRingedSite X).structureSheaf _).mapIso
      ((homologyIso X n).app K.obj))

/-- The specified comparison followed by the lifted quotient inverts the
original cone-defined Verdier system. Only inverses of these specified maps
are used by the localization construction; no objects or equivalences are chosen. -/
theorem quotient_inverts :
    (derivedParasitic X).trW.IsInvertedBy
      (lqcoh X ⋙ LiftedDerivedQCoh.quotientFunctor X) := by
  intro A B f hf
  change IsIso ((LiftedDerivedQCoh.quotientFunctor X).map ((lqcoh X).map f))
  apply CategoryTheory.Localization.inverts _ (liftedDerivedParasitic X).trW
  obtain ⟨Z, g, h, hT, hZ⟩ := hf
  exact ObjectProperty.trW.mk (liftedDerivedParasitic X)
    ((lqcoh X).map_distinguished _ hT) (lqcoh_parasitic X Z hZ)

/-- The actual induced functor on the Verdier quotients. It is a coefficient
lift, with no essential-surjectivity claim or equivalence input. -/
def quotient : DerivedQCoh X ⥤ LiftedDerivedQCoh X :=
  CategoryTheory.Localization.Construction.lift
    (lqcoh X ⋙ LiftedDerivedQCoh.quotientFunctor X) (quotient_inverts X)

/-- The quotient comparison commutes with the two canonical localization functors. -/
def quotientLocalizationIso :
    DerivedQCoh.quotientFunctor X ⋙ quotient X ≅
      lqcoh X ⋙ LiftedDerivedQCoh.quotientFunctor X :=
  eqToIso (CategoryTheory.Localization.Construction.fac
    (lqcoh X ⋙ LiftedDerivedQCoh.quotientFunctor X) (quotient_inverts X))

end CoefficientLift

end AlgebraicGeometry.AlgebraicStack
