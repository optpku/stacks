module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.InternalHom.Functor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.MonoidalLinear
import Mathlib.Tactic.CrossRefAttribute

/-!
# Actual derived duality of perfect complexes

The source-facing comparison uses the actual K-injective sheaf RHom and the fixed K-flat
tensor. Its normalization is evaluation at the class of `1` after the actual derived sections
functor. The characterization by right dualizability remains in `Perfect.Dualizable`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}
variable [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
variable [KFlat.IsLocalization X]

/-- For any closed structure on the canonical derived tensor product, the closed-monoidal
dual of a perfect derived `𝒪_X`-module is perfect. -/
@[stacks 08DQ "dual perfectness"]
theorem IsPerfect.dual
    [MonoidalClosed (ModuleDerived X)]
    {K : ModuleDerived X} (hK : IsPerfect K) :
    IsPerfect (MonoidalClosed.dual K) :=
  isPerfect_of_isRightDualizable hK.isRightDualizable.dual

/-- The structure module placed in degree zero is the canonical derived tensor unit.
Both complex and localization tensor units use this single-complex representative. -/
def singleStructureModuleIsoTensorUnit (X : RingedSpace.{u})
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] :
    (DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf) ≅ 𝟙_ (ModuleDerived X) :=
  DerivedCategory.Q.mapIso
    ((HomologicalComplex.single X.Modules (ComplexShape.up ℤ) 0).mapIso
      (unitIsoTensorUnit X))

/-- Morphisms from the actual tensor unit compute global degree-zero hypercohomology.
The inverse is the unique inverse of the specified derived-section comparison. -/
def unitHomGlobalH0Equiv (T : ModuleDerived X) :
    (𝟙_ (ModuleDerived X) ⟶ T) ≃+ moduleOpenHypercohomology X ⊤ T 0 :=
  (show (𝟙_ (ModuleDerived X) ⟶ T) ≃+
      ((DerivedCategory.singleFunctor X.Modules 0).obj
        (SheafOfModules.unit X.ringCatSheaf) ⟶ T) from
    { toFun := fun s ↦ (singleStructureModuleIsoTensorUnit X).hom ≫ s
      invFun := fun s ↦ (singleStructureModuleIsoTensorUnit X).inv ≫ s
      left_inv := by intro s; simp
      right_inv := by intro s; simp
      map_add' := by intro s t; simp [Preadditive.comp_add] }).trans
    (moduleHomToGlobalHypercohomologyZeroEquiv X T)

@[simp]
theorem unitHomGlobalH0Equiv_apply (T : ModuleDerived X)
    (s : 𝟙_ (ModuleDerived X) ⟶ T) :
    unitHomGlobalH0Equiv T s = moduleHomToGlobalHypercohomologyZero X T
      ((singleStructureModuleIsoTensorUnit X).hom ≫ s) := rfl

section Actual

-- This owner has the actual K-injective target functor and the specified strict evaluation.
local instance actualClosed : MonoidalClosed (ModuleDerived X) := InternalHom.monoidalClosed X

/-- The actual derived dual, computed by the existing K-injective sheaf RHom. -/
abbrev actualPerfectDual (K : ModuleDerived X) : ModuleDerived X :=
  (InternalHom.targetFunctor X K).obj (𝟙_ (ModuleDerived X))

/-- The actual K-injective derived dual of a perfect complex is perfect. -/
theorem IsPerfect.actualPerfectDual_isPerfect
    {K : ModuleDerived X} (hK : IsPerfect K) : IsPerfect (actualPerfectDual K) :=
  hK.dual

/-- The specified tensor-to-actual-RHom map of Stacks 08DQ. -/
def actualPerfectTensorHomComparison (K M : ModuleDerived X) :
    M ⊗ actualPerfectDual K ⟶ (InternalHom.targetFunctor X K).obj M :=
  MonoidalClosed.Dual.tensorComparison K M

/-- Perfectness makes this particular tensor-to-RHom comparison invertible. -/
theorem IsPerfect.actualPerfectTensorHomComparison_isIso
    {K : ModuleDerived X} (hK : IsPerfect K) (M : ModuleDerived X) :
    IsIso (actualPerfectTensorHomComparison K M) :=
  hK.isRightDualizable.isIso_tensorComparison M

/-- The tensor-to-actual-RHom map is natural in its target. -/
theorem actualPerfectTensorHomComparison_naturality
    (K : ModuleDerived X) {M N : ModuleDerived X} (f : M ⟶ N) :
    (f ▷ actualPerfectDual K) ≫ actualPerfectTensorHomComparison K N =
      actualPerfectTensorHomComparison K M ≫ (InternalHom.targetFunctor X K).map f := by
  have h := MonoidalClosed.Dual.tensorComparison_natural K f
  rw [tensorHom_id] at h
  exact h

/-- The natural tensor-to-RHom isomorphism uses only inverses of the displayed components. -/
def IsPerfect.actualPerfectTensorHomIso
    {K : ModuleDerived X} (hK : IsPerfect K) :
    tensorRight (actualPerfectDual K) ≅ InternalHom.targetFunctor X K :=
  NatIso.ofComponents
    (fun M ↦ by
      letI : IsIso (actualPerfectTensorHomComparison K M) :=
        hK.actualPerfectTensorHomComparison_isIso M
      exact asIso (actualPerfectTensorHomComparison K M))
    (by
      intro M N f
      change (f ▷ actualPerfectDual K) ≫ actualPerfectTensorHomComparison K N =
        actualPerfectTensorHomComparison K M ≫ (InternalHom.targetFunctor X K).map f
      exact actualPerfectTensorHomComparison_naturality K f)

/-- The map on unit morphisms is explicitly uncurrying through actual evaluation. -/
def actualPerfectHomComparison (K M : ModuleDerived X)
    (s : 𝟙_ (ModuleDerived X) ⟶ M ⊗ actualPerfectDual K) : K ⟶ M :=
  (ρ_ K).inv ≫ K ◁ (s ≫ actualPerfectTensorHomComparison K M) ≫
    InternalHom.tensorEvaluation X K M

/-- The chosen closed owner has the displayed evaluation, so its categorical comparison
is exactly the actual evaluation map above. -/
theorem actualPerfectHomComparison_eq (K M : ModuleDerived X)
    (s : 𝟙_ (ModuleDerived X) ⟶ M ⊗ actualPerfectDual K) :
    actualPerfectHomComparison K M s = MonoidalClosed.Dual.homComparison K M s := by
  change _ = (ρ_ K).inv ≫
    (K ◁ (s ≫ actualPerfectTensorHomComparison K M) ≫
      (InternalHom.tensorAdjunction X K).counit.app M)
  rw [InternalHom.tensorAdjunction_counit]
  rfl

/-- The actual evaluation comparison is additive. -/
def actualPerfectHomComparisonHom (K M : ModuleDerived X) :
    AddCommGrpCat.of (𝟙_ (ModuleDerived X) ⟶ M ⊗ actualPerfectDual K) ⟶
      AddCommGrpCat.of (K ⟶ M) :=
  MonoidalClosed.Dual.homComparisonAddCommGrpHom K M

/-- The displayed evaluation comparison is bijective for perfect `K`. -/
theorem IsPerfect.actualPerfectHomComparisonHom_isIso
    {K : ModuleDerived X} (hK : IsPerfect K) (M : ModuleDerived X) :
    IsIso (actualPerfectHomComparisonHom K M) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (hK.isRightDualizable.homComparison_bijective M)

/-- The natural additive Hom--global-`H⁰` comparison for the actual tensor and actual RHom.
Both inverses are inverses of fixed, named comparison morphisms (D1), with no chosen objects
or unrelated closed structure in the public type. -/
def IsPerfect.actualPerfectGlobalH0Equiv
    {K : ModuleDerived X} (hK : IsPerfect K) (M : ModuleDerived X) :
    moduleOpenHypercohomology X ⊤ (M ⊗ actualPerfectDual K) 0 ≃+ (K ⟶ M) := by
  letI := hK.actualPerfectHomComparisonHom_isIso M
  exact (unitHomGlobalH0Equiv (M ⊗ actualPerfectDual K)).symm.trans
    (Iso.addCommGroupIsoToAddEquiv (asIso (actualPerfectHomComparisonHom K M)))

/-- Normalization fixes the comparison on the class of each actual unit morphism. -/
@[simp]
theorem IsPerfect.actualPerfectGlobalH0Equiv_normalization
    {K : ModuleDerived X} (hK : IsPerfect K) (M : ModuleDerived X)
    (s : 𝟙_ (ModuleDerived X) ⟶ M ⊗ actualPerfectDual K) :
    hK.actualPerfectGlobalH0Equiv M
      (moduleHomToGlobalHypercohomologyZero X _
        ((singleStructureModuleIsoTensorUnit X).hom ≫ s)) =
      actualPerfectHomComparison K M s := by
  rw [actualPerfectHomComparison_eq]
  change (MonoidalClosed.Dual.homComparison K M)
    ((unitHomGlobalH0Equiv _).symm ((unitHomGlobalH0Equiv _) s)) = _
  rw [AddEquiv.symm_apply_apply]

/-- The comparison is natural in the coefficient complex `M`. -/
theorem IsPerfect.actualPerfectGlobalH0Equiv_naturality
    {K : ModuleDerived X} (hK : IsPerfect K) {M N : ModuleDerived X} (f : M ⟶ N)
    (a : moduleOpenHypercohomology X ⊤ (M ⊗ actualPerfectDual K) 0) :
    hK.actualPerfectGlobalH0Equiv N
      (((DerivedCategory.homologyFunctor _ 0).map
        ((moduleDerivedSectionsAtOpen X ⊤).map (f ▷ actualPerfectDual K))).hom a) =
      hK.actualPerfectGlobalH0Equiv M a ≫ f := by
  obtain ⟨s, rfl⟩ := (unitHomGlobalH0Equiv (M ⊗ actualPerfectDual K)).surjective a
  rw [unitHomGlobalH0Equiv_apply,
    ← moduleHomToGlobalHypercohomologyZero_naturality]
  rw [Category.assoc, hK.actualPerfectGlobalH0Equiv_normalization,
    hK.actualPerfectGlobalH0Equiv_normalization,
    actualPerfectHomComparison_eq, actualPerfectHomComparison_eq]
  have h := MonoidalClosed.Dual.homComparison_natural_apply K f s
  rw [tensorHom_id] at h
  exact h

end Actual

/-- The source-facing form of duality includes the actual global hypercohomology group.
The additive equivalences are natural in `M` and are normalized by the explicit comparison
from unit morphisms to `H⁰ RΓ`. Thus they identify the categorical `homComparison` with
the isomorphism of Stacks 08DQ(4). This proposition does not select equivalence data from
an unproved existence theorem. -/
@[stacks 08DQ "global hypercohomology/Hom comparison"]
theorem IsPerfect.globalHypercohomologyZero_duality
    {K : ModuleDerived X} (hK : IsPerfect K) :
    letI := InternalHom.monoidalClosed X
    ∃ e : ∀ M : ModuleDerived X,
        moduleOpenHypercohomology X ⊤ (M ⊗ MonoidalClosed.dual K) 0 ≃+ (K ⟶ M),
      (∀ (M : ModuleDerived X) (s : 𝟙_ (ModuleDerived X) ⟶
          M ⊗ MonoidalClosed.dual K),
        e M (moduleHomToGlobalHypercohomologyZero X _
          ((singleStructureModuleIsoTensorUnit X).hom ≫ s)) =
            MonoidalClosed.Dual.homComparison K M s) ∧
      (∀ (M N : ModuleDerived X) (f : M ⟶ N)
          (a : moduleOpenHypercohomology X ⊤ (M ⊗ MonoidalClosed.dual K) 0),
        e N (((DerivedCategory.homologyFunctor _ 0).map
          ((moduleDerivedSectionsAtOpen X ⊤).map (f ▷ MonoidalClosed.dual K))).hom a) =
            e M a ≫ f) := by
  letI := InternalHom.monoidalClosed X
  refine ⟨fun M ↦ hK.actualPerfectGlobalH0Equiv M, ?_, ?_⟩
  · intro M s
    exact (hK.actualPerfectGlobalH0Equiv_normalization M s).trans
      (actualPerfectHomComparison_eq K M s)
  · intro M N f a
    exact hK.actualPerfectGlobalH0Equiv_naturality f a

end AlgebraicGeometry.RingedSpace.ModuleDerived
