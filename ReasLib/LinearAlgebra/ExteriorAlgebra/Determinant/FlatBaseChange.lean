module

public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Basic
public import ReasLib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.Submodule

@[expose] public section

/-!
# A kernel presentation for determinant base change

The annihilator determinant is the kernel of the action map into
`Hom(M, ExteriorAlgebra R M)`. For finitely presented `M`, localization of this Hom
is supplied by Mathlib's `Module.FinitePresentation.isLocalizedModule_mapExtendScalars`.
This presentation is the starting point for comparing the determinant with its localization.
-/

namespace Module.Determinant

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The action map whose kernel is the annihilator determinant. -/
def actionHom : ExteriorAlgebra R M →ₗ[R] M →ₗ[R] ExteriorAlgebra R M where
  toFun x := (LinearMap.mulRight R x).comp (ExteriorAlgebra.ι R)
  map_add' x y := by ext m; simp [mul_add]
  map_smul' r x := by ext m; simp

@[simp]
theorem actionHom_apply (x : ExteriorAlgebra R M) (m : M) :
    actionHom x m = ExteriorAlgebra.ι R m * x := rfl

/-- A single kernel, rather than an infinite intersection, presents the determinant. -/
theorem actionHom_ker : (actionHom (R := R) (M := M)).ker = submodule R M := by
  ext x
  simp only [submodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

section Localization

open scoped TensorProduct

variable {A N : Type*} [CommRing A] [Algebra R A]
variable [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
variable (S : Submonoid R) [IsLocalization S A]
variable (f : M →ₗ[R] N) [IsLocalizedModule S f]

local instance : Algebra R (ExteriorAlgebra A N) :=
  Algebra.compHom (ExteriorAlgebra A N) (algebraMap R A)
local instance : IsScalarTower R A (ExteriorAlgebra A N) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The exterior-algebra map induced by a localization map on generators. -/
noncomputable def exteriorLocalizationMap : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra A N :=
  ExteriorAlgebra.lift R ⟨((ExteriorAlgebra.ι A).restrictScalars R).comp f,
    fun m ↦ ExteriorAlgebra.ι_sq_zero (f m)⟩

@[simp]
theorem exteriorLocalizationMap_ι (m : M) :
    exteriorLocalizationMap (A := A) f (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι A (f m) := by
  simp [exteriorLocalizationMap]

/-- Exterior algebra takes a module localization to a module localization. -/
theorem exteriorLocalizationMap_isLocalizedModule :
    IsLocalizedModule S (exteriorLocalizationMap (A := A) f).toLinearMap := by
  apply (isLocalizedModule_iff_isBaseChange S A _).mpr
  apply IsBaseChange.of_equiv (IsLocalizedModule.isBaseChange S A f).exteriorAlgebraEquiv.toLinearEquiv
  intro x
  change (IsLocalizedModule.isBaseChange S A f).exteriorAlgebraEquiv (1 ⊗ₜ[R] x) = _
  simp [IsBaseChange.exteriorAlgebraEquiv, exteriorLocalizationMap]

attribute [local instance] exteriorLocalizationMap_isLocalizedModule

/-- Localization of the action map is the same multiplication action over the localized ring. -/
theorem localized_actionHom [Module.FinitePresentation R M] :
    IsLocalizedModule.map S (exteriorLocalizationMap (A := A) f).toLinearMap
      (IsLocalizedModule.mapExtendScalars S f (exteriorLocalizationMap (A := A) f).toLinearMap A)
      (actionHom (R := R) (M := M)) =
        (actionHom (R := A) (M := N)).restrictScalars R := by
  apply IsLocalizedModule.linearMap_ext S (exteriorLocalizationMap (A := A) f).toLinearMap
    (IsLocalizedModule.mapExtendScalars S f (exteriorLocalizationMap (A := A) f).toLinearMap A)
  apply LinearMap.ext
  intro x
  apply (IsLocalizedModule.isBaseChange S A f).algHom_ext
  intro m
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    IsLocalizedModule.map_apply]
  change IsLocalizedModule.map S f (exteriorLocalizationMap (A := A) f).toLinearMap
    (actionHom x) (f m) = ExteriorAlgebra.ι A (f m) * exteriorLocalizationMap (A := A) f x
  rw [IsLocalizedModule.map_apply]
  simp [actionHom_apply]

include S in
/-- The exterior localization map preserves the annihilator condition. -/
theorem exteriorLocalizationMap_mem (x : submodule R M) :
    exteriorLocalizationMap (A := A) f x ∈ submodule A N := by
  apply (Submodule.mem_iInf _).mpr
  intro n
  change ExteriorAlgebra.ι A n * exteriorLocalizationMap (A := A) f x = 0
  refine (IsLocalizedModule.isBaseChange S A f).inductionOn n
    (fun n ↦ ExteriorAlgebra.ι A n * exteriorLocalizationMap (A := A) f x = 0)
    ?_ ?_ ?_ ?_
  · simp
  · intro m
    have hx : ExteriorAlgebra.ι R m * (x : ExteriorAlgebra R M) = 0 :=
      (Submodule.mem_iInf _).mp x.property m
    simpa only [map_mul, exteriorLocalizationMap_ι, map_zero] using
      congrArg (exteriorLocalizationMap (A := A) f) hx
  · intro a n hn
    simp only [map_smul, smul_mul_assoc, hn, smul_zero]
  · intro n n' hn hn'
    simp only [map_add, add_mul, hn, hn', add_zero]

/-- The canonical restricted exterior map on determinant submodules. -/
noncomputable def determinantLocalizationMap :
    submodule R M →ₗ[R] submodule A N :=
  ((exteriorLocalizationMap (A := A) f).toLinearMap.comp (ι R M)).codRestrict
    ((submodule A N).restrictScalars R) (exteriorLocalizationMap_mem (A := A) S f)

@[simp]
theorem determinantLocalizationMap_coe
    (x : submodule R M) :
    (determinantLocalizationMap (A := A) S f x : ExteriorAlgebra A N) =
      exteriorLocalizationMap (A := A) f x := rfl

/-- The canonical determinant localization map is a localization, proved via its kernel
presentation and localization of Hom for finitely presented modules. -/
theorem determinantLocalizationMap_isLocalizedModule [Module.FinitePresentation R M] :
    IsLocalizedModule S (determinantLocalizationMap (A := A) S f) := by
  let g := (exteriorLocalizationMap (A := A) f).toLinearMap
  let k := IsLocalizedModule.mapExtendScalars S f g A
  have hker : (IsLocalizedModule.map S g k (actionHom (R := R) (M := M))).ker =
      (submodule A N).restrictScalars R := by
    rw [localized_actionHom (A := A) S f]
    exact congrArg (Submodule.restrictScalars R) (actionHom_ker (R := A) (M := N))
  let e₁ : submodule R M ≃ₗ[R] (actionHom (R := R) (M := M)).ker :=
    LinearEquiv.ofEq _ _ actionHom_ker.symm
  let e₂ : (IsLocalizedModule.map S g k (actionHom (R := R) (M := M))).ker ≃ₗ[R]
      submodule A N := LinearEquiv.ofEq _ _ hker
  haveI : IsLocalizedModule S (LinearMap.toKerIsLocalized S g k
      (actionHom (R := R) (M := M))) :=
    LinearMap.toKerLocalized_isLocalizedModule A S g k _
  haveI := IsLocalizedModule.of_linearEquiv_right S
    (LinearMap.toKerIsLocalized S g k (actionHom (R := R) (M := M))) e₁
  convert IsLocalizedModule.of_linearEquiv S
    ((LinearMap.toKerIsLocalized S g k (actionHom (R := R) (M := M))).comp e₁.toLinearMap) e₂ using 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

end Localization

end Module.Determinant
