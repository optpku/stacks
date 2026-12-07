module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FiniteTypeGeneration

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- Finite local generating families give the uniform countable bound. No Noetherian
hypothesis is needed for this implication. -/
theorem isKappaGenerated_aleph0_of_isFiniteType (ℱ : X.Modules) [ℱ.IsFiniteType] :
    ℱ.IsKappaGenerated Cardinal.aleph0 := by
  obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData ℱ
  refine ⟨q, fun i => ?_⟩
  letI := hq.isFiniteType i
  exact Cardinal.mk_lt_aleph0.le

/-- The quasi-coherent subobjects of `ℱ` that are `κ`-generated. -/
def kappaGeneratedQuasiCoherentSubobjects
    (κ : Cardinal.{u}) (ℱ : X.Modules) : Set (Subobject ℱ) :=
  { G | ((G : X.Modules)).IsQuasicoherent ∧ ((G : X.Modules)).IsKappaGenerated κ }

/-- A subobject belongs to `kappaGeneratedQuasiCoherentSubobjects κ ℱ` exactly when its
underlying module is quasi-coherent and `κ`-generated. -/
@[simp] theorem mem_kappaGeneratedQuasiCoherentSubobjects
    (κ : Cardinal.{u}) (ℱ : X.Modules) (G : Subobject ℱ) :
    G ∈ kappaGeneratedQuasiCoherentSubobjects κ ℱ ↔
      ((G : X.Modules)).IsQuasicoherent ∧ ((G : X.Modules)).IsKappaGenerated κ :=
  Iff.rfl

/-- Every scheme admits a cardinal that uniformly bounds a directed, exhaustive family of
quasi-coherent generated subobjects of each quasi-coherent module. -/
theorem exists_cardinal_kappaGeneratedQuasiCoherentSubobjects_isDirectedColimit
    (X : Scheme.{u}) :
    ∃ κ : Cardinal.{u},
      ∀ (ℱ : X.Modules), ℱ.IsQuasicoherent →
        DirectedOn (· ≤ ·) (kappaGeneratedQuasiCoherentSubobjects κ ℱ) ∧
          IsLUB (kappaGeneratedQuasiCoherentSubobjects κ ℱ) (⊤ : Subobject ℱ) := sorry

/-- Finite-type quasi-coherent subobjects are countably generated.
This records a uniform bound without choosing generators. -/
theorem finiteTypeQuasiCoherentSubobjects_le_aleph0
    (ℱ : X.Modules) :
    finiteTypeQuasiCoherentSubobjects ℱ ⊆
      kappaGeneratedQuasiCoherentSubobjects Cardinal.aleph0 ℱ := by
  intro G hG
  letI := hG.2
  exact ⟨hG.1, isKappaGenerated_aleph0_of_isFiniteType (G : X.Modules)⟩

end AlgebraicGeometry.Scheme.Modules

end
