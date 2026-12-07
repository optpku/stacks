module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZero

/-!
# Linear maps of square-zero extensions

Linear maps of coefficient spaces induce residue-compatible morphisms of their
trivial square-zero extensions.
-/

@[expose] public section

open CategoryTheory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

-- Use the algebra stored by `squareZero` when restricting scalars on the explicit carrier.
local instance (priority := 80) squareZeroMapCompositeAlgebra {I : Type u} [AddCommGroup I]
    [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] : Algebra Λ (TrivSqZeroExt k I) :=
  instAlgebra_squareZero

variable {V W U : Type u} [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W] [IsCentralScalar k W] [Module.Finite k W]
  [AddCommGroup U] [Module k U] [Module kᵐᵒᵖ U] [IsCentralScalar k U] [Module.Finite k U]

/-- A linear map of coefficient spaces induces a morphism of square-zero extensions. -/
noncomputable def squareZeroMap (linearMap : V →ₗ[k] W) :
    squareZero Λ k V ⟶ squareZero Λ k W := by
  let hom : algebraHom (squareZero Λ k V) (squareZero Λ k W) :=
    (TrivSqZeroExt.map linearMap).restrictScalars Λ
  have laws : IsLocalHom hom ∧
      (∀ localness : IsLocalHom hom,
        residueCompat (A := squareZero Λ k V) (B := squareZero Λ k W) hom localness =
          residueIsoHom (squareZero Λ k V)) := by
    refine ⟨⟨fun x hx => ?_⟩, ?_⟩
    · apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      have h := TrivSqZeroExt.isUnit_iff_isUnit_fst.mp hx
      change IsUnit (TrivSqZeroExt.map linearMap x).fst at h
      rwa [TrivSqZeroExt.fst_map] at h
    · intro localness
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      change (TrivSqZeroExt.map linearMap x).fst = x.fst
      exact TrivSqZeroExt.fst_map linearMap x
  exact Hom.of hom laws.1 (laws.2 laws.1)

/-- The algebra map induced on square-zero extensions is the standard coefficient map. -/
theorem squareZeroMap_hom (linearMap : V →ₗ[k] W) :
    (squareZeroMap linearMap : squareZero Λ k V ⟶ squareZero Λ k W).hom =
      (TrivSqZeroExt.map linearMap).restrictScalars Λ := rfl

/-- The identity coefficient map induces the identity square-zero morphism. -/
theorem squareZeroMap_id (V : Type u) [AddCommGroup V] [Module k V] [Module kᵐᵒᵖ V] [IsCentralScalar k V] [Module.Finite k V] :
    squareZeroMap (LinearMap.id : V →ₗ[k] V) = 𝟙 (squareZero Λ k V) := by
  apply Hom.ext
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : TrivSqZeroExt k V →ₐ[k] TrivSqZeroExt k V => f x)
    TrivSqZeroExt.map_id

/-- Composition of coefficient maps agrees with composition of square-zero morphisms. -/
theorem squareZeroMap_comp (linearMap : V →ₗ[k] W) (nextMap : W →ₗ[k] U) :
    (squareZeroMap (nextMap.comp linearMap) : squareZero Λ k V ⟶ squareZero Λ k U) =
      squareZeroMap linearMap ≫ squareZeroMap nextMap := by
  apply Hom.ext
  apply AlgHom.ext
  intro x
  exact congrArg (fun f : TrivSqZeroExt k V →ₐ[k] TrivSqZeroExt k U => f x)
    (TrivSqZeroExt.map_comp_map linearMap nextMap)

end ArtinianLocalAlgCat
