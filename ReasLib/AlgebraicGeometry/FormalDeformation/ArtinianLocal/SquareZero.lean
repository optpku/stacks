module

public import ReasLib.Algebra.Module.CommOpposite
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue

/-!
# Square-zero extensions `k[I]` in `ArtinianLocalAlgCat`

For a finite `k`-module `I`, the trivial square-zero extension `TrivSqZeroExt k I` bundles
as the object `k[I]` of `C_Λ`, together with the canonical projection onto the residue field
`k`.
-/

@[expose] public section

open CategoryTheory IsLocalRing TrivSqZeroExt

universe u

namespace ArtinianLocalAlgCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- The trivial square-zero extension is a `Λ`-algebra via the composite `Λ → k → k[I]`.
This is an explicit choice: its multiplication-based scalar action
need not be definitionally equal to the componentwise action of `TrivSqZeroExt.algebra'`. -/
def instAlgebra_squareZero {I : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] :
    Algebra Λ (TrivSqZeroExt k I) :=
  RingHom.toAlgebra ((algebraMap k (TrivSqZeroExt k I)).comp (algebraMap Λ k))

-- Keep the explicit composite algebra instance local to this file.
local instance (priority := 80) squareZeroCompositeAlgebra {I : Type u} [AddCommGroup I] [Module k I]
    [Module kᵐᵒᵖ I] [IsCentralScalar k I] : Algebra Λ (TrivSqZeroExt k I) :=
  instAlgebra_squareZero

/-- The tower `Λ → k → TrivSqZeroExt k I`. -/
instance instIsScalarTower_squareZero {I : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] :
    IsScalarTower Λ k (TrivSqZeroExt k I) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- The trivial square-zero extension of a module over a field is a local ring. -/
instance instIsLocalRing_squareZero {I : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] :
    IsLocalRing (TrivSqZeroExt k I) where
  isUnit_or_isUnit_of_add_one h := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst h) with h | h
    · exact Or.inl (isUnit_iff_isUnit_fst.mpr h)
    · exact Or.inr (isUnit_iff_isUnit_fst.mpr h)

/-- The trivial square-zero extension of a finite module over a field is Artinian. -/
instance instIsArtinianRing_squareZero {I : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [Module.Finite k I] : IsArtinianRing (TrivSqZeroExt k I) := by
  let f : k × I →ₗ[k] TrivSqZeroExt k I :=
    { toFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  letI : Module.Finite k (TrivSqZeroExt k I) :=
    Module.Finite.of_surjective f (fun x => ⟨(x.fst, x.snd), rfl⟩)
  exact IsArtinianRing.of_finite k (TrivSqZeroExt k I)

/-- The coefficient projection of `TrivSqZeroExt k I` is a local homomorphism. -/
instance instIsLocalHom_fstHom {I : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] :
    IsLocalHom (fstHom k k I) :=
  ⟨fun _ h => isUnit_iff_isUnit_fst.mpr h⟩

/-- The coefficient projection, as a `Λ`-algebra map, is local. -/
instance instIsLocalHom_fstHom_restrict {I : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] :
    IsLocalHom ((fstHom k k I).restrictScalars Λ) :=
  ⟨fun _ h => isUnit_iff_isUnit_fst.mpr h⟩

/-- The underlying ring homomorphism of the coefficient projection is local. -/
instance instIsLocalHom_fstHom_restrict_toRingHom {I : Type u} [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] :
    IsLocalHom ((fstHom k k I).restrictScalars Λ).toRingHom :=
  ⟨fun _ h => isUnit_iff_isUnit_fst.mpr h⟩

variable (Λ k)

/-- Residue-field identification of `TrivSqZeroExt k I` with `k`, via the coefficient
projection and the inclusion of scalars. -/
noncomputable def squareZeroResidueFieldIso (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] :
    ResidueField (TrivSqZeroExt k I) ≃ₐ[Λ] k :=
  AlgEquiv.ofAlgHom
    { ResidueField.lift ((fstHom k k I).restrictScalars Λ).toRingHom with
      commutes' := fun _ => rfl }
    ((Ideal.Quotient.mkₐ Λ (maximalIdeal (TrivSqZeroExt k I))).comp
      ((inlAlgHom k k I).restrictScalars Λ))
    (by
      apply AlgHom.ext
      intro x
      rfl)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      change IsLocalRing.residue _ (inl x.fst) = IsLocalRing.residue _ x
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      change ¬ IsUnit (inl x.fst - x)
      rw [isUnit_iff_isUnit_fst]
      simp)

/-- The residue identification of `k[I]` sends the class of a square-zero extension to its
scalar coefficient. -/
theorem squareZeroResidueFieldIso_apply (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    (x : TrivSqZeroExt k I) :
    squareZeroResidueFieldIso Λ k I (IsLocalRing.residue (TrivSqZeroExt k I) x) = x.fst := rfl

/-- The trivial square-zero extension `TrivSqZeroExt k I`, viewed as an object of
`ArtinianLocalAlgCat Λ k`. -/
noncomputable def squareZero (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] [Module.Finite k I] :
    ArtinianLocalAlgCat Λ k :=
  letI := instAlgebra_squareZero (Λ := Λ) (k := k) (I := I)
  of (TrivSqZeroExt k I) (squareZeroResidueFieldIso Λ k I)

/-- The bundled square-zero object has carrier `TrivSqZeroExt k I`. -/
theorem squareZero_carrier (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] [Module.Finite k I] :
    (squareZero Λ k I).carrier = TrivSqZeroExt k I := rfl

/-- The structural map of the bundled extension includes the base scalar in `k`. -/
theorem squareZero_algebraMap_apply (I : Type u) [AddCommGroup I] [Module k I]
    [Module kᵐᵒᵖ I] [IsCentralScalar k I] [Module.Finite k I] (r : Λ) :
    algebraMap Λ (squareZero Λ k I).carrier r = inl (algebraMap Λ k r) := rfl

/-- The canonical projection `k[I] ⟶ k` in `ArtinianLocalAlgCat`. -/
noncomputable def squareZeroToResidue (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [Module.Finite k I] : squareZero Λ k I ⟶ residue Λ k :=
  Hom.of ((fstHom k k I).restrictScalars Λ)
    (instIsLocalHom_fstHom_restrict (Λ := Λ) (k := k) (I := I)) (by
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      rfl)

/-- The underlying algebra map of `squareZeroToResidue` is the coefficient projection. -/
theorem squareZeroToResidue_hom (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] [Module.Finite k I] :
    (squareZeroToResidue Λ k I).hom = (fstHom k k I).restrictScalars Λ := rfl

/-- The projection `k[I] ⟶ k` is surjective. -/
theorem squareZeroToResidue_surjective (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
    [Module.Finite k I] : Function.Surjective (squareZeroToResidue Λ k I).hom :=
  fun x => ⟨inl x, rfl⟩

/-- The projection `k[I] ⟶ k` is a local `Λ`-algebra map compatible with residue
identifications. -/
theorem squareZeroToResidue_spec (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] [Module.Finite k I] :
    IsLocalHom (squareZeroToResidue Λ k I).hom ∧
      residueCompat (squareZeroToResidue Λ k I).hom (squareZeroToResidue Λ k I).isLocalHom =
        residueIsoHom (squareZero Λ k I) :=
  ⟨(squareZeroToResidue Λ k I).isLocalHom, (squareZeroToResidue Λ k I).residue_compat⟩

end ArtinianLocalAlgCat
