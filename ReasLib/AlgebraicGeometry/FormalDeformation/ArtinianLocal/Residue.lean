module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Instances
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Length
public import ReasLib.Algebra.Algebra.ResidueImage

/-!
# The residue-field object of the Artinian local algebra category
-/

@[expose] public section

open IsLocalRing

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

/-- The residue field `k`, viewed as an object of `ArtinianLocalAlgCat Λ k`. -/
def residue : ArtinianLocalAlgCat Λ k :=
  of k ((Ideal.quotientEquivAlgOfEq Λ maximalIdeal_eq_bot).trans (AlgEquiv.quotientBot Λ k))

/-- The residue object of `C_Λ` has the same field structure as `k`. -/
instance instField_residueCarrier : Field (ArtinianLocalAlgCat.residue Λ k).carrier :=
  inferInstanceAs (Field k)

/-- A `k`-module is a module over the residue carrier. -/
instance instModule_residueCarrier (V : Type u) [AddCommGroup V] [Module k V] :
    Module (ArtinianLocalAlgCat.residue Λ k).carrier V :=
  inferInstanceAs (Module k V)

/-- Finite-dimensionality of `V` is preserved under the residue carrier identification. -/
instance instFiniteDimensional_residueCarrier (V : Type u) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] :
    FiniteDimensional (ArtinianLocalAlgCat.residue Λ k).carrier V :=
  inferInstanceAs (FiniteDimensional k V)

/-- The bundled residue object has carrier `k`. -/
theorem residue_carrier : (residue Λ k).carrier = k := rfl

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- The algebra map from an Artinian local algebra to its identified residue field. -/
noncomputable def toResidueHom (A : ArtinianLocalAlgCat Λ k) :
    A.carrier →ₐ[Λ] (residue Λ k).carrier :=
  A.residueFieldIso.toAlgHom.comp (Ideal.Quotient.mkₐ Λ (maximalIdeal A.carrier))

/-- The residue map to the identified residue field is local. -/
theorem toResidueHom_isLocalHom (A : ArtinianLocalAlgCat Λ k) :
    IsLocalHom (toResidueHom A) := by
  refine ⟨fun x hx => ?_⟩
  apply (inferInstance : IsLocalHom (IsLocalRing.residue A.carrier)).map_nonunit x
  have hx' : IsUnit (A.residueFieldIso (IsLocalRing.residue A.carrier x)) := hx
  have h := hx'.map A.residueFieldIso.symm.toMonoidHom
  change IsUnit (A.residueFieldIso.symm (A.residueFieldIso
    (IsLocalRing.residue A.carrier x))) at h
  simpa only [AlgEquiv.symm_apply_apply] using h

/-- The residue map agrees with the chosen residue-field identification. -/
theorem toResidueHom_residue_compat (A : ArtinianLocalAlgCat Λ k) :
    residueCompat (toResidueHom A) (toResidueHom_isLocalHom A) = residueIsoHom A := by
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  rfl

/-- The canonical morphism from an Artinian local algebra to its residue object. -/
noncomputable def toResidue (A : ArtinianLocalAlgCat Λ k) : A ⟶ residue Λ k :=
  Hom.of (toResidueHom A) (toResidueHom_isLocalHom A) (toResidueHom_residue_compat A)

/-- The underlying algebra map of the canonical residue morphism. -/
theorem toResidue_hom (A : ArtinianLocalAlgCat Λ k) :
    (toResidue A).hom = toResidueHom A := rfl

/-- The canonical residue morphism is local and residue-compatible. -/
theorem toResidue_spec (A : ArtinianLocalAlgCat Λ k) :
    IsLocalHom (toResidue A).hom ∧
      residueCompat (toResidue A).hom (toResidue A).isLocalHom = residueIsoHom A := by
  exact ⟨toResidueHom_isLocalHom A, Hom.residue_compat (toResidue A)⟩

/-- The algebra structure on the identified residue field induced by the canonical residue map. -/
@[reducible] noncomputable def residueAlgebra (A : ArtinianLocalAlgCat Λ k) :
    Algebra A.carrier k :=
  (toResidueHom A).toRingHom.toAlgebra

/-- The identified residue field carries its canonical algebra structure over the local algebra. -/
noncomputable instance instAlgebraResidue (A : ArtinianLocalAlgCat Λ k) :
    Algebra A.carrier k :=
  residueAlgebra A

/-- The algebra map to the identified residue field is the canonical residue homomorphism. -/
theorem residueAlgebra_algebraMap (A : ArtinianLocalAlgCat Λ k) :
    algebraMap A.carrier k = (toResidueHom A).toRingHom := rfl

/-- A morphism to the identified residue field is uniquely determined by residue compatibility. -/
theorem hom_toResidue_eq {A : ArtinianLocalAlgCat Λ k} (f g : A ⟶ residue Λ k) :
    f = g := by
  apply Hom.ext
  apply AlgHom.ext
  intro a
  have hf := congrArg
    (fun h : IsLocalRing.ResidueField A.carrier →ₐ[Λ] k ↦
      h (IsLocalRing.residue A.carrier a)) f.residue_compat
  have hg := congrArg
    (fun h : IsLocalRing.ResidueField A.carrier →ₐ[Λ] k ↦
      h (IsLocalRing.residue A.carrier a)) g.residue_compat
  change (residue Λ k).residueFieldIso (IsLocalRing.residue k (f.hom a)) = _ at hf
  change (residue Λ k).residueFieldIso (IsLocalRing.residue k (g.hom a)) = _ at hg
  exact (IsLocalRing.residue k).injective
    ((residue Λ k).residueFieldIso.injective (hf.trans hg.symm))

/-- The canonical residue algebra structure is compatible with the base algebra structure. -/
instance instIsScalarTowerResidue (A : ArtinianLocalAlgCat Λ k) :
    IsScalarTower Λ A.carrier k :=
  IsScalarTower.of_algebraMap_eq (fun r => ((toResidueHom A).commutes r).symm)

/-- The canonical map from a local algebra to its identified residue field is surjective. -/
theorem toResidueHom_surjective (A : ArtinianLocalAlgCat Λ k) :
    Function.Surjective (toResidueHom A) :=
  A.residueFieldIso.surjective.comp IsLocalRing.residue_surjective

/-- The kernel of the canonical residue homomorphism is the maximal ideal. -/
theorem ker_toResidueHom (A : ArtinianLocalAlgCat Λ k) :
    RingHom.ker (toResidueHom A).toRingHom = IsLocalRing.maximalIdeal A.carrier := by
  ext x
  change A.residueFieldIso (IsLocalRing.residue A.carrier x) = 0 ↔ _
  rw [map_eq_zero_iff _ A.residueFieldIso.injective]
  exact IsLocalRing.residue_eq_zero_iff x

omit [IsNoetherianRing Λ] in
private theorem isArtinian_base_field (L : Type u) [Field L] [Algebra Λ L]
    [Module.Finite Λ L] : IsArtinian Λ L := by
  letI : IsArtinian (Algebra.residueImage Λ L) L := inferInstance
  exact isArtinian_of_surjective_algebraMap
    (R := Algebra.residueImage Λ L) (M := L) (Ideal.Quotient.mk_surjective)

set_option backward.isDefEq.respectTransparency false in
/-- An Artinian local algebra with finite residue field over the base is Artinian as a
module over the base. This follows by restriction of its finite-length filtration. -/
theorem isArtinian_base_algebra (A : ArtinianLocalAlgCat Λ k) : IsArtinian Λ A.carrier := by
  letI : IsArtinian Λ k := isArtinian_base_field k
  letI : IsArtinian Λ (ResidueField A.carrier) :=
    isArtinian_of_linearEquiv A.residueFieldIso.symm.toLinearEquiv
  have restrict : ∀ (M : Type u) [AddCommGroup M] [Module A.carrier M],
      IsFiniteLength A.carrier M →
      ∀ [Module Λ M] [IsScalarTower Λ A.carrier M], IsArtinian Λ M := by
    intro M _ _ h
    induction h with
    | of_subsingleton =>
      intro _ _
      infer_instance
    | @of_simple_quotient M _ _ N hs h ih =>
      intro _ _
      letI : IsArtinian Λ N := ih
      letI : IsArtinian Λ (M ⧸ N) := by
        obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hs
        rw [eq_maximalIdeal hm] at e
        let e' : (M ⧸ N) ≃ₗ[Λ] ResidueField A.carrier := e.restrictScalars Λ
        exact isArtinian_of_linearEquiv e'.symm
      exact isArtinian_of_range_eq_ker (N.subtype.restrictScalars Λ)
        (N.mkQ.restrictScalars Λ) (by
          ext x
          simp only [LinearMap.mem_range, LinearMap.mem_ker,
            LinearMap.restrictScalars_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩)
  exact restrict A.carrier
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)

end ArtinianLocalAlgCat
