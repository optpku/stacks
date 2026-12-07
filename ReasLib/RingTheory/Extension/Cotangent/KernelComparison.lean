module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.Separable
public import ReasLib.RingTheory.Extension.Cotangent.Surjective
public import ReasLib.RingTheory.LocalRing.Length.ResidueImage

/-!
# Comparison of kernel cotangents with first cotangent homology

For a ring map `Λ → k` to a field, write `k'` for `residueImage Λ k`. Surjectivity of
`Λ → k'` identifies the kernel cotangent with `H1Cotangent Λ k'`, and functoriality of
`H1Cotangent` supplies the comparison map to `H1Cotangent Λ k`. When `A → k` is a
surjective `Λ`-algebra map, the same functoriality supplies the arrow from
`H1Cotangent Λ k` to the kernel cotangent of `A → k`.
-/

@[expose] public section

open scoped TensorProduct
open Algebra.Extension

universe u v w

namespace Algebra.H1Cotangent

/-- The canonical surjective presentation of `residueImage Λ k` over `Λ`. -/
noncomputable abbrev residueImageExtension (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k] :
    Extension Λ (residueImage Λ k) :=
  Extension.ofSurjective (Algebra.ofId Λ (residueImage Λ k)) Ideal.Quotient.mk_surjective

/-- The kernel of the residue-image presentation is the kernel of `Λ → k'`. -/
theorem residueImageExtension_ker (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k] :
    (residueImageExtension Λ k).ker = RingHom.ker (algebraMap Λ (residueImage Λ k)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The identification `H¹(L_{k'/Λ}) = m_Λ / m_Λ²` as `k'`-vector spaces, where
`k' = residueImage Λ k` and `m_Λ = ker (algebraMap Λ k)`. -/
noncomputable def kerCotangentEquiv (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k] :
    (RingHom.ker (algebraMap Λ k)).Cotangent ≃ₗ[residueImage Λ k]
      H1Cotangent Λ (residueImage Λ k) :=
  let h := (Ideal.Quotient.mk_surjective :
    Function.Surjective (algebraMap Λ (residueImage Λ k)))
  let e :=
    Ideal.Cotangent.equivOfEq (RingHom.ker (algebraMap Λ k))
      (residueImageExtension Λ k).ker
      (((congrArg RingHom.ker
            (Ideal.Quotient.algebraMap_eq (RingHom.ker (algebraMap Λ k)))).trans
          Ideal.mk_ker).symm)
  { toFun := fun x ↦ (equivOfSurjective h).symm (Extension.Cotangent.of (e x))
    invFun := fun y ↦
      e.symm (Extension.Cotangent.val (equivOfSurjective h y))
    map_add' := by
      intro x y
      let f := ((equivOfSurjective h).symm.toLinearMap.restrictScalars Λ).comp
        ((residueImageExtension Λ k).cotangentEquivCotangentKer.symm.toLinearMap.comp e.toLinearMap)
      exact f.map_add x y
    map_smul' := by
      intro r x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      let f := ((equivOfSurjective h).symm.toLinearMap.restrictScalars Λ).comp
        ((residueImageExtension Λ k).cotangentEquivCotangentKer.symm.toLinearMap.comp e.toLinearMap)
      change f (r • x) = r • f x
      exact f.map_smul r x
    left_inv := by
      intro x
      simp only [LinearEquiv.apply_symm_apply, Extension.Cotangent.val_of,
        LinearEquiv.symm_apply_apply]
    right_inv := by
      intro x
      simp only [LinearEquiv.apply_symm_apply, Extension.Cotangent.of_val,
        LinearEquiv.symm_apply_apply] }

/-- The canonical comparison `m_Λ / m_Λ² ⟶ H¹(L_{k/Λ})`. -/
noncomputable def ofKerCotangent (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k] :
    (RingHom.ker (algebraMap Λ k)).Cotangent →ₗ[residueImage Λ k] H1Cotangent Λ k :=
  map Λ Λ (residueImage Λ k) k ∘ₗ (kerCotangentEquiv Λ k).toLinearMap

/-- The `k`-linear map induced by `ofKerCotangent` after base change along `k' → k`. -/
noncomputable def ofKerCotangentBaseChange (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k] :
    k ⊗[residueImage Λ k] (RingHom.ker (algebraMap Λ k)).Cotangent →ₗ[k]
      H1Cotangent Λ k :=
  (ofKerCotangent Λ k).liftBaseChange k

set_option backward.isDefEq.respectTransparency false in
/-- When `Λ → k` is surjective, the kernel cotangent is identified with `H1Cotangent Λ k`
as modules over `residueImage Λ k`. -/
noncomputable def equivKerCotangent (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k]
    (h : Function.Surjective (algebraMap Λ k)) :
    (RingHom.ker (algebraMap Λ k)).Cotangent ≃ₗ[residueImage Λ k] H1Cotangent Λ k :=
  let P := Extension.ofSurjective (Algebra.ofId Λ k) h
  let e := Ideal.Cotangent.equivOfEq (RingHom.ker (algebraMap Λ k)) P.ker rfl
  { toFun := fun x ↦ (equivOfSurjective h).symm (Extension.Cotangent.of (e x))
    invFun := fun y ↦ e.symm (Extension.Cotangent.val (equivOfSurjective h y))
    map_add' := by
      intro x y
      let f := ((equivOfSurjective h).symm.toLinearMap.restrictScalars Λ).comp
        (P.cotangentEquivCotangentKer.symm.toLinearMap.comp e.toLinearMap)
      exact f.map_add x y
    map_smul' := by
      intro r x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      let f := ((equivOfSurjective h).symm.toLinearMap.restrictScalars Λ).comp
        (P.cotangentEquivCotangentKer.symm.toLinearMap.comp e.toLinearMap)
      change f (r • x) = r • f x
      exact f.map_smul r x
    left_inv := by
      intro x
      simp only [LinearEquiv.apply_symm_apply, Extension.Cotangent.val_of,
        LinearEquiv.symm_apply_apply]
    right_inv := by
      intro x
      simp only [LinearEquiv.apply_symm_apply, Extension.Cotangent.of_val,
        LinearEquiv.symm_apply_apply] }

set_option backward.isDefEq.respectTransparency false in
/-- The comparison `H¹(L_{k/Λ}) ⟶ m_A / m_A²` along a surjective `Λ`-algebra map `A → k`. -/
noncomputable def toIdealKerCotangent (Λ : Type u) (A : Type v) (k : Type w)
    [CommRing Λ] [CommRing A] [Field k]
    [Algebra Λ A] [Algebra Λ k] [Algebra A k] [IsScalarTower Λ A k]
    (h : Function.Surjective (algebraMap A k)) :
    H1Cotangent Λ k →ₗ[Λ] (RingHom.ker (algebraMap A k)).Cotangent where
  toFun x :=
    let P := Extension.ofSurjective (Algebra.ofId A k) h
    Ideal.Cotangent.equivOfEq P.ker (RingHom.ker (algebraMap A k)) rfl
      (P.cotangentEquivCotangentKer (equivOfSurjective h (map Λ A k k x)))
  map_add' := by
    intro x y
    let P := Extension.ofSurjective (Algebra.ofId A k) h
    let fA : H1Cotangent A k →ₗ[A] (RingHom.ker (algebraMap A k)).Cotangent :=
      (Ideal.Cotangent.equivOfEq P.ker (RingHom.ker (algebraMap A k)) rfl).toLinearMap.comp
        (P.cotangentEquivCotangentKer.toLinearMap.comp
          ((equivOfSurjective h).toLinearMap.restrictScalars A))
    let f := (fA.restrictScalars Λ).comp ((map Λ A k k).restrictScalars Λ)
    exact f.map_add x y
  map_smul' := by
    intro r x
    let P := Extension.ofSurjective (Algebra.ofId A k) h
    let fA : H1Cotangent A k →ₗ[A] (RingHom.ker (algebraMap A k)).Cotangent :=
      (Ideal.Cotangent.equivOfEq P.ker (RingHom.ker (algebraMap A k)) rfl).toLinearMap.comp
        (P.cotangentEquivCotangentKer.toLinearMap.comp
          ((equivOfSurjective h).toLinearMap.restrictScalars A))
    let f := (fA.restrictScalars Λ).comp ((map Λ A k k).restrictScalars Λ)
    exact f.map_smul r x

/-- In a tower `Λ → A → k`, `ker (Λ → k)` lands in the comap of `ker (A → k)`. -/
theorem ker_le_comap_ker_of_tower (Λ : Type u) (A : Type v) (k : Type w)
    [CommRing Λ] [CommRing A] [CommRing k]
    [Algebra Λ A] [Algebra A k] [Algebra Λ k] [IsScalarTower Λ A k] :
    RingHom.ker (algebraMap Λ k) ≤
      (RingHom.ker (algebraMap A k)).comap (Algebra.ofId Λ A) := by
  intro x hx
  change algebraMap A k (algebraMap Λ A x) = 0
  rw [← IsScalarTower.algebraMap_apply]
  exact hx

/-- `kerCotangentEquiv` evaluates by transporting the presentation cotangent identification. -/
theorem kerCotangentEquiv_apply (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k]
    (x : (RingHom.ker (algebraMap Λ k)).Cotangent) :
    kerCotangentEquiv Λ k x =
      (equivOfSurjective (Ideal.Quotient.mk_surjective :
            Function.Surjective (algebraMap Λ (residueImage Λ k)))).symm
        (Extension.Cotangent.of
          (Ideal.Cotangent.equivOfEq (RingHom.ker (algebraMap Λ k))
            (residueImageExtension Λ k).ker
            (((congrArg RingHom.ker
                  (Ideal.Quotient.algebraMap_eq
                    (RingHom.ker (algebraMap Λ k)))).trans
                Ideal.mk_ker).symm) x)) :=
  rfl

/-- `ofKerCotangent` is functoriality of `H1Cotangent` after `kerCotangentEquiv`. -/
theorem ofKerCotangent_eq_map (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k] :
    ofKerCotangent Λ k =
      map Λ Λ (residueImage Λ k) k ∘ₗ (kerCotangentEquiv Λ k).toLinearMap :=
  rfl

/-- Base change of `ofKerCotangent` evaluates on elementary tensors by scaling. -/
theorem ofKerCotangentBaseChange_tmul (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k]
    (r : k) (x : (RingHom.ker (algebraMap Λ k)).Cotangent) :
    ofKerCotangentBaseChange Λ k (r ⊗ₜ x) = r • ofKerCotangent Λ k x :=
  rfl

/-- `equivKerCotangent` evaluates by transporting the presentation cotangent identification. -/
theorem equivKerCotangent_apply (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k]
    (h : Function.Surjective (algebraMap Λ k))
    (x : (RingHom.ker (algebraMap Λ k)).Cotangent) :
    equivKerCotangent Λ k h x =
      (equivOfSurjective h).symm
        (Extension.Cotangent.of
          (P := Extension.ofSurjective (Algebra.ofId Λ k) h) x) := by
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
  rfl

private theorem equivOfSurjective_naturality {R A S T : Type*} [CommRing R] [CommRing A] [CommRing S] [CommRing T]
    [Algebra R A] [Algebra R S] [Algebra R T] [Algebra A T]
    [Algebra S T] [IsScalarTower R A T] [IsScalarTower R S T]
    (hS : Function.Surjective (algebraMap R S))
    (hT : Function.Surjective (algebraMap A T))
    (f : (Extension.ofSurjective (Algebra.ofId R S) hS).Hom
      (Extension.ofSurjective (Algebra.ofId A T) hT))
    (x : Algebra.H1Cotangent R S) :
    Algebra.H1Cotangent.equivOfSurjective hT (Algebra.H1Cotangent.map R A S T x) =
      Extension.Cotangent.map f (Algebra.H1Cotangent.equivOfSurjective hS x) := by
  change (Extension.H1Cotangent.map
      (Extension.ofSurjective (Algebra.ofId A T) hT).defaultHom
      (Extension.H1Cotangent.map (Generators.defaultHom _ _).toExtensionHom x)).val =
    (Extension.H1Cotangent.map f (Extension.H1Cotangent.map
      (Extension.ofSurjective (Algebra.ofId R S) hS).defaultHom x)).val
  rw [← Extension.H1Cotangent.map_comp_apply, ← Extension.H1Cotangent.map_comp_apply,
    Extension.H1Cotangent.map_eq]

/-- Under surjectivity of `Λ → k`, `ofKerCotangent` agrees with `equivKerCotangent`
after transporting scalars along `residueImage Λ k ≃ₐ[Λ] k`. -/
theorem ofKerCotangent_eq_equivKerCotangent (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k]
    (h : Function.Surjective (algebraMap Λ k))
    (x : (RingHom.ker (algebraMap Λ k)).Cotangent) :
    equivKerCotangent Λ k h x = ofKerCotangent Λ k x := by
  let P := residueImageExtension Λ k
  let Q := Extension.ofSurjective (Algebra.ofId Λ k) h
  let f : P.Hom Q := .ofAlgHom (Algebra.ofId Λ Λ) (by ext)
  apply (equivOfSurjective h).injective
  rw [equivKerCotangent_apply, LinearEquiv.apply_symm_apply]
  change Extension.Cotangent.of x =
    equivOfSurjective h
      (map Λ Λ (residueImage Λ k) k
        (kerCotangentEquiv Λ k x))
  rw [equivOfSurjective_naturality _ h f,
    kerCotangentEquiv_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
  rfl

/-- Under surjectivity of `Λ → k`, the canonical comparison map is bijective. -/
theorem bijective_ofKerCotangent_of_surjective (Λ : Type u) (k : Type v)
    [CommRing Λ] [Field k] [Algebra Λ k]
    (h : Function.Surjective (algebraMap Λ k)) :
    Function.Bijective (ofKerCotangent Λ k) := by
  have heq : (ofKerCotangent Λ k : _ → _) = equivKerCotangent Λ k h :=
    funext fun x ↦ (ofKerCotangent_eq_equivKerCotangent Λ k h x).symm
  rw [heq]
  exact (equivKerCotangent Λ k h).bijective

/-- `toIdealKerCotangent` evaluates as `cotangentEquivCotangentKer` after `equivOfSurjective`
and `H1Cotangent.map`. -/
theorem toIdealKerCotangent_apply (Λ : Type u) (A : Type v) (k : Type w)
    [CommRing Λ] [CommRing A] [Field k]
    [Algebra Λ A] [Algebra Λ k] [Algebra A k] [IsScalarTower Λ A k]
    (h : Function.Surjective (algebraMap A k)) (x : H1Cotangent Λ k) :
    toIdealKerCotangent Λ A k h x =
      Ideal.Cotangent.equivOfEq
        (Extension.ofSurjective (Algebra.ofId A k) h).ker
        (RingHom.ker (algebraMap A k)) rfl
        ((Extension.ofSurjective (Algebra.ofId A k) h).cotangentEquivCotangentKer
          (equivOfSurjective h (map Λ A k k x))) :=
  rfl

/-- The ideal-cotangent comparison is compatible with the canonical comparison from a base ring. -/
theorem ofKerCotangent_comp_toIdealKerCotangent
    (Λ : Type u) (A : Type v) (k : Type w)
    [CommRing Λ] [CommRing A] [Field k] [Algebra Λ k]
    [Algebra Λ A] [Algebra A k] [IsScalarTower Λ A k]
    (h : Function.Surjective (algebraMap A k)) :
    (toIdealKerCotangent Λ A k h).comp ((ofKerCotangent Λ k).restrictScalars Λ) =
      Ideal.mapCotangent (RingHom.ker (algebraMap Λ k)) (RingHom.ker (algebraMap A k))
        (Algebra.ofId Λ A) (ker_le_comap_ker_of_tower Λ A k) := by
  let P := residueImageExtension Λ k
  let Q := Extension.ofSurjective (Algebra.ofId A k) h
  let f : P.Hom Q :=
    { toRingHom := algebraMap Λ A
      toRingHom_algebraMap := by intro x; rfl
      algebraMap_toRingHom := by
        intro x
        change algebraMap A k (algebraMap Λ A x) =
          algebraMap (residueImage Λ k) k
            (algebraMap Λ (residueImage Λ k) x)
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] }
  ext x
  change (Ideal.Cotangent.equivOfEq Q.ker (RingHom.ker (algebraMap A k)) rfl)
      (Q.cotangentEquivCotangentKer
        (equivOfSurjective h
          (map Λ A k k
            (map Λ Λ (residueImage Λ k) k
              (kerCotangentEquiv Λ k x))))) = _
  have hcomp (y : Algebra.H1Cotangent Λ (residueImage Λ k)) :
      map Λ A k k
        (map Λ Λ (residueImage Λ k) k y) =
          map Λ A (residueImage Λ k) k y := by
    unfold map
    rw [← Extension.H1Cotangent.map_comp_apply, Extension.H1Cotangent.map_eq]
  rw [hcomp, equivOfSurjective_naturality _ h f,
    kerCotangentEquiv_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
  rfl

/-- Under the integral and separable residue-image hypotheses, base change of the
canonical comparison map is bijective. -/
theorem bijective_ofKerCotangentBaseChange
    (Λ : Type u) (k : Type v) [CommRing Λ] [Field k] [Algebra Λ k]
    [Algebra.IsIntegral Λ k]
    [Algebra.IsSeparable (residueImage Λ k) k] :
    Function.Bijective (ofKerCotangentBaseChange Λ k) :=
  sorry

end Algebra.H1Cotangent
