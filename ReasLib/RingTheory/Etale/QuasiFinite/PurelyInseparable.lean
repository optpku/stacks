module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Artinian.Algebra
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.TensorProduct.Finite
public import ReasLib.FieldTheory.Normal.Closure

/-!
# Splitting the separable parts of a finite family of field extensions

The common extension is the compositum of the normal closures of the maximal
separable subextensions in an algebraic closure. Branches are all the primes of
the base-changed field, rather than points chosen from an existence theorem.
This is the field-theoretic input in the proof of Stacks, tag 02LM.
-/

@[expose] public section

noncomputable section

universe u v w

open Polynomial
open scoped TensorProduct

namespace Algebra.Etale.QuasiFinite

variable (K : Type u) [Field K] {ι : Type v} [Finite ι]
    (E : ι → Type w) [∀ i, Field (E i)] [∀ i, Algebra K (E i)]
    [∀ i, FiniteDimensional K (E i)]

/-- The normal closure of the maximal separable subextension of `E i / K`. -/
def separableNormalClosure (i : ι) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.normalClosure K (separableClosure K (E i)) (AlgebraicClosure K)

instance (i : ι) : FiniteDimensional K (separableNormalClosure K E i) :=
  inferInstanceAs (FiniteDimensional K
    (IntermediateField.normalClosure K (separableClosure K (E i)) (AlgebraicClosure K)))

instance (i : ι) : IsGalois K (separableNormalClosure K E i) :=
  IntermediateField.normalClosure.isGalois_of_isSeparable

/-- The common Galois compositum containing all maximal separable parts.
The following finiteness instance uses the finiteness of the family and its members.
For an empty family this is the bottom intermediate field, hence just `K`. -/
def commonGalois : IntermediateField K (AlgebraicClosure K) :=
  ⨆ i, separableNormalClosure K E i

instance : FiniteDimensional K (commonGalois K E) :=
  inferInstanceAs (FiniteDimensional K (⨆ i, separableNormalClosure K E i : IntermediateField K (AlgebraicClosure K)))

instance : IsGalois K (commonGalois K E) := by
  rw [isGalois_iff]
  exact ⟨inferInstanceAs (Algebra.IsSeparable K
    (⨆ i, separableNormalClosure K E i : IntermediateField K (AlgebraicClosure K))),
    IntermediateField.normal_iSup K (AlgebraicClosure K) _⟩

/-- The native algebraic-closure embedding, restricted to the common extension.
The embedding is furnished by mathlib's proved algebraic-closure lifting theorem. -/
def separableEmbedding (i : ι) : separableClosure K (E i) →ₐ[K] commonGalois K E :=
  (IsAlgClosed.lift : separableClosure K (E i) →ₐ[K] AlgebraicClosure K).codRestrict
    (commonGalois K E).toSubalgebra fun x =>
      (le_iSup (fun j => separableNormalClosure K E j) i)
        ((IsAlgClosed.lift : separableClosure K (E i) →ₐ[K] AlgebraicClosure K).fieldRange_le_normalClosure ⟨x, rfl⟩)

omit [Finite ι] [∀ i, FiniteDimensional K (E i)] in
/-- The embedding into the common extension has the prescribed ambient value. -/
@[simp] theorem separableEmbedding_val (i : ι) (x : separableClosure K (E i)) :
    ((separableEmbedding K E i x : commonGalois K E) : AlgebraicClosure K) =
      (IsAlgClosed.lift : separableClosure K (E i) →ₐ[K] AlgebraicClosure K) x := rfl

section Branch

variable {L : Type*} [Field L] [Algebra K L]

/-- All branches after extending the base field to `L`. -/
abbrev Branch (i : ι) := PrimeSpectrum (L ⊗[K] E i)

local instance tensorArtinian (i : ι) : IsArtinianRing (L ⊗[K] E i) :=
  IsArtinianRing.of_finite L _

instance branchFinite (i : ι) : Finite (Branch K E (L := L) i) := by
  infer_instance

/-- The residue field of an actual prime of the tensor product. -/
abbrev branchResidueField {i : ι} (p : Branch K E (L := L) i) := p.asIdeal.ResidueField

/-- The canonical inclusion of the new base field into a branch residue field. -/
def branchBaseMap {i : ι} (p : Branch K E (L := L) i) : L →+* branchResidueField K E p :=
  algebraMap L (branchResidueField K E p)

/-- The canonical map from the original extension into a branch residue field. -/
def branchSourceMap {i : ι} (p : Branch K E (L := L) i) : E i →+* branchResidueField K E p :=
  (algebraMap (L ⊗[K] E i) (branchResidueField K E p)).comp
    Algebra.TensorProduct.includeRight.toRingHom

omit [Finite ι] [∀ i, FiniteDimensional K (E i)] in
/-- The two maps of fields to a branch agree on the original base. -/
theorem branch_maps_agree {i : ι} (p : Branch K E (L := L) i) (a : K) :
    branchBaseMap K E p (algebraMap K L a) =
      branchSourceMap K E p (algebraMap K (E i) a) := by
  change algebraMap (L ⊗[K] E i) _ (algebraMap L (L ⊗[K] E i) (algebraMap K L a)) =
    algebraMap (L ⊗[K] E i) _ (Algebra.TensorProduct.includeRight (algebraMap K (E i) a))
  rw [← IsScalarTower.algebraMap_apply K L (L ⊗[K] E i),
    Algebra.TensorProduct.includeRight.commutes]

instance branchResidueFieldFinite {i : ι} (p : Branch K E (L := L) i) :
    Module.Finite L (branchResidueField K E p) := by
  letI : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p.asIdeal
  exact Module.Finite.trans (L ⊗[K] E i) (branchResidueField K E p)

/-- The map from the original field, as an algebra homomorphism over `K`. -/
def branchSourceAlgHom {i : ι} (p : Branch K E (L := L) i) :
    E i →ₐ[K] branchResidueField K E p :=
  (IsScalarTower.toAlgHom K (L ⊗[K] E i) (branchResidueField K E p)).comp
    Algebra.TensorProduct.includeRight

omit [Finite ι] [∀ i, FiniteDimensional K (E i)] in
/-- Normality puts the image of every separable element in the new base field,
even when the branch induces a different embedding of the separable part. -/
theorem branch_separable_mem_range [Normal K L] (i : ι)
    (embedding : separableClosure K (E i) →ₐ[K] L)
    (p : Branch K E (L := L) i) (a : separableClosure K (E i)) :
    branchSourceMap K E p (a : E i) ∈ (branchBaseMap K E p).range := by
  let h : separableClosure K (E i) →ₐ[K] branchResidueField K E p :=
    (branchSourceAlgHom K E p).comp (separableClosure K (E i)).val
  have hs : ((minpoly K a).map (algebraMap K L)).Splits := by
    rw [← minpoly.algHom_eq embedding embedding.injective]
    exact Normal.splits inferInstance (embedding a)
  apply hs.mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero
    (Algebra.IsIntegral.isIntegral a)))
  change Polynomial.eval _ _ = 0
  rw [Polynomial.eval_map, Polynomial.eval₂_map]
  change Polynomial.eval₂
    ((algebraMap L (branchResidueField K E p)).comp (algebraMap K L))
    (h a) (minpoly K a) = 0
  rw [← IsScalarTower.algebraMap_eq K L (branchResidueField K E p)]
  change aeval (h a) (minpoly K a) = 0
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

omit [Finite ι] in
/-- Once a normal extension contains the maximal separable subextension, every
branch of the base change is purely inseparable over the new base field. -/
theorem branchResidueField_isPurelyInseparable [Normal K L]
    (i : ι) (embedding : separableClosure K (E i) →ₐ[K] L)
    (p : Branch K E (L := L) i) :
    IsPurelyInseparable L (branchResidueField K E p) := by
  let F := branchResidueField K E p
  let q := ringExpChar K
  letI : ExpChar L q := expChar_of_injective_ringHom (algebraMap K L).injective q
  letI : ExpChar F q := expChar_of_injective_ringHom (algebraMap K F).injective q
  letI : ExpChar (separableClosure K (E i)) q :=
    expChar_of_injective_ringHom (algebraMap K (separableClosure K (E i))).injective q
  let C := Subalgebra.perfectClosure L F q
  have hsource (e : E i) : branchSourceMap K E p e ∈ C := by
    obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem (separableClosure K (E i)) q e
    obtain ⟨b, hb⟩ := branch_separable_mem_range K E i embedding p a
    refine ⟨n, b, ?_⟩
    change branchBaseMap K E p b = (branchSourceMap K E p e) ^ q ^ n
    rw [hb, ← map_pow, ← ha]
    rfl
  have ht (t : L ⊗[K] E i) : algebraMap (L ⊗[K] E i) F t ∈ C := by
    induction t with
    | zero => simpa only [map_zero] using C.zero_mem
    | add t u ht hu => simpa only [map_add] using C.add_mem ht hu
    | tmul l e =>
      have hmul := C.mul_mem (C.algebraMap_mem l) (hsource e)
      convert hmul using 1
      change algebraMap (L ⊗[K] E i) F (l ⊗ₜ[K] e) =
        algebraMap L F l * branchSourceMap K E p e
      change algebraMap (L ⊗[K] E i) F (l ⊗ₜ[K] e) =
        algebraMap L F l * algebraMap (L ⊗[K] E i) F (1 ⊗ₜ[K] e)
      rw [IsScalarTower.algebraMap_apply L (L ⊗[K] E i) F, ← map_mul]
      congr 1
      simp [Algebra.TensorProduct.algebraMap_apply]
  apply (isPurelyInseparable_iff_pow_mem L q).2
  intro y
  letI : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p.asIdeal
  obtain ⟨t, rfl⟩ := p.asIdeal.algebraMap_residueField_surjective y
  exact ht t

end Branch

omit [Finite ι] in
/-- All branch residue fields over the constructed common Galois extension are
finite purely inseparable; finiteness is provided by `branchResidueFieldFinite`. -/
theorem commonGalois_branch_isPurelyInseparable (i : ι)
    (p : Branch K E (L := commonGalois K E) i) :
    IsPurelyInseparable (commonGalois K E) (branchResidueField K E p) :=
  branchResidueField_isPurelyInseparable K E i (separableEmbedding K E i) p

end Algebra.Etale.QuasiFinite
