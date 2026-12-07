module

public import ReasLib.LinearAlgebra.ExteriorAlgebra.BaseChange
public import ReasLib.LinearAlgebra.ExteriorPower.RestrictScalars

/-!
# Exterior powers and base change

The forward comparison extends the alternating product of pure tensors. Its
inverse restricts the explicit exterior-algebra comparison to a homogeneous
degree, using `ExteriorAlgebra.liftAlternating` for the degree projection.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace exteriorPower

/-- Apply a specified linear equivalence to every entry of an exterior product. -/
noncomputable def mapEquiv {R : Type u} [CommRing R]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (p : ℕ) (equiv : M ≃ₗ[R] N) :
    (⋀[R]^p M) ≃ₗ[R] ⋀[R]^p N where
  toFun := map p equiv.toLinearMap
  invFun := map p equiv.symm.toLinearMap
  map_add' := (map p equiv.toLinearMap).map_add
  map_smul' := (map p equiv.toLinearMap).map_smul
  left_inv vector := by
    change ((map p equiv.symm.toLinearMap).comp (map p equiv.toLinearMap)) vector = vector
    rw [← map_comp]
    have composition : equiv.symm.toLinearMap.comp equiv.toLinearMap = LinearMap.id := by
      ext entry
      exact equiv.symm_apply_apply entry
    rw [composition, map_id]
    rfl
  right_inv vector := by
    change ((map p equiv.toLinearMap).comp (map p equiv.symm.toLinearMap)) vector = vector
    rw [← map_comp]
    have composition : equiv.toLinearMap.comp equiv.symm.toLinearMap = LinearMap.id := by
      ext entry
      exact equiv.apply_symm_apply entry
    rw [composition, map_id]
    rfl

variable (R : Type u) (S : Type v) (M : Type w)
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module R M]

/-- Projection from the exterior algebra onto its specified homogeneous degree. -/
noncomputable def degreeProjection (p : ℕ) :
    ExteriorAlgebra R M →ₗ[R] ⋀[R]^p M :=
  ExteriorAlgebra.liftAlternating (Function.update 0 p (ιMulti R p))

/-- The homogeneous projection fixes the corresponding exterior generators. -/
@[simp]
theorem degreeProjection_ιMulti (p : ℕ) (vectors : Fin p → M) :
    degreeProjection R M p (ExteriorAlgebra.ιMulti R p vectors) = ιMulti R p vectors := by
  simp [degreeProjection]

/-- The canonical scalar-extension map on exterior powers. -/
noncomputable def baseChangeHom (p : ℕ) :
    S ⊗[R] (⋀[R]^p M) →ₗ[S] ⋀[S]^p (S ⊗[R] M) := by
  letI := RestrictScalars.moduleOrig R S (⋀[S]^p (S ⊗[R] M))
  exact
    (restrictScalarsMap (R := R) (S := S) p (TensorProduct.mk R S M 1)).liftBaseChange S

/-- The inverse comparison, given by the exterior-algebra inverse followed by
the base change of the homogeneous projection. -/
noncomputable def baseChangeInv (p : ℕ) :
    (⋀[S]^p (S ⊗[R] M)) →ₗ[S] S ⊗[R] (⋀[R]^p M) :=
  ((degreeProjection R M p).baseChange S).comp
    (((TensorProduct.isBaseChange R M S).exteriorAlgebraEquiv).symm.toLinearMap.comp
      (Submodule.subtype (⋀[S]^p (S ⊗[R] M))))

/-- The forward exterior-power map on pure generators, proved from its alternating
universal property rather than from a scalar-restriction comparison theorem. -/
theorem baseChangeHom_tmul_ιMulti (p : ℕ) (scalar : S) (vectors : Fin p → M) :
    baseChangeHom R S M p (scalar ⊗ₜ[R] ιMulti R p vectors) =
      scalar • ιMulti S p (fun index ↦ 1 ⊗ₜ[R] vectors index) := by
  let originalModule : Module S (⋀[S]^p (S ⊗[R] M)) := inferInstance
  let restrictedModule : Module R (RestrictScalars R S (⋀[S]^p (S ⊗[R] M))) :=
    @RestrictScalars.module R S (⋀[S]^p (S ⊗[R] M)) _ _ _ _ originalModule
  letI := @RestrictScalars.moduleOrig R S (⋀[S]^p (S ⊗[R] M)) _ _ originalModule
  change scalar • (restrictScalarsMap (R := R) (S := S) p
    (TensorProduct.mk R S M 1) (ιMulti R p vectors)) = _
  congr 1
  dsimp only [restrictScalarsMap]
  exact @alternatingMapLinearEquiv_apply_ιMulti R _ p M
    (RestrictScalars R S (⋀[S]^p (S ⊗[R] M))) _ _ _ restrictedModule _ vectors

/-- The full exterior-algebra comparison on a homogeneous pure tensor. -/
theorem exteriorAlgebraEquiv_tmul_ιMulti (p : ℕ) (scalar : S) (vectors : Fin p → M) :
    (TensorProduct.isBaseChange R M S).exteriorAlgebraEquiv
        (scalar ⊗ₜ[R] ExteriorAlgebra.ιMulti R p vectors) =
      scalar • ExteriorAlgebra.ιMulti S p (fun index ↦ 1 ⊗ₜ[R] vectors index) := by
  induction p generalizing scalar with
  | zero =>
    simp only [ExteriorAlgebra.ιMulti_zero_apply]
    have h : scalar ⊗ₜ[R] (1 : ExteriorAlgebra R M) =
        scalar • (1 : S ⊗[R] ExteriorAlgebra R M) := by
      simp [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul]
    rw [h, map_smul, map_one]
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    have ht : scalar ⊗ₜ[R]
        (ExteriorAlgebra.ι R (vectors 0) * ExteriorAlgebra.ιMulti R p (Matrix.vecTail vectors)) =
        (scalar ⊗ₜ[R] ExteriorAlgebra.ι R (vectors 0)) *
          (1 ⊗ₜ[R] ExteriorAlgebra.ιMulti R p (Matrix.vecTail vectors)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [ht, map_mul, IsBaseChange.exteriorAlgebraEquiv_tmul_ι, ih]
    simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail, Function.comp_def]

/-- The specified inverse on homogeneous generators whose entries are pure tensors. -/
theorem baseChangeInv_ιMulti (p : ℕ) (scalars : Fin p → S) (vectors : Fin p → M) :
    baseChangeInv R S M p
        (ιMulti S p (fun index ↦ scalars index ⊗ₜ[R] vectors index)) =
      (∏ index, scalars index) ⊗ₜ[R] ιMulti R p vectors := by
  have h : (TensorProduct.isBaseChange R M S).exteriorAlgebraEquiv.symm
      (ExteriorAlgebra.ιMulti S p (fun index ↦ 1 ⊗ₜ[R] vectors index)) =
        1 ⊗ₜ[R] ExteriorAlgebra.ιMulti R p vectors := by
    apply (TensorProduct.isBaseChange R M S).exteriorAlgebraEquiv.injective
    simp [exteriorAlgebraEquiv_tmul_ιMulti]
  have hpure : (fun index ↦ scalars index ⊗ₜ[R] vectors index) =
      (fun index ↦ scalars index • (1 ⊗ₜ[R] vectors index)) := by
    funext index
    simp [TensorProduct.smul_tmul']
  rw [hpure, AlternatingMap.map_smul_univ, map_smul]
  change (∏ index, scalars index) •
    ((degreeProjection R M p).baseChange S)
      ((TensorProduct.isBaseChange R M S).exteriorAlgebraEquiv.symm
        (ExteriorAlgebra.ιMulti S p (fun index ↦ 1 ⊗ₜ[R] vectors index))) = _
  rw [h, LinearMap.baseChange_tmul, degreeProjection_ιMulti]
  simp [TensorProduct.smul_tmul']

/-- The two specified maps are inverse on the scalar-extension source. -/
theorem baseChangeInv_comp_baseChangeHom (p : ℕ) :
    (baseChangeInv R S M p).comp (baseChangeHom R S M p) = LinearMap.id := by
  apply TensorProduct.AlgebraTensorModule.curry_injective
  apply LinearMap.ext
  intro scalar
  apply exteriorPower.linearMap_ext
  ext vectors
  change baseChangeInv R S M p
    (baseChangeHom R S M p (scalar ⊗ₜ[R] ιMulti R p vectors)) = _
  rw [baseChangeHom_tmul_ιMulti, map_smul]
  rw [baseChangeInv_ιMulti R S M p (fun _ ↦ 1) vectors]
  simp [TensorProduct.smul_tmul']

/-- The two specified maps are inverse on the target exterior power. -/
theorem baseChangeHom_comp_baseChangeInv (p : ℕ) :
    (baseChangeHom R S M p).comp (baseChangeInv R S M p) = LinearMap.id := by
  classical
  have hspan : Submodule.span S (Set.range (TensorProduct.mk R S M 1)) = ⊤ := by
    apply top_le_iff.mp
    intro x hx
    clear hx
    induction x using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul scalar m =>
      simpa only [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        Submodule.smul_mem (Submodule.span S (Set.range (TensorProduct.mk R S M 1))) scalar
          (Submodule.subset_span (Set.mem_range_self m))
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  apply LinearMap.ext_on (ιMulti_span_of_span S p (S ⊗[R] M) hspan)
  rintro _ ⟨vectors, hvectors, rfl⟩
  have hv : ∀ i, ∃ m : M, (1 ⊗ₜ[R] m : S ⊗[R] M) = vectors i := by
    intro i
    exact hvectors (Set.mem_range_self i)
  choose m hm using hv
  have hvec : vectors = fun i ↦ 1 ⊗ₜ[R] m i := funext fun i ↦ (hm i).symm
  subst vectors
  change baseChangeHom R S M p
    (baseChangeInv R S M p (ιMulti S p (fun i ↦ 1 ⊗ₜ[R] m i))) = _
  rw [baseChangeInv_ιMulti R S M p (fun _ ↦ 1) m, baseChangeHom_tmul_ιMulti]
  simp

/-- Exterior powers commute with arbitrary scalar extension, with both maps
specified independently of the inverse laws. -/
noncomputable def baseChangeEquiv (p : ℕ) :
    S ⊗[R] (⋀[R]^p M) ≃ₗ[S] ⋀[S]^p (S ⊗[R] M) where
  toFun := baseChangeHom R S M p
  invFun := baseChangeInv R S M p
  map_add' := (baseChangeHom R S M p).map_add
  map_smul' := (baseChangeHom R S M p).map_smul
  left_inv := fun x ↦ LinearMap.congr_fun (baseChangeInv_comp_baseChangeHom R S M p) x
  right_inv := fun x ↦ LinearMap.congr_fun (baseChangeHom_comp_baseChangeInv R S M p) x

/-- The forward comparison on exterior generators. -/
theorem baseChangeEquiv_tmul_ιMulti (p : ℕ) (scalar : S) (vectors : Fin p → M) :
    baseChangeEquiv R S M p (scalar ⊗ₜ[R] ιMulti R p vectors) =
      scalar • ιMulti S p (fun index ↦ 1 ⊗ₜ[R] vectors index) :=
  baseChangeHom_tmul_ιMulti R S M p scalar vectors

/-- The inverse comparison on exterior generators with pure-tensor entries. -/
theorem baseChangeEquiv_symm_ιMulti (p : ℕ) (scalars : Fin p → S)
    (vectors : Fin p → M) :
    (baseChangeEquiv R S M p).symm
        (ιMulti S p (fun index ↦ scalars index ⊗ₜ[R] vectors index)) =
      (∏ index, scalars index) ⊗ₜ[R] ιMulti R p vectors :=
  baseChangeInv_ιMulti R S M p scalars vectors

end exteriorPower
