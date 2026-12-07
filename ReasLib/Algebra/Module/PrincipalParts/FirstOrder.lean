module

public import ReasLib.Algebra.Module.PrincipalParts.Functorial
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The First Principal-Parts Sequence

This leaf owns the first-order principal-parts sequence of a module over a
commutative algebra.  Its maps are defined from the universal first-order
class and the universal property of Kaehler differentials; exactness is a
theorem about those canonical data.

@stack 09CN
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory KaehlerDifferential
namespace PrincipalParts.FirstOrder

section Core

variable {R S M : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

/-- The universal class `m ↦ [m]` in the first principal-parts module. -/
abbrev universalClass (m : M) : PrincipalParts.module R S M 1 :=
  universalDifferential (R := R) (S := S) (M := M) 1 m

/-- The identity of an `S`-module, regarded as an `R`-linear map, has order at most one. -/
theorem id_isDifferentialOperatorOfOrder :
    (LinearMap.restrictScalars R (LinearMap.id : M →ₗ[S] M)).IsDifferentialOperatorOfOrder S 1 := by
  exact (LinearMap.IsDifferentialOperatorOfOrder.id (S := S) (M := M)).le_succ

/-- The canonical projection from first principal parts to the original module. -/
@[stacks 09CN]
noncomputable def projection : PrincipalParts.module R S M 1 →ₗ[S] M :=
  (representingEquiv R S M 1 M).symm
    ⟨LinearMap.restrictScalars R (LinearMap.id : M →ₗ[S] M),
      id_isDifferentialOperatorOfOrder (R := R) (S := S) (M := M)⟩

/-- The first-principal-parts projection sends a universal class back to its source element. -/
@[simp]
theorem projection_apply_universalClass (m : M) :
    projection (R := R) (S := S) (M := M) (universalClass (R := R) (S := S) m) = m := by
  simp [projection, universalClass]

/-- The additive law of the derivation map associated to `m : M`. -/
theorem derivationLinear_map_add (m : M) (s₁ s₂ : S) :
    universalClass (R := R) (S := S) ((s₁ + s₂) • m) -
        (s₁ + s₂) • universalClass (R := R) (S := S) m =
      (universalClass (R := R) (S := S) (s₁ • m) -
          s₁ • universalClass (R := R) (S := S) m) +
        (universalClass (R := R) (S := S) (s₂ • m) -
          s₂ • universalClass (R := R) (S := S) m) := by
  simp only [add_smul, universalClass, map_add]
  abel

/-- The scalar law of the derivation map associated to `m : M`. -/
theorem derivationLinear_map_smul (m : M) (r : R) (s : S) :
    universalClass (R := R) (S := S) ((r • s) • m) -
        (r • s) • universalClass (R := R) (S := S) m =
      r • (universalClass (R := R) (S := S) (s • m) -
        s • universalClass (R := R) (S := S) m) := by
  simp only [smul_assoc, universalClass, map_smul, smul_sub]

/-- The `R`-linear map underlying the derivation associated to `m : M`. -/
def derivationLinear (m : M) : S →ₗ[R] PrincipalParts.module R S M 1 where
  toFun s := universalClass (R := R) (S := S) (s • m) - s • universalClass (R := R) (S := S) m
  map_add' := derivationLinear_map_add (R := R) (S := S) (M := M) m
  map_smul' := derivationLinear_map_smul (R := R) (S := S) (M := M) m

/-- The derivation `s ↦ [s • m] - s • [m]` valued in first principal parts. -/
def derivation (m : M) : Derivation R S (PrincipalParts.module R S M 1) :=
  Derivation.mk' (derivationLinear (R := R) (S := S) (M := M) m) (by
    intro a b
    have h := (LinearMap.isDifferentialOperatorOfOrder_zero_iff
      ((universalDifferential (R := R) (S := S) (M := M) 1).scalarCommutator b)).1
      (universalDifferential_isDifferentialOperatorOfOrder (R := R) (S := S) (M := M) 1 b) a m
    change universalClass (R := R) (S := S) (b • (a • m)) -
        b • universalClass (R := R) (S := S) (a • m) =
      a • (universalClass (R := R) (S := S) (b • m) -
        b • universalClass (R := R) (S := S) m) at h
    change universalClass (R := R) (S := S) ((a * b) • m) -
        (a * b) • universalClass (R := R) (S := S) m = _
    rw [smul_sub] at h
    simp only [derivationLinear, LinearMap.coe_mk, AddHom.coe_mk,
      smul_sub, mul_smul, smul_comm b a] at *
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    abel)

/-- The cotangent component associated to an element of the module. -/
noncomputable def cotangentComponent (m : M) :
    Ω[S⁄R] →ₗ[S] PrincipalParts.module R S M 1 :=
  (linearMapEquivDerivation R S).symm (derivation (R := R) (S := S) (M := M) m)

/-- Evaluation of a cotangent component on a universal differential. -/
theorem cotangentComponent_D (m : M) (s : S) :
    cotangentComponent (R := R) (S := S) (M := M) m (KaehlerDifferential.D R S s) =
      universalClass (R := R) (S := S) (s • m) - s • universalClass (R := R) (S := S) m := by
  exact Derivation.liftKaehlerDifferential_comp_D
    (derivation (R := R) (S := S) (M := M) m) s

/-- Additivity of the cotangent component family. -/
theorem cotangentComponent_add (m₁ m₂ : M) :
    cotangentComponent (R := R) (S := S) (M := M) (m₁ + m₂) =
      cotangentComponent (R := R) (S := S) (M := M) m₁ +
        cotangentComponent (R := R) (S := S) (M := M) m₂ := by
  apply Derivation.liftKaehlerDifferential_unique
  ext s
  change cotangentComponent (R := R) (S := S) (M := M) (m₁ + m₂) (D R S s) =
    (cotangentComponent (R := R) (S := S) (M := M) m₁ +
      cotangentComponent (R := R) (S := S) (M := M) m₂) (D R S s)
  simp only [LinearMap.add_apply, cotangentComponent_D, smul_add, universalClass, map_add]
  abel

/-- Scalar compatibility of the cotangent component family. -/
theorem cotangentComponent_smul (s : S) (m : M) :
    cotangentComponent (R := R) (S := S) (M := M) (s • m) =
      s • cotangentComponent (R := R) (S := S) (M := M) m := by
  apply Derivation.liftKaehlerDifferential_unique
  ext a
  change cotangentComponent (R := R) (S := S) (M := M) (s • m) (D R S a) =
    (s • cotangentComponent (R := R) (S := S) (M := M) m) (D R S a)
  simp only [LinearMap.smul_apply, cotangentComponent_D]
  exact (LinearMap.isDifferentialOperatorOfOrder_zero_iff
    ((universalDifferential (R := R) (S := S) (M := M) 1).scalarCommutator a)).1
    (universalDifferential_isDifferentialOperatorOfOrder (R := R) (S := S) (M := M) 1 a) s m

/-- The `S`-linear family of cotangent components. -/
def cotangentLinear :
    M →ₗ[S] (Ω[S⁄R] →ₗ[S] PrincipalParts.module R S M 1) where
  toFun := cotangentComponent (R := R) (S := S) (M := M)
  map_add' := cotangentComponent_add (R := R) (S := S) (M := M)
  map_smul' := cotangentComponent_smul (R := R) (S := S) (M := M)

/-- The canonical map `Ω[S⁄R] ⊗[S] M → PrincipalParts.module R S M 1`. -/
@[stacks 09CN]
noncomputable def cotangentTo :
    TensorProduct S (Ω[S⁄R]) M →ₗ[S] PrincipalParts.module R S M 1 :=
  (TensorProduct.uncurry (RingHom.id S) M Ω[S⁄R]
      (PrincipalParts.module R S M 1)
      (cotangentLinear (R := R) (S := S) (M := M))).comp
    (TensorProduct.comm S Ω[S⁄R] M).toLinearMap

/-- The cotangent map evaluates a pure tensor using its cotangent component. -/
theorem cotangentTo_tmul (η : Ω[S⁄R]) (m : M) :
    cotangentTo (R := R) (S := S) (M := M) (η ⊗ₜ[S] m) =
      cotangentComponent (R := R) (S := S) (M := M) m η := by
  simp [cotangentTo, cotangentLinear]

/-- The cotangent map sends `d s ⊗ m` to the first-order scalar commutator. -/
theorem cotangentTo_D_tmul (s : S) (m : M) :
    cotangentTo (R := R) (S := S) (M := M) ((KaehlerDifferential.D R S s) ⊗ₜ[S] m) =
      universalClass (R := R) (S := S) (s • m) - s • universalClass (R := R) (S := S) m := by
  rw [cotangentTo_tmul, cotangentComponent_D]

/-- The projection annihilates the image of the cotangent map. -/
theorem projection_comp_cotangentTo :
    (projection (R := R) (S := S) (M := M)).comp (cotangentTo (R := R) (S := S) (M := M)) = 0 := by
  apply TensorProduct.ext'
  intro η m
  have h : (projection (R := R) (S := S) (M := M)).comp
      (cotangentComponent (R := R) (S := S) (M := M) m) = 0 := by
    apply Derivation.liftKaehlerDifferential_unique
    ext s
    simp [LinearMap.compDer, cotangentComponent_D]
  simpa only [LinearMap.comp_apply, cotangentTo_tmul, LinearMap.zero_apply] using
    LinearMap.congr_fun h η

/-- The short complex
`Ω[S⁄R] ⊗[S] M ⟶ PrincipalParts.module R S M 1 ⟶ M` of first principal parts. -/
@[stacks 09CN]
noncomputable abbrev sequence : ShortComplex (ModuleCat S) :=
  ShortComplex.moduleCatMk
    (cotangentTo (R := R) (S := S) (M := M))
    (projection (R := R) (S := S) (M := M))
    (projection_comp_cotangentTo (R := R) (S := S) (M := M))

/-- The first principal-parts row is exact as a sequence of underlying functions. -/
theorem exact :
    Function.Exact (cotangentTo (R := R) (S := S) (M := M))
      (projection (R := R) (S := S) (M := M)) := by
  let I := LinearMap.range (cotangentTo (R := R) (S := S) (M := M))
  let q := I.mkQ
  let t : M →ₗ[S] (PrincipalParts.module R S M 1 ⧸ I) :=
    { toFun := fun m => q (universalClass (R := R) (S := S) m)
      map_add' := by
        intro m n
        simp [universalClass]
      map_smul' := by
        intro s m
        change q (universalClass (R := R) (S := S) (s • m)) =
          s • q (universalClass (R := R) (S := S) m)
        rw [← map_smul, ← sub_eq_zero, ← map_sub]
        apply (Submodule.Quotient.mk_eq_zero I).2
        exact ⟨(KaehlerDifferential.D R S s) ⊗ₜ[S] m, cotangentTo_D_tmul s m⟩ }
  have ht : t.comp (projection (R := R) (S := S) (M := M)) = q := by
    apply PrincipalParts.linearMap_ext 1
    intro m
    change t (projection (R := R) (S := S) (M := M)
      (universalClass (R := R) (S := S) m)) = _
    rw [projection_apply_universalClass]
    rfl
  apply LinearMap.exact_of_comp_of_mem_range
    (projection_comp_cotangentTo (R := R) (S := S) (M := M))
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero I).1
  change q x = 0
  rw [← ht, LinearMap.comp_apply, hx, map_zero]

/-- The cotangent map into first principal parts is injective. -/
theorem cotangentTo_injective :
    Function.Injective (cotangentTo (R := R) (S := S) (M := M)) := by
  -- Twist the S-action on the additive product by the universal derivation.
  -- Its restriction to R is the usual action since d(algebraMap r) = 0.
  let T := TensorProduct S (Ω[S⁄R]) M
  let J := T × M
  letI moduleJ : Module S J := {
    smul s x := (s • x.1 - (D R S s) ⊗ₜ[S] x.2, s • x.2)
    one_smul x := by
      change ((1 : S) • x.1 - (D R S 1) ⊗ₜ[S] x.2, (1 : S) • x.2) = x
      apply Prod.ext <;> simp [Derivation.map_one_eq_zero]
    mul_smul a b x := by
      apply Prod.ext
      · change (a * b) • x.1 - (D R S (a * b)) ⊗ₜ[S] x.2 =
          a • (b • x.1 - (D R S b) ⊗ₜ[S] x.2) -
            (D R S a) ⊗ₜ[S] (b • x.2)
        simp only [Derivation.leibniz, TensorProduct.add_tmul,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_sub, mul_smul]
        abel
      · exact mul_smul a b x.2
    smul_zero s := by
      change (s • (0 : T) - (D R S s) ⊗ₜ[S] (0 : M), s • (0 : M)) = (0, 0)
      apply Prod.ext <;> simp
    smul_add s x y := by
      apply Prod.ext
      · change s • (x.1 + y.1) - (D R S s) ⊗ₜ[S] (x.2 + y.2) = _
        simp only [smul_add, TensorProduct.tmul_add]
        change _ = (s • x.1 - (D R S s) ⊗ₜ[S] x.2) +
          (s • y.1 - (D R S s) ⊗ₜ[S] y.2)
        abel
      · exact smul_add s x.2 y.2
    add_smul a b x := by
      apply Prod.ext
      · change (a + b) • x.1 - (D R S (a + b)) ⊗ₜ[S] x.2 = _
        simp only [add_smul, map_add, TensorProduct.add_tmul]
        change _ = (a • x.1 - (D R S a) ⊗ₜ[S] x.2) +
          (b • x.1 - (D R S b) ⊗ₜ[S] x.2)
        abel
      · exact add_smul a b x.2
    zero_smul x := by
      change ((0 : S) • x.1 - (D R S 0) ⊗ₜ[S] x.2, (0 : S) • x.2) = (0, 0)
      apply Prod.ext <;> simp
  }
  -- Pin the parent actions as well: the default Prod actions are componentwise.
  letI : SMul S J := moduleJ.toSMul
  letI : MulAction S J := moduleJ.toMulAction
  letI : DistribMulAction S J := moduleJ.toDistribMulAction
  letI : DistribSMul S J := { moduleJ.toDistribMulAction with }
  letI : SMulZeroClass S J := { moduleJ.toDistribMulAction with }
  letI sourceModuleJ : Module R J := Module.compHom J (algebraMap R S)
  letI : SMul R J := sourceModuleJ.toSMul
  letI : MulAction R J := sourceModuleJ.toMulAction
  letI : DistribMulAction R J := sourceModuleJ.toDistribMulAction
  letI : DistribSMul R J := { sourceModuleJ.toDistribMulAction with }
  letI : SMulZeroClass R J := { sourceModuleJ.toDistribMulAction with }
  letI : IsScalarTower R S J := IsScalarTower.of_compHom R S J
  let E : M →ₗ[R] J :=
    { toFun := fun m => (0, m)
      map_add' := fun m n => by
        change ((0 : T), m + n) = (0 + 0, m + n)
        simp
      map_smul' := fun r m => by
        change ((0 : T), r • m) =
          ((algebraMap R S r) • (0 : T) -
            (D R S (algebraMap R S r)) ⊗ₜ[S] m, (algebraMap R S r) • m)
        simp [Derivation.map_algebraMap, IsScalarTower.algebraMap_smul S] }
  have hE : E.IsDifferentialOperatorOfOrder S 1 := by
    rw [LinearMap.isDifferentialOperatorOfOrder_succ_iff]
    intro s
    rw [LinearMap.isDifferentialOperatorOfOrder_zero_iff]
    intro a m
    apply Prod.ext
    · change 0 - (s • (0 : T) - (D R S s) ⊗ₜ[S] (a • m)) =
        a • (0 - (s • (0 : T) - (D R S s) ⊗ₜ[S] m)) -
          (D R S a) ⊗ₜ[S] (s • m - s • m)
      simp [TensorProduct.tmul_smul]
    · change s • (a • m) - s • (a • m) = a • (s • m - s • m)
      simp
  let F := (representingEquiv R S M 1 J).symm ⟨E, hE⟩
  have hF (m : M) : F (universalClass (R := R) (S := S) m) = (0, m) := by
    exact representingEquiv_symm_apply_universalDifferential 1 ⟨E, hE⟩ m
  let i : T →ₗ[S] J :=
    { toFun := fun z => (z, 0)
      map_add' := fun x y => by
        change (x + y, (0 : M)) = (x + y, 0 + 0)
        simp
      map_smul' := fun s z => by
        change (s • z, (0 : M)) =
          (s • z - (D R S s) ⊗ₜ[S] (0 : M), s • (0 : M))
        apply Prod.ext <;> simp }
  have hcomp : F.comp (cotangentTo (R := R) (S := S) (M := M)) = i := by
    apply TensorProduct.ext'
    intro η m
    have h : F.comp (cotangentComponent (R := R) (S := S) (M := M) m) =
        i.comp ((TensorProduct.mk S (Ω[S⁄R]) M).flip m) := by
      apply Derivation.liftKaehlerDifferential_unique
      apply Derivation.ext
      intro s
      change F (cotangentComponent (R := R) (S := S) (M := M) m (D R S s)) =
        i (((TensorProduct.mk S (Ω[S⁄R]) M).flip m) (D R S s))
      rw [LinearMap.flip_apply, TensorProduct.mk_apply, cotangentComponent_D,
        map_sub, map_smul, hF, hF]
      change ((0 : T) - (s • (0 : T) - (D R S s) ⊗ₜ[S] m), s • m - s • m) =
        ((D R S s) ⊗ₜ[S] m, 0)
      apply Prod.ext <;> simp
    simpa only [LinearMap.comp_apply, cotangentTo_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply] using LinearMap.congr_fun h η
  intro x y hxy
  have h := congrArg F hxy
  change (F.comp (cotangentTo (R := R) (S := S) (M := M))) x =
    (F.comp (cotangentTo (R := R) (S := S) (M := M))) y at h
  rw [hcomp] at h
  exact congrArg Prod.fst h

/-- The first-principal-parts projection is surjective. -/
theorem projection_surjective :
    Function.Surjective (projection (R := R) (S := S) (M := M)) := by
  intro m
  exact ⟨universalClass (R := R) (S := S) m, projection_apply_universalClass m⟩

/-- The first principal-parts sequence is short exact. -/
@[stacks 09CN]
theorem shortExact : (sequence (R := R) (S := S) (M := M)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
      (exact (R := R) (S := S) (M := M))
  · exact (Preadditive.mono_iff_injective _).2 (cotangentTo_injective (R := R) (S := S) (M := M))
  · exact (Preadditive.epi_iff_surjective _).2 (projection_surjective (R := R) (S := S) (M := M))

end Core

section Functoriality

variable {R S M N : Type u}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
variable [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/-- Naturality of the first-principal-parts projection. -/
theorem projection_naturality (f : M →ₗ[S] N) :
    (projection (R := R) (S := S) (M := N)).comp
        (PrincipalParts.map (R := R) (S := S) 1 f :
          PrincipalParts.module R S M 1 →ₗ[S] PrincipalParts.module R S N 1) =
      f.comp (projection (R := R) (S := S) (M := M)) := by
  apply PrincipalParts.linearMap_ext 1
  intro m
  simp [PrincipalParts.map]

/-- Naturality of the cotangent map. -/
theorem cotangentTo_naturality (f : M →ₗ[S] N) :
    (cotangentTo (R := R) (S := S) (M := N)).comp
        (TensorProduct.map (LinearMap.id : Ω[S⁄R] →ₗ[S] Ω[S⁄R]) f) =
      (PrincipalParts.map (R := R) (S := S) 1 f :
        PrincipalParts.module R S M 1 →ₗ[S] PrincipalParts.module R S N 1).comp
        (cotangentTo (R := R) (S := S) (M := M)) := by
  apply TensorProduct.ext'
  intro η m
  have h : (cotangentComponent (R := R) (S := S) (M := N) (f m)) =
      (PrincipalParts.map (R := R) (S := S) 1 f).comp
        (cotangentComponent (R := R) (S := S) (M := M) m) := by
    apply Derivation.liftKaehlerDifferential_unique
    ext s
    simp [LinearMap.compDer, cotangentComponent_D, universalClass, PrincipalParts.map]
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    cotangentTo_tmul] using LinearMap.congr_fun h η

/-- Compatibility of the first two components of the induced sequence map. -/
theorem sequenceMap_comm₁₂ (f : M →ₗ[S] N) :
    ModuleCat.ofHom (TensorProduct.map (LinearMap.id : Ω[S⁄R] →ₗ[S] Ω[S⁄R]) f) ≫
        (sequence (R := R) (S := S) (M := N)).f =
      (sequence (R := R) (S := S) (M := M)).f ≫
        ModuleCat.ofHom (PrincipalParts.map (R := R) (S := S) 1 f :
          PrincipalParts.module R S M 1 →ₗ[S] PrincipalParts.module R S N 1) := by
  exact ModuleCat.hom_ext (cotangentTo_naturality (R := R) (S := S) f)

/-- Compatibility of the last two components of the induced sequence map. -/
theorem sequenceMap_comm₂₃ (f : M →ₗ[S] N) :
    ModuleCat.ofHom (PrincipalParts.map (R := R) (S := S) 1 f :
        PrincipalParts.module R S M 1 →ₗ[S] PrincipalParts.module R S N 1) ≫
        (sequence (R := R) (S := S) (M := N)).g =
      (sequence (R := R) (S := S) (M := M)).g ≫ ModuleCat.ofHom f := by
  exact ModuleCat.hom_ext (projection_naturality (R := R) (S := S) f)

/-- The morphism of first principal-parts sequences induced by an `S`-linear map. -/
noncomputable def sequenceMap (f : M →ₗ[S] N) :
    sequence (R := R) (S := S) (M := M) ⟶ sequence (R := R) (S := S) (M := N) :=
  ShortComplex.Hom.mk
    (ModuleCat.ofHom (TensorProduct.map (LinearMap.id : Ω[S⁄R] →ₗ[S] Ω[S⁄R]) f))
    (ModuleCat.ofHom (PrincipalParts.map (R := R) (S := S) 1 f :
      PrincipalParts.module R S M 1 →ₗ[S] PrincipalParts.module R S N 1))
    (ModuleCat.ofHom f)
    (sequenceMap_comm₁₂ (R := R) (S := S) (M := M) (N := N) f)
    (sequenceMap_comm₂₃ (R := R) (S := S) (M := M) (N := N) f)

end Functoriality

end PrincipalParts.FirstOrder
