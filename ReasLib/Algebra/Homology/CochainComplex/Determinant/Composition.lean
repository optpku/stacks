module

public import ReasLib.Algebra.Homology.CochainComplex.Module
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.ShortExact
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Invertible
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of determinant maps for two-term cochain complexes

This leaf owns the source-independent two-term determinant comparison.  The admissibility
predicate records the three degreewise hypotheses used by the Stacks Project, while the
determinant map is the contravariant map on determinant lines.  The chapter entry is therefore a
thin recall of `map_comp` rather than a second chapter-local determinant construction.

@stack 0FJL
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Module.Determinant TensorProduct

universe u v w

namespace CochainComplex.Determinant

variable {R : Type u} [CommRing R]

local notation "Cpx" => CochainComplex (ModuleCat R) ℤ

/-! ## Determinant lines -/

/- The determinant line is the two-term map `det(K⁻¹) → det(K⁰)`. -/
/-- The determinant line of a cochain complex supported in degrees `-1` and `0`. -/
@[stacks 0FJJ "determinant line of a two-term complex",
  stacks 0FJL "determinant line of a two-term complex"]
abbrev line (K : Cpx)
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)] : Type _ :=
  det[R](K.X (-1)) →ₗ[R] det[R](K.X 0)

/-! ## Admissibility -/

/-- The differential of a cochain map carries the degree `-1` kernel into the degree `0` kernel. -/
theorem kernelDifferential_mem {K L : Cpx} (a : K ⟶ L)
    (x : LinearMap.ker (a.f (-1)).hom) :
    (K.d (-1) 0).hom x ∈ LinearMap.ker (a.f 0).hom := by
  have h := congrArg (fun f : K.X (-1) ⟶ L.X 0 ↦ f.hom x.val)
    (a.comm (-1) 0).symm
  change (a.f 0).hom ((K.d (-1) 0).hom x.val) = 0
  change (a.f 0).hom ((K.d (-1) 0).hom x.val) =
    (L.d (-1) 0).hom ((a.f (-1)).hom x.val) at h
  have hx : (a.f (-1)).hom x.val = 0 := x.property
  simpa only [hx, map_zero] using h
-- Proof strategy: evaluate the cochain-map square `a.comm (-1) 0` on `x`;
-- its right-hand side is zero because `x ∈ ker(a⁻¹)`.

/-- The kernel differential of a cochain map in the two-term window. -/
@[stacks 0FJJ "kernel differential of a two-term map",
  stacks 0FJL "kernel differential of a two-term map"]
def kernelDifferential {K L : Cpx} (a : K ⟶ L) :
    LinearMap.ker (a.f (-1)).hom →ₗ[R] LinearMap.ker (a.f 0).hom :=
  LinearMap.codRestrict
    (LinearMap.ker (a.f 0).hom)
    ((K.d (-1) 0).hom.comp (LinearMap.ker (a.f (-1)).hom).subtype)
    (kernelDifferential_mem a)

/-- The three Stacks hypotheses on a morphism of two-term complexes: both components are
surjective and the induced differential on the kernel row is bijective. -/
@[stacks 0FJJ "admissible morphism of two-term complexes",
  stacks 0FJL "admissible morphism of two-term complexes"]
structure IsAdmissible {K L : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    (a : K ⟶ L) : Prop where
  mapNegOne_surjective : Function.Surjective (a.f (-1)).hom
  mapZero_surjective : Function.Surjective (a.f 0).hom
  kernelDifferential_bijective : Function.Bijective (kernelDifferential a)

/-- Admissibility is stable under composition of cochain maps. -/
theorem IsAdmissible.comp {K L M : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [M.IsStrictlyGE (-1)] [M.IsStrictlyLE 0]
    {a : K ⟶ L} {b : L ⟶ M} (ha : IsAdmissible a) (hb : IsAdmissible b) :
    IsAdmissible (a ≫ b) := by
  let an := (a.f (-1)).hom
  let az := (a.f 0).hom
  let bn := (b.f (-1)).hom
  let bz := (b.f 0).hom
  let dK := (K.d (-1) 0).hom
  let dL := (L.d (-1) 0).hom
  have hd (x : K.X (-1)) : az (dK x) = dL (an x) := by
    exact congrArg (fun f : K.X (-1) ⟶ L.X 0 ↦ f.hom x) (a.comm (-1) 0).symm
  refine
    { mapNegOne_surjective := hb.mapNegOne_surjective.comp ha.mapNegOne_surjective
      mapZero_surjective := hb.mapZero_surjective.comp ha.mapZero_surjective
      kernelDifferential_bijective := ⟨?_, ?_⟩ }
  · apply (injective_iff_map_eq_zero (kernelDifferential (a ≫ b))).mpr
    intro x hx
    have hx' : dK x.val = 0 := congrArg Subtype.val hx
    have hxker : bn (an x.val) = 0 := x.property
    let y : LinearMap.ker bn := ⟨an x.val, hxker⟩
    have hdy : kernelDifferential b y = 0 := by
      apply Subtype.ext
      change dL (an x.val) = 0
      rw [← hd, hx', map_zero]
    have hy : y = 0 := hb.kernelDifferential_bijective.1
      (hdy.trans (map_zero _).symm)
    have han : an x.val = 0 := congrArg Subtype.val hy
    let z : LinearMap.ker an := ⟨x.val, han⟩
    have hdz : kernelDifferential a z = 0 := by
      apply Subtype.ext
      exact hx'
    have hz : z = 0 := ha.kernelDifferential_bijective.1
      (hdz.trans (map_zero _).symm)
    apply Subtype.ext
    exact congrArg (fun t : LinearMap.ker an ↦ t.val) hz
  · intro x
    have hxker : bz (az x.val) = 0 := x.property
    let z : LinearMap.ker bz := ⟨az x.val, hxker⟩
    obtain ⟨y, hy⟩ := hb.kernelDifferential_bijective.2 z
    have hy' : dL y.val = az x.val := congrArg Subtype.val hy
    obtain ⟨t, ht⟩ := ha.mapNegOne_surjective y.val
    have hres : az (x.val - dK t) = 0 := by
      rw [map_sub, hd, ht, hy', sub_self]
    obtain ⟨u, hu⟩ := ha.kernelDifferential_bijective.2 ⟨x.val - dK t, hres⟩
    have hu' : dK u.val = x.val - dK t := congrArg Subtype.val hu
    have hua : an u.val = 0 := u.property
    refine ⟨⟨t + u.val, ?_⟩, ?_⟩
    · change bn (an (t + u.val)) = 0
      rw [map_add, hua, add_zero, ht]
      exact y.property
    · apply Subtype.ext
      change dK (t + u.val) = x.val
      rw [map_add, hu']
      abel
-- Proof strategy: compose the two degreewise surjections.  For the kernel
-- differential, prove injectivity by successively applying the injective kernel
-- differentials of `b` and `a`; prove surjectivity by lifting through `b` and
-- correcting the residual kernel term through `a`.

/-- A surjection onto a projective module admits a retraction to its kernel. -/
theorem exists_kernel_retraction_of_surjective {S M N : Type*} [Semiring S]
    [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [Module.Projective S N]
    (f : M →ₗ[S] N) (hf : Function.Surjective f) :
    ∃ p : M →ₗ[S] LinearMap.ker f,
      p.comp (LinearMap.ker f).subtype = LinearMap.id := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f (LinearMap.id : N →ₗ[S] N) hf
  have hs' (x : N) : f (s x) = x := DFunLike.congr_fun hs x
  let p : M →ₗ[S] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - s.comp f)
      (fun x ↦ by simp only [LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.comp_apply, map_sub, hs', sub_self])
  refine ⟨p, ?_⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change x.val - s (f x.val) = x.val
  rw [x.property, map_zero, sub_zero]

/-- A surjection onto a projective module has a finite kernel if its source is finite. -/
theorem finite_kernel_of_surjective {M N : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Projective R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Module.Finite R (LinearMap.ker f) := by
  obtain ⟨p, hp⟩ := exists_kernel_retraction_of_surjective f hf
  exact Module.Finite.of_surjective p fun x ↦
    ⟨x.val, DFunLike.congr_fun hp x⟩
-- Proof strategy: split `f` using projectivity of `N`, identify `M` with the
-- product of `ker f` and `N`, and transport finiteness to the kernel summand.

/-- A surjection between projective modules makes its kernel projective. -/
theorem projective_kernel_of_surjective {M N : Type*}
    [AddCommGroup M] [Module R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Projective R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Module.Projective R (LinearMap.ker f) := by
  obtain ⟨p, hp⟩ := exists_kernel_retraction_of_surjective f hf
  exact Module.Projective.of_split (LinearMap.ker f).subtype p hp
-- Proof strategy: split the surjection using projectivity of `N`; the resulting
-- idempotent exhibits `ker f` as a direct summand of the projective module `M`.

/-! ## The canonical map -/

/-- The value of the contravariant determinant map on a determinant-line element.

The two short-exact determinant comparisons are the canonical `tensorIsoOfExact` maps for the
degree `-1` and `0` kernel rows, and the kernel differential contributes the middle determinant
factor.  The local kernel instances are consequences of the admissibility surjections; they are
proof-local data, not global instance owners. -/
@[stacks 0FJJ "value of the determinant comparison",
  stacks 0FJL "value of the determinant comparison"]
noncomputable def apply {K L : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)]
    [Module.Finite R (L.X (-1))] [Module.Projective R (L.X (-1))]
    [Module.Finite R (L.X 0)] [Module.Projective R (L.X 0)]
    (a : K ⟶ L) (ha : IsAdmissible a) (φ : line L) : line K :=
  -- Local instance justification (proof-local temporary data): admissibility supplies the
  -- surjection needed to derive finite/projective kernel instances for this map only.
  letI : Module.Finite R (LinearMap.ker (a.f (-1)).hom) :=
    finite_kernel_of_surjective (a.f (-1)).hom ha.mapNegOne_surjective
  -- Local instance justification (proof-local temporary data): the same kernel is a split
  -- summand of the finite-projective source term.
  letI : Module.Projective R (LinearMap.ker (a.f (-1)).hom) :=
    projective_kernel_of_surjective (a.f (-1)).hom ha.mapNegOne_surjective
  -- Local instance justification (proof-local temporary data): the degree `0` admissibility
  -- surjection gives the finite kernel instance used by the second determinant row.
  letI : Module.Finite R (LinearMap.ker (a.f 0).hom) :=
    finite_kernel_of_surjective (a.f 0).hom ha.mapZero_surjective
  -- Local instance justification (proof-local temporary data): the degree `0` kernel is likewise
  -- a split projective summand and must not be installed globally from a proof argument.
  letI : Module.Projective R (LinearMap.ker (a.f 0).hom) :=
    projective_kernel_of_surjective (a.f 0).hom ha.mapZero_surjective
  let kerDet :=
    Module.Determinant.mapIso
      (LinearEquiv.ofBijective (kernelDifferential a) ha.kernelDifferential_bijective)
  let detNeg :=
    Module.Determinant.tensorIsoOfExact
      (LinearMap.ker (a.f (-1)).hom).subtype
      (a.f (-1)).hom
      (LinearMap.ker (a.f (-1)).hom).injective_subtype
      ha.mapNegOne_surjective
      (LinearMap.exact_subtype_ker_map (a.f (-1)).hom)
  let detZero :=
    Module.Determinant.tensorIsoOfExact
      (LinearMap.ker (a.f 0).hom).subtype
      (a.f 0).hom
      (LinearMap.ker (a.f 0).hom).injective_subtype
      ha.mapZero_surjective
      (LinearMap.exact_subtype_ker_map (a.f 0).hom)
  detZero.toLinearMap.comp
    ((TensorProduct.map kerDet.toLinearMap φ).comp detNeg.symm.toLinearMap)

/-- Additivity of the determinant-map value in its determinant-line argument. -/
theorem apply_add {K L : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)]
    [Module.Finite R (L.X (-1))] [Module.Projective R (L.X (-1))]
    [Module.Finite R (L.X 0)] [Module.Projective R (L.X 0)]
    (a : K ⟶ L) (ha : IsAdmissible a) (φ ψ : line L) :
    apply a ha (φ + ψ) = apply a ha φ + apply a ha ψ := by
  apply LinearMap.ext
  intro x
  simp only [apply, LinearMap.comp_apply, TensorProduct.map_add_right,
    LinearMap.add_apply, map_add]
-- Proof strategy: unfold `apply`; use additivity of `TensorProduct.map` in the
-- determinant-line map and linearity of the two short-exact comparison maps.

/-- Scalar linearity of the determinant-map value in its determinant-line argument. -/
theorem apply_smul {K L : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)]
    [Module.Finite R (L.X (-1))] [Module.Projective R (L.X (-1))]
    [Module.Finite R (L.X 0)] [Module.Projective R (L.X 0)]
    (a : K ⟶ L) (ha : IsAdmissible a) (r : R) (φ : line L) :
    apply a ha (r • φ) = r • apply a ha φ := by
  apply LinearMap.ext
  intro x
  simp only [apply, LinearMap.comp_apply, TensorProduct.map_smul_right,
    LinearMap.smul_apply, map_smul]
-- Proof strategy: unfold `apply`; move the scalar through `TensorProduct.map`
-- and the two linear-equivalence maps, then use `LinearMap.map_smul`.

/-- The contravariant determinant map attached to an admissible cochain map. -/
@[stacks 0FJJ "contravariant determinant map",
  stacks 0FJL "contravariant determinant map"]
noncomputable def map {K L : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)]
    [Module.Finite R (L.X (-1))] [Module.Projective R (L.X (-1))]
    [Module.Finite R (L.X 0)] [Module.Projective R (L.X 0)]
    (a : K ⟶ L) (ha : IsAdmissible a) : line L →ₗ[R] line K where
  toFun := apply a ha
  map_add' := apply_add a ha
  map_smul' := apply_smul a ha

set_option maxRecDepth 2048 in
/-- The actual tensor-and-arrow comparison on determinant lines. Both directions are
composites of the existing determinant row equivalences and tensor cancellation. -/
noncomputable def mapTensorEquiv {K L : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)]
    [Module.Finite R (L.X (-1))] [Module.Projective R (L.X (-1))]
    [Module.Finite R (L.X 0)] [Module.Projective R (L.X 0)]
    (a : K ⟶ L) (ha : IsAdmissible a) :
    line L ≃ₗ[R] line K :=
  letI : Module.Finite R (LinearMap.ker (a.f (-1)).hom) :=
    finite_kernel_of_surjective (a.f (-1)).hom ha.mapNegOne_surjective
  letI : Module.Projective R (LinearMap.ker (a.f (-1)).hom) :=
    projective_kernel_of_surjective (a.f (-1)).hom ha.mapNegOne_surjective
  letI : Module.Finite R (LinearMap.ker (a.f 0).hom) :=
    finite_kernel_of_surjective (a.f 0).hom ha.mapZero_surjective
  letI : Module.Projective R (LinearMap.ker (a.f 0).hom) :=
    projective_kernel_of_surjective (a.f 0).hom ha.mapZero_surjective
  let A := det[R](LinearMap.ker (a.f (-1)).hom)
  let C := det[R](L.X (-1))
  let D := det[R](L.X 0)
  let kerDet := Module.Determinant.mapIso
    (LinearEquiv.ofBijective (kernelDifferential a) ha.kernelDifferential_bijective)
  let detNeg := Module.Determinant.tensorIsoOfExact
    (LinearMap.ker (a.f (-1)).hom).subtype (a.f (-1)).hom
    (LinearMap.ker (a.f (-1)).hom).injective_subtype ha.mapNegOne_surjective
    (LinearMap.exact_subtype_ker_map (a.f (-1)).hom)
  let detZero := Module.Determinant.tensorIsoOfExact
    (LinearMap.ker (a.f 0).hom).subtype (a.f 0).hom
    (LinearMap.ker (a.f 0).hom).injective_subtype ha.mapZero_surjective
    (LinearMap.exact_subtype_ker_map (a.f 0).hom)
  -- Tensor cancellation uses the proved invertibility of the kernel determinant.
  -- The row comparisons are the canonical short-exact owner, as in `apply`.
  Module.Invertible.rTensorEquiv C D
      (TensorProduct.comm R A (Module.Dual R A) ≪≫ₗ
        Module.Invertible.linearEquiv R A) ≪≫ₗ
    LinearEquiv.arrowCongr (TensorProduct.comm R C A ≪≫ₗ detNeg)
      (TensorProduct.comm R D A ≪≫ₗ
        TensorProduct.congr kerDet (LinearEquiv.refl R D) ≪≫ₗ detZero)

set_option maxRecDepth 2048 in
/-- The tensor comparison has exactly the specified canonical determinant map
as its forward map. -/
theorem mapTensorEquiv_toLinearMap {K L : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)]
    [Module.Finite R (L.X (-1))] [Module.Projective R (L.X (-1))]
    [Module.Finite R (L.X 0)] [Module.Projective R (L.X 0)]
    (a : K ⟶ L) (ha : IsAdmissible a) :
    (mapTensorEquiv a ha).toLinearMap = map a ha := by
  letI : Module.Finite R (LinearMap.ker (a.f (-1)).hom) :=
    finite_kernel_of_surjective (a.f (-1)).hom ha.mapNegOne_surjective
  letI : Module.Projective R (LinearMap.ker (a.f (-1)).hom) :=
    projective_kernel_of_surjective (a.f (-1)).hom ha.mapNegOne_surjective
  letI : Module.Finite R (LinearMap.ker (a.f 0).hom) :=
    finite_kernel_of_surjective (a.f 0).hom ha.mapZero_surjective
  letI : Module.Projective R (LinearMap.ker (a.f 0).hom) :=
    projective_kernel_of_surjective (a.f 0).hom ha.mapZero_surjective
  let A := det[R](LinearMap.ker (a.f (-1)).hom)
  let C := det[R](L.X (-1))
  let D := det[R](L.X 0)
  let kerDet := Module.Determinant.mapIso
    (LinearEquiv.ofBijective (kernelDifferential a) ha.kernelDifferential_bijective)
  let detNeg := Module.Determinant.tensorIsoOfExact
    (LinearMap.ker (a.f (-1)).hom).subtype (a.f (-1)).hom
    (LinearMap.ker (a.f (-1)).hom).injective_subtype ha.mapNegOne_surjective
    (LinearMap.exact_subtype_ker_map (a.f (-1)).hom)
  let detZero := Module.Determinant.tensorIsoOfExact
    (LinearMap.ker (a.f 0).hom).subtype (a.f 0).hom
    (LinearMap.ker (a.f 0).hom).injective_subtype ha.mapZero_surjective
    (LinearMap.exact_subtype_ker_map (a.f 0).hom)
  -- Tensor cancellation uses the proved invertibility of the kernel determinant.
  -- The row comparisons are the canonical short-exact owner, as in `apply`.
  let e := mapTensorEquiv a ha
  change (e : line L →ₗ[R] line K) = map a ha
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply]
  dsimp only [mapTensorEquiv]
  dsimp only [map, apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.arrowCongr_apply,
    LinearEquiv.trans_symm, TensorProduct.comm_symm,
    Module.Invertible.rTensorEquiv_apply_apply, LinearEquiv.coe_coe]
  change detZero (TensorProduct.congr kerDet (LinearEquiv.refl R D)
      (TensorProduct.comm R D A
        (φ.rTensor A (TensorProduct.comm R A C (detNeg.symm x))))) =
    detZero (TensorProduct.map kerDet.toLinearMap φ (detNeg.symm x))
  congr 1
  have h (y : A ⊗[R] C) :
      TensorProduct.congr kerDet (LinearEquiv.refl R D)
          (TensorProduct.comm R D A (φ.rTensor A (TensorProduct.comm R A C y))) =
        TensorProduct.map kerDet.toLinearMap φ y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp
    | add y z hy hz => simp [hy, hz]
  exact h (detNeg.symm x)

set_option maxRecDepth 2048 in
/-- The contravariant determinant map of an admissible cochain map is bijective. -/
theorem map_bijective {K L : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)]
    [Module.Finite R (L.X (-1))] [Module.Projective R (L.X (-1))]
    [Module.Finite R (L.X 0)] [Module.Projective R (L.X 0)]
    (a : K ⟶ L) (ha : IsAdmissible a) :
    Function.Bijective (map a ha) := by
  rw [← mapTensorEquiv_toLinearMap]
  exact (mapTensorEquiv a ha).bijective

/-- The covariant determinant equivalence attached to an admissible cochain map. -/
@[stacks 0FJJ "covariant determinant equivalence",
  stacks 0FJL "covariant determinant equivalence"]
noncomputable def equiv {K L : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)]
    [Module.Finite R (L.X (-1))] [Module.Projective R (L.X (-1))]
    [Module.Finite R (L.X 0)] [Module.Projective R (L.X 0)]
    (a : K ⟶ L) (ha : IsAdmissible a) : line K ≃ₗ[R] line L :=
  LinearEquiv.ofLinear (mapTensorEquiv a ha).symm.toLinearMap (map a ha)
    (by
      rw [← mapTensorEquiv_toLinearMap]
      exact LinearEquiv.symm_comp _)
    (by
      rw [← mapTensorEquiv_toLinearMap]
      exact LinearEquiv.comp_symm _)

/-- The forward determinant comparison is the explicit inverse tensor comparison. -/
@[simp]
theorem equiv_toLinearMap {K L : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)]
    [Module.Finite R (L.X (-1))] [Module.Projective R (L.X (-1))]
    [Module.Finite R (L.X 0)] [Module.Projective R (L.X 0)]
    (a : K ⟶ L) (ha : IsAdmissible a) :
    (equiv a ha).toLinearMap = (mapTensorEquiv a ha).symm.toLinearMap := rfl

/-- The inverse of the covariant determinant equivalence is the canonical contravariant map. -/
@[simp]
theorem equiv_symm_toLinearMap {K L : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)]
    [Module.Finite R (L.X (-1))] [Module.Projective R (L.X (-1))]
    [Module.Finite R (L.X 0)] [Module.Projective R (L.X 0)]
    (a : K ⟶ L) (ha : IsAdmissible a) :
    (equiv a ha).symm.toLinearMap = map a ha := rfl

/-- The determinant map is multiplicative for composable admissible cochain maps (Lemma 15.123.3,
tag 0FJL). -/
@[stacks 0FJL "Lemma 15.123.3: composition of determinant maps"]
theorem map_comp {K L M : Cpx}
    [K.IsStrictlyGE (-1)] [K.IsStrictlyLE 0]
    [L.IsStrictlyGE (-1)] [L.IsStrictlyLE 0]
    [M.IsStrictlyGE (-1)] [M.IsStrictlyLE 0]
    [Module.Finite R (K.X (-1))] [Module.Projective R (K.X (-1))]
    [Module.Finite R (K.X 0)] [Module.Projective R (K.X 0)]
    [Module.Finite R (L.X (-1))] [Module.Projective R (L.X (-1))]
    [Module.Finite R (L.X 0)] [Module.Projective R (L.X 0)]
    [Module.Finite R (M.X (-1))] [Module.Projective R (M.X (-1))]
    [Module.Finite R (M.X 0)] [Module.Projective R (M.X 0)]
    {a : K ⟶ L} {b : L ⟶ M} (ha : IsAdmissible a) (hb : IsAdmissible b) :
    (map a ha).comp (map b hb) = map (a ≫ b) (ha.comp hb) := sorry
-- Proof strategy: form the kernel short exact rows for `a`, `b`, and `a ≫ b`.
-- Apply `Module.Determinant.tensorIsoOfExact` naturality in both degrees and the
-- `Module.Determinant.SubmoduleTower.commutes` coherence theorem to identify the
-- two tensor routes, then use linear-map extensionality.

end CochainComplex.Determinant

end
