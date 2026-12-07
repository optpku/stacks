module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import ReasLib.Algebra.Module.Bimodule.TensorHom
public import ReasLib.Algebra.Module.Graded.Bimodule.InternalHom.Map
public import ReasLib.Algebra.Module.Graded.Bimodule.RelativeTensor.Map

/-!
# Graded Tensor-Hom Currying

The concrete graded relative tensor product and graded internal Hom satisfy tensor-Hom currying
in every homogeneous degree.  The degreewise equivalences assemble into an equivalence of the
canonical total graded Hom modules.  Naturality is expressed using the object maps and generic
degree-zero precomposition and postcomposition API.
-/

@[expose] public section

noncomputable section

namespace GradedModule.TensorHom

open CategoryTheory
open scoped DirectSum

universe i u v w x y z

variable {ι : Type i} [DecidableEq ι] [AddCommMonoid ι]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
variable {𝒝 : ι → Submodule R B} [GradedAlgebra 𝒝]

variable (M : Right.{i, x, v, u} 𝒜)
variable (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
variable (P : Right.{i, z, w, u} 𝒝)

/-- Curry a homogeneous tensor map on one homogeneous component of its first input. -/
@[stacks 09LN "componentwise graded tensor-Hom currying"]
def curryComponent (k p : ι)
    (f : Right.HomogeneousMap (RelativeTensor.obj M N) P k) :
    M.grading p →ₗ[R] InternalHom N P where
  toFun m := InternalHom.ofHomogeneous N P (p + k)
    ⟨(Module.Bimodule.TensorHom.curry f.1 m.1).toLinearMap, by
      intro q n hn
      change f.1 (Module.Bimodule.RelativeTensor.tmul (R := R) (A := A) m.1 n) ∈
        P.grading (q + (p + k))
      simpa only [add_assoc, add_comm, add_left_comm] using
        f.2 (p + q) _ (RelativeTensor.tmul_mem M N m.2 hn)⟩
  map_add' := by
    intro m m'
    rw [← map_add]
    congr 1
    apply Subtype.ext
    exact congrArg (fun h : Module.Bimodule.InternalHom B N P => h.toLinearMap)
      ((Module.Bimodule.TensorHom.curry f.1).map_add m.1 m'.1)
  map_smul' := by
    intro r m
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    exact congrArg (fun h : Module.Bimodule.InternalHom B N P => h.toLinearMap)
      ((Module.Bimodule.TensorHom.curry f.1).map_smul_of_tower r m.1)

-- Evaluation detects equality within one degree, even when the degree monoid is not cancellative.
private theorem internalHom_ext_of_mem {N : Bimodule.{i, y, w, v, u} 𝒜 𝒝}
    {P : Right.{i, z, w, u} 𝒝} {l : ι} {f g : InternalHom N P}
    (hf : f ∈ InternalHom.grading N P l) (hg : g ∈ InternalHom.grading N P l)
    (h : InternalHom.toLinearMap N P f = InternalHom.toLinearMap N P g) : f = g := by
  let e := InternalHom.homogeneousMapEquivGrading N P l
  have he : e.symm ⟨f, hf⟩ = e.symm ⟨g, hg⟩ := by
    apply Subtype.ext
    rw [← InternalHom.toLinearMap_ofHomogeneous l (e.symm ⟨f, hf⟩),
      ← InternalHom.toLinearMap_ofHomogeneous l (e.symm ⟨g, hg⟩)]
    simpa only [e, InternalHom.homogeneousMapEquivGrading_symm_apply] using h
  exact congrArg Subtype.val (e.symm.injective he)

private theorem curry_sum_mem (k p : ι)
    (f : Right.HomogeneousMap (RelativeTensor.obj M N) P k) (m : M.grading p) :
    (DirectSum.toModule R ι (InternalHom N P)
      (fun q ↦ curryComponent M N P k q f))
        (DirectSum.decomposeLinearEquiv M.grading m.1) ∈
          InternalHom.grading N P (p + k) := by
  rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
  exact InternalHom.ofHomogeneous_mem _ _

private theorem curry_sum_collapse (k : ι)
    (f : Right.HomogeneousMap (RelativeTensor.obj M N) P k) (m : M) :
    InternalHom.collapse N P
      ((DirectSum.toModule R ι (InternalHom N P)
        (fun q ↦ curryComponent M N P k q f))
          (DirectSum.decomposeLinearEquiv M.grading m)) =
      Module.Bimodule.TensorHom.curry f.1 m := by
  have h : ((InternalHom.collapse N P).restrictScalars R).comp
      ((DirectSum.toModule R ι (InternalHom N P)
        (fun q ↦ curryComponent M N P k q f)).comp
          (DirectSum.decomposeLinearEquiv M.grading).toLinearMap) =
      (Module.Bimodule.TensorHom.curry f.1).restrictScalars R := by
    apply DirectSum.decompose_lhom_ext M.grading
    intro p
    apply LinearMap.ext
    intro x
    change InternalHom.collapse N P
      ((DirectSum.toModule R ι (InternalHom N P)
        (fun q ↦ curryComponent M N P k q f))
          (DirectSum.decomposeLinearEquiv M.grading x.1)) = _
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
    exact InternalHom.collapse_of N P (p + k) _
  exact congrArg (fun t : M →ₗ[R] Module.Bimodule.InternalHom B N P => t m) h

/-- Curry a degree-`k` map from the canonical graded relative tensor product. -/
@[stacks 09LN "graded tensor-Hom currying"]
def curry {M : Right.{i, x, v, u} 𝒜}
    {N : Bimodule.{i, y, w, v, u} 𝒜 𝒝} {P : Right.{i, z, w, u} 𝒝} {k : ι}
    (f : Right.HomogeneousMap (RelativeTensor.obj M N) P k) :
    Right.HomogeneousMap M (InternalHom.obj N P) k :=
  ⟨{ toFun :=
        (DirectSum.toModule R ι (InternalHom N P)
          (fun p ↦ curryComponent M N P k p f)).comp
            (DirectSum.decomposeLinearEquiv M.grading).toLinearMap,
      map_add' := by
        intro m m'
        exact map_add _ m m',
      map_smul' := by
        intro a m
        let F : M →ₗ[R] InternalHom N P :=
          (DirectSum.toModule R ι (InternalHom N P)
            (fun q ↦ curryComponent M N P k q f)).comp
              (DirectSum.decomposeLinearEquiv M.grading).toLinearMap
        change F (a • m) = a • F m
        have h : ∀ (b : A) (x : M), F (MulOpposite.op b • x) = MulOpposite.op b • F x := by
          intro b x
          induction b using DirectSum.Decomposition.inductionOn (ℳ := 𝒜) with
          | zero => simp
          | add b c hb hc => simp only [MulOpposite.op_add, add_smul, map_add, hb, hc]
          | @homogeneous j b =>
            induction x using DirectSum.Decomposition.inductionOn (ℳ := M.grading) with
            | zero => simp
            | add x y hx hy => simp only [smul_add, map_add, hx, hy]
            | @homogeneous p x =>
              apply internalHom_ext_of_mem
                (curry_sum_mem M N P k (p + j) f
                  ⟨_, Right.smul_mem M x.2 b.2⟩)
              · have hx := curry_sum_mem M N P k p f x
                simpa only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, vadd_eq_add,
                  add_assoc, add_comm, add_left_comm] using
                  (SetLike.GradedSMul.smul_mem
                    ((op_mem_oppositeGrading_iff 𝒜).mpr b.2) hx)
              · apply LinearMap.ext
                intro n
                have hF (y : M) : InternalHom.collapse N P (F y) =
                    Module.Bimodule.TensorHom.curry f.1 y := curry_sum_collapse M N P k f y
                have hs := (Module.Bimodule.TensorHom.curry f.1).map_smul
                  (MulOpposite.op b.1) x.1
                rw [← hF, ← hF, ← map_smul] at hs
                exact congrArg (fun t : Module.Bimodule.InternalHom B N P => t.toLinearMap n) hs
        exact h (MulOpposite.unop a) m },
    by
      intro p m hm
      change (DirectSum.toModule R ι (InternalHom N P)
        (fun q ↦ curryComponent M N P k q f))
          (DirectSum.decomposeLinearEquiv M.grading m) ∈ InternalHom.grading N P (p + k)
      rw [show DirectSum.decomposeLinearEquiv M.grading m =
        DirectSum.lof R ι _ p ⟨m, hm⟩ from
          DirectSum.decomposeLinearEquiv_apply_coe M.grading p ⟨m, hm⟩,
        DirectSum.toModule_lof]
      exact InternalHom.ofHomogeneous_mem _ _⟩

/-- Uncurry a homogeneous map into the canonical graded internal-Hom object. -/
@[stacks 09LN "graded tensor-Hom uncurrying"]
def uncurry {M : Right.{i, x, v, u} 𝒜}
    {N : Bimodule.{i, y, w, v, u} 𝒜 𝒝} {P : Right.{i, z, w, u} 𝒝} {k : ι}
    (g : Right.HomogeneousMap M (InternalHom.obj N P) k) :
    Right.HomogeneousMap (RelativeTensor.obj M N) P k :=
  ⟨Module.Bimodule.TensorHom.uncurry
      (R := R) (A := A) (B := B) ((InternalHom.collapse N P).comp g.1),
    by
      intro l z hz
      have h : RelativeTensor.grading M N l ≤ Submodule.comap
          ((Module.Bimodule.TensorHom.uncurry
            ((InternalHom.collapse N P).comp g.1)).restrictScalars R) (P.grading (l + k)) := by
        apply Submodule.span_le.mpr
        rintro z ⟨p, q, m, n, hm, hn, hpq, rfl⟩
        change InternalHom.toLinearMap N P (g.1 m) n ∈ P.grading (l + k)
        let e := InternalHom.homogeneousMapEquivGrading N P (p + k)
        have hg := g.2 p m hm
        have he := (e.symm ⟨g.1 m, hg⟩).2 q n hn
        have hv := InternalHom.toLinearMap_ofHomogeneous (p + k) (e.symm ⟨g.1 m, hg⟩)
        rw [InternalHom.homogeneousMapEquivGrading_symm_apply] at hv
        have he' := hv.symm ▸ he
        simpa only [← hpq, add_assoc, add_comm, add_left_comm] using he'
      exact h hz⟩

private theorem homogeneous_internalHom_ext {M : Right.{i, x, v, u} 𝒜}
    {N : Bimodule.{i, y, w, v, u} 𝒜 𝒝} {P : Right.{i, z, w, u} 𝒝} {k : ι}
    {f g : Right.HomogeneousMap M (InternalHom.obj N P) k}
    (h : ∀ m n, InternalHom.toLinearMap N P (f.1 m) n =
      InternalHom.toLinearMap N P (g.1 m) n) : f = g := by
  apply Subtype.ext
  apply LinearMap.restrictScalars_injective R
  apply DirectSum.decompose_lhom_ext M.grading
  intro p
  apply LinearMap.ext
  intro m
  exact internalHom_ext_of_mem (f.2 p m.1 m.2) (g.2 p m.1 m.2) (LinearMap.ext (h m.1))

/-- Tensor-Hom currying restricted to one homogeneous degree. -/
@[stacks 09LN "degreewise graded tensor-Hom adjunction"]
def degreeEquiv (k : ι) :
    Right.HomogeneousMap (RelativeTensor.obj M N) P k ≃ₗ[R]
      Right.HomogeneousMap M (InternalHom.obj N P) k where
  toFun := curry
  invFun := uncurry
  left_inv := by
    intro f
    apply Subtype.ext
    have h : (InternalHom.collapse N P).comp (curry f).1 =
        Module.Bimodule.TensorHom.curry f.1 := by
      apply LinearMap.ext
      exact curry_sum_collapse M N P k f
    change Module.Bimodule.TensorHom.uncurry
      ((InternalHom.collapse N P).comp (curry f).1) = f.1
    rw [h, Module.Bimodule.TensorHom.uncurry_curry]
  right_inv := by
    intro g
    apply homogeneous_internalHom_ext
    intro m n
    have h := curry_sum_collapse M N P k (uncurry g) m
    have he := congrArg (fun t : Module.Bimodule.InternalHom B N P => t.toLinearMap n) h
    exact he.trans (Module.Bimodule.TensorHom.uncurry_tmul _ m n)
  map_add' := by
    intro f g
    apply homogeneous_internalHom_ext
    intro m n
    have h : InternalHom.collapse N P ((curry (f + g)).1 m) =
        InternalHom.collapse N P ((curry f).1 m) +
          InternalHom.collapse N P ((curry g).1 m) :=
      (curry_sum_collapse M N P k (f + g) m).trans
        ((congrArg (fun t => t m) (Module.Bimodule.TensorHom.curry_add f.1 g.1)).trans
          (congrArg₂ (· + ·) (curry_sum_collapse M N P k f m).symm
            (curry_sum_collapse M N P k g m).symm))
    exact congrArg (fun t : Module.Bimodule.InternalHom B N P => t.toLinearMap n)
      (h.trans ((InternalHom.collapse N P).map_add ((curry f).1 m) ((curry g).1 m)).symm)
  map_smul' := by
    intro r f
    apply homogeneous_internalHom_ext
    intro m n
    have h : InternalHom.collapse N P ((curry (r • f)).1 m) =
        r • InternalHom.collapse N P ((curry f).1 m) :=
      (curry_sum_collapse M N P k (r • f) m).trans
        ((congrArg (fun t => t m) (Module.Bimodule.TensorHom.curry_smul r f.1)).trans
          (congrArg (r • ·) (curry_sum_collapse M N P k f m).symm))
    exact congrArg (fun t : Module.Bimodule.InternalHom B N P => t.toLinearMap n)
      (h.trans ((InternalHom.collapse N P).map_smul_of_tower r ((curry f).1 m)).symm)

/-- Curried evaluation is evaluation of the original map on a pure tensor. -/
@[simp, stacks 09LN "pure-tensor formula for graded tensor-Hom currying"]
theorem curry_apply {M : Right.{i, x, v, u} 𝒜}
    {N : Bimodule.{i, y, w, v, u} 𝒜 𝒝} {P : Right.{i, z, w, u} 𝒝} {k : ι}
    (f : Right.HomogeneousMap (RelativeTensor.obj M N) P k) (m : M) (n : N) :
    InternalHom.toLinearMap N P ((curry f).1 m) n =
      f.1 (Module.Bimodule.RelativeTensor.tmul (R := R) (A := A) m n) := by
  have h : ((InternalHom.collapse N P).comp (curry f).1).restrictScalars R =
      (Module.Bimodule.TensorHom.curry f.1).restrictScalars R := by
    apply DirectSum.decompose_lhom_ext M.grading
    intro p
    apply LinearMap.ext
    intro m
    change InternalHom.collapse N P
      ((DirectSum.toModule R ι (InternalHom N P)
        (fun q ↦ curryComponent M N P k q f))
          (DirectSum.decomposeLinearEquiv M.grading m.1)) = _
    rw [DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof]
    change InternalHom.collapse N P
      (InternalHom.ofHomogeneous N P (p + k) _) = _
    rw [InternalHom.collapse_of]
    rfl
  exact congrArg (fun t => (t m).toLinearMap n) h

/-- Uncurried evaluation on a pure tensor is evaluation in the internal Hom. -/
@[simp, stacks 09LN "pure-tensor formula for graded tensor-Hom uncurrying"]
theorem uncurry_tmul {M : Right.{i, x, v, u} 𝒜}
    {N : Bimodule.{i, y, w, v, u} 𝒜 𝒝} {P : Right.{i, z, w, u} 𝒝} {k : ι}
    (g : Right.HomogeneousMap M (InternalHom.obj N P) k) (m : M) (n : N) :
    (uncurry g).1
        (Module.Bimodule.RelativeTensor.tmul (R := R) (A := A) m n) =
      InternalHom.toLinearMap N P (g.1 m) n := by
  exact Module.Bimodule.TensorHom.uncurry_tmul _ m n

/-- The total graded tensor-Hom equivalence, assembled from all homogeneous degrees. -/
@[stacks 09LN "graded tensor-Hom adjunction"]
def equiv :
    Right.Hom (RelativeTensor.obj M N) P ≃ₗ[R]
      Right.Hom M (InternalHom.obj N P) :=
  DirectSum.congrLinearEquiv (fun k ↦ degreeEquiv M N P k)

/-- The total equivalence restricts on each summand to the degreewise equivalence. -/
@[simp, stacks 09LN "summand formula for the graded tensor-Hom adjunction"]
theorem equiv_of (k : ι)
    (f : Right.HomogeneousMap (RelativeTensor.obj M N) P k) :
    equiv M N P (Right.Hom.of (RelativeTensor.obj M N) P k f) =
      Right.Hom.of M (InternalHom.obj N P) k (degreeEquiv M N P k f) := by
  change (DirectSum.lmap (fun j ↦ (degreeEquiv M N P j).toLinearMap))
    (DirectSum.lof R ι _ k f) = _
  exact DirectSum.lmap_lof (fun j ↦ (degreeEquiv M N P j).toLinearMap) k f

/-- The inverse total graded tensor-Hom equivalence restricts on each summand to the inverse
degreewise equivalence. -/
@[simp, stacks 09LN "inverse summand formula for the graded tensor-Hom adjunction"]
theorem equiv_symm_of (k : ι)
    (g : Right.HomogeneousMap M (InternalHom.obj N P) k) :
    (equiv M N P).symm (Right.Hom.of M (InternalHom.obj N P) k g) =
      Right.Hom.of (RelativeTensor.obj M N) P k
        ((degreeEquiv M N P k).symm g) := by
  apply (equiv M N P).injective
  simp only [LinearEquiv.apply_symm_apply, equiv_of]

section Naturality

variable {M M' : Right.{i, x, v, u} 𝒜}
variable {N N' : Bimodule.{i, y, w, v, u} 𝒜 𝒝}
variable {P P' : Right.{i, z, w, u} 𝒝}

/-- Degreewise currying is contravariantly natural in the first graded module. -/
theorem degreeEquiv_natural_left
    (f : Right.HomogeneousMap M' M 0) (k : ι) :
    (degreeEquiv M' N P k).toLinearMap.comp
        (Right.HomogeneousMap.precompZeroLinear (M := P) (n := k)
          (RelativeTensor.mapLeft (N := N) f)) =
      (Right.HomogeneousMap.precompZeroLinear
          (M := InternalHom.obj N P) (n := k) f).comp
        (degreeEquiv M N P k).toLinearMap := by
  apply LinearMap.ext
  intro t
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, degreeEquiv]
  apply homogeneous_internalHom_ext (N := N) (P := P)
  intro m n
  change InternalHom.toLinearMap N P
      ((curry (Right.HomogeneousMap.precompZero t (RelativeTensor.mapLeft f))).1 m) n =
    InternalHom.toLinearMap N P ((Right.HomogeneousMap.precompZero (curry t) f).1 m) n
  simp only [curry_apply, Right.HomogeneousMap.precompZero_apply,
    RelativeTensor.mapLeft_tmul]

/-- Degreewise uncurrying is contravariantly natural in the first graded module. -/
theorem degreeEquiv_symm_natural_left
    (f : Right.HomogeneousMap M' M 0) (k : ι) :
    (degreeEquiv M' N P k).symm.toLinearMap.comp
        (Right.HomogeneousMap.precompZeroLinear
          (M := InternalHom.obj N P) (n := k) f) =
      (Right.HomogeneousMap.precompZeroLinear (M := P) (n := k)
          (RelativeTensor.mapLeft (N := N) f)).comp
        (degreeEquiv M N P k).symm.toLinearMap := by
  apply LinearMap.ext
  intro g
  apply (degreeEquiv M' N P k).injective
  have h := congrArg (fun t : _ →ₗ[R] _ => t ((degreeEquiv M N P k).symm g))
    (degreeEquiv_natural_left f k)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h.symm

/-- Degreewise currying is contravariantly natural in the bimodule variable. -/
theorem degreeEquiv_natural_middle (f : Bimodule.Hom N N') (k : ι) :
    (degreeEquiv M N P k).toLinearMap.comp
        (Right.HomogeneousMap.precompZeroLinear (M := P) (n := k)
          (RelativeTensor.mapRight (M := M) f)) =
      (Right.HomogeneousMap.postcompZeroLinear (K := M) (n := k)
          (InternalHom.mapSource (P := P) f)).comp
        (degreeEquiv M N' P k).toLinearMap := by
  apply LinearMap.ext
  intro t
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, degreeEquiv]
  apply homogeneous_internalHom_ext (N := N) (P := P)
  intro m n
  change InternalHom.toLinearMap N P
      ((curry (Right.HomogeneousMap.precompZero t (RelativeTensor.mapRight f))).1 m) n =
    InternalHom.toLinearMap N P
      ((Right.HomogeneousMap.postcompZero (InternalHom.mapSource f) (curry t)).1 m) n
  simp only [curry_apply, Right.HomogeneousMap.precompZero_apply,
    Right.HomogeneousMap.postcompZero_apply,
    RelativeTensor.mapRight_tmul, InternalHom.mapSource_apply, InternalHom.coe_apply]

/-- Degreewise uncurrying is contravariantly natural in the bimodule variable. -/
theorem degreeEquiv_symm_natural_middle (f : Bimodule.Hom N N') (k : ι) :
    (degreeEquiv M N P k).symm.toLinearMap.comp
        (Right.HomogeneousMap.postcompZeroLinear (K := M) (n := k)
          (InternalHom.mapSource (P := P) f)) =
      (Right.HomogeneousMap.precompZeroLinear (M := P) (n := k)
          (RelativeTensor.mapRight (M := M) f)).comp
        (degreeEquiv M N' P k).symm.toLinearMap := by
  apply LinearMap.ext
  intro g
  apply (degreeEquiv M N P k).injective
  have h := congrArg (fun t : _ →ₗ[R] _ => t ((degreeEquiv M N' P k).symm g))
    (degreeEquiv_natural_middle f k)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h.symm

/-- Degreewise currying is covariantly natural in the target graded module. -/
theorem degreeEquiv_natural_target
    (f : Right.HomogeneousMap P P' 0) (k : ι) :
    (degreeEquiv M N P' k).toLinearMap.comp
        (Right.HomogeneousMap.postcompZeroLinear
          (K := RelativeTensor.obj M N) (n := k) f) =
      (Right.HomogeneousMap.postcompZeroLinear (K := M) (n := k)
          (InternalHom.mapTarget (N := N) f)).comp
        (degreeEquiv M N P k).toLinearMap := by
  apply LinearMap.ext
  intro t
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, degreeEquiv]
  apply homogeneous_internalHom_ext (N := N) (P := P')
  intro m n
  change InternalHom.toLinearMap N P'
      ((curry (Right.HomogeneousMap.postcompZero f t)).1 m) n =
    InternalHom.toLinearMap N P'
      ((Right.HomogeneousMap.postcompZero (InternalHom.mapTarget f) (curry t)).1 m) n
  simp only [curry_apply, Right.HomogeneousMap.postcompZero_apply,
    InternalHom.mapTarget_apply, InternalHom.coe_apply]

/-- Degreewise uncurrying is covariantly natural in the target graded module. -/
theorem degreeEquiv_symm_natural_target
    (f : Right.HomogeneousMap P P' 0) (k : ι) :
    (degreeEquiv M N P' k).symm.toLinearMap.comp
        (Right.HomogeneousMap.postcompZeroLinear (K := M) (n := k)
          (InternalHom.mapTarget (N := N) f)) =
      (Right.HomogeneousMap.postcompZeroLinear
          (K := RelativeTensor.obj M N) (n := k) f).comp
        (degreeEquiv M N P k).symm.toLinearMap := by
  apply LinearMap.ext
  intro g
  apply (degreeEquiv M N P' k).injective
  have h := congrArg (fun t : _ →ₗ[R] _ => t ((degreeEquiv M N P k).symm g))
    (degreeEquiv_natural_target f k)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h.symm

/-- Degreewise currying is simultaneously natural in all three variables. -/
@[stacks 09LN "naturality of the degreewise graded tensor-Hom equivalence"]
theorem degreeEquiv_natural (f : Right.HomogeneousMap M' M 0)
    (g : Bimodule.Hom N N') (h : Right.HomogeneousMap P P' 0) (k : ι) :
    (degreeEquiv M' N P' k).toLinearMap.comp
        ((Right.HomogeneousMap.postcompZeroLinear
          (K := RelativeTensor.obj M' N) (n := k) h).comp
        (Right.HomogeneousMap.precompZeroLinear (M := P) (n := k)
          (RelativeTensor.map f g))) =
      (Right.HomogeneousMap.postcompZeroLinear (K := M') (n := k)
          (InternalHom.map g h)).comp
        ((Right.HomogeneousMap.precompZeroLinear
          (M := InternalHom.obj N' P) (n := k) f).comp
        (degreeEquiv M N' P k).toLinearMap) := by
  apply LinearMap.ext
  intro t
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, degreeEquiv]
  apply homogeneous_internalHom_ext (N := N) (P := P')
  intro m n
  change InternalHom.toLinearMap N P'
      ((curry (Right.HomogeneousMap.postcompZero h
        (Right.HomogeneousMap.precompZero t (RelativeTensor.map f g)))).1 m) n =
    InternalHom.toLinearMap N P'
      ((Right.HomogeneousMap.postcompZero (InternalHom.map g h)
        (Right.HomogeneousMap.precompZero (curry t) f)).1 m) n
  simp only [curry_apply, Right.HomogeneousMap.postcompZero_apply,
    Right.HomogeneousMap.precompZero_apply, RelativeTensor.map_tmul,
    InternalHom.map_apply, InternalHom.coe_apply]

/-- Degreewise uncurrying is simultaneously natural in all three variables. -/
@[stacks 09LN "inverse naturality of the degreewise graded tensor-Hom equivalence"]
theorem degreeEquiv_symm_natural (f : Right.HomogeneousMap M' M 0)
    (g : Bimodule.Hom N N') (h : Right.HomogeneousMap P P' 0) (k : ι) :
    (degreeEquiv M' N P' k).symm.toLinearMap.comp
        ((Right.HomogeneousMap.postcompZeroLinear (K := M') (n := k)
          (InternalHom.map g h)).comp
        (Right.HomogeneousMap.precompZeroLinear
          (M := InternalHom.obj N' P) (n := k) f)) =
      ((Right.HomogeneousMap.postcompZeroLinear
          (K := RelativeTensor.obj M' N) (n := k) h).comp
        (Right.HomogeneousMap.precompZeroLinear (M := P) (n := k)
          (RelativeTensor.map f g))).comp
        (degreeEquiv M N' P k).symm.toLinearMap := by
  apply LinearMap.ext
  intro t
  apply (degreeEquiv M' N P' k).injective
  have h' := congrArg (fun e : _ →ₗ[R] _ => e ((degreeEquiv M N' P k).symm t))
    (degreeEquiv_natural f g h k)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h'.symm

/-- Total graded currying is contravariantly natural in the first graded module. -/
theorem equiv_natural_left (f : Right.HomogeneousMap M' M 0) :
    (equiv M' N P).toLinearMap.comp
        (Right.Hom.precompZero (M := P) (RelativeTensor.mapLeft (N := N) f)) =
      (Right.Hom.precompZero (M := InternalHom.obj N P) f).comp
        (equiv M N P).toLinearMap := by
  apply DirectSum.linearMap_ext
  intro k
  apply LinearMap.ext
  intro t
  change equiv M' N P
    (Right.Hom.precompZero (RelativeTensor.mapLeft f)
      (Right.Hom.of (RelativeTensor.obj M N) P k t)) =
    Right.Hom.precompZero f (equiv M N P (Right.Hom.of (RelativeTensor.obj M N) P k t))
  simp only [Right.Hom.precompZero_of, equiv_of]
  exact congrArg (Right.Hom.of M' (InternalHom.obj N P) k)
    (congrArg (fun e : _ →ₗ[R] _ => e t) (degreeEquiv_natural_left f k))

/-- Total graded uncurrying is contravariantly natural in the first graded module. -/
theorem equiv_symm_natural_left (f : Right.HomogeneousMap M' M 0) :
    (equiv M' N P).symm.toLinearMap.comp
        (Right.Hom.precompZero (M := InternalHom.obj N P) f) =
      (Right.Hom.precompZero (M := P) (RelativeTensor.mapLeft (N := N) f)).comp
        (equiv M N P).symm.toLinearMap := by
  apply LinearMap.ext
  intro g
  apply (equiv M' N P).injective
  have h := congrArg (fun t : _ →ₗ[R] _ => t ((equiv M N P).symm g))
    (equiv_natural_left f)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h.symm

/-- Total graded currying is contravariantly natural in the bimodule variable. -/
theorem equiv_natural_middle (f : Bimodule.Hom N N') :
    (equiv M N P).toLinearMap.comp
        (Right.Hom.precompZero (M := P) (RelativeTensor.mapRight (M := M) f)) =
      (Right.Hom.postcompZero (K := M) (InternalHom.mapSource (P := P) f)).comp
        (equiv M N' P).toLinearMap := by
  apply DirectSum.linearMap_ext
  intro k
  apply LinearMap.ext
  intro t
  change equiv M N P
    (Right.Hom.precompZero (RelativeTensor.mapRight f)
      (Right.Hom.of (RelativeTensor.obj M N') P k t)) =
    Right.Hom.postcompZero (InternalHom.mapSource f)
      (equiv M N' P (Right.Hom.of (RelativeTensor.obj M N') P k t))
  simp only [Right.Hom.precompZero_of, Right.Hom.postcompZero_of, equiv_of]
  exact congrArg (Right.Hom.of M (InternalHom.obj N P) k)
    (congrArg (fun e : _ →ₗ[R] _ => e t) (degreeEquiv_natural_middle f k))

/-- Total graded uncurrying is contravariantly natural in the bimodule variable. -/
theorem equiv_symm_natural_middle (f : Bimodule.Hom N N') :
    (equiv M N P).symm.toLinearMap.comp
        (Right.Hom.postcompZero (K := M) (InternalHom.mapSource (P := P) f)) =
      (Right.Hom.precompZero (M := P) (RelativeTensor.mapRight (M := M) f)).comp
        (equiv M N' P).symm.toLinearMap := by
  apply LinearMap.ext
  intro g
  apply (equiv M N P).injective
  have h := congrArg (fun t : _ →ₗ[R] _ => t ((equiv M N' P).symm g))
    (equiv_natural_middle f)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h.symm

/-- Total graded currying is covariantly natural in the target graded module. -/
theorem equiv_natural_target (f : Right.HomogeneousMap P P' 0) :
    (equiv M N P').toLinearMap.comp
        (Right.Hom.postcompZero (K := RelativeTensor.obj M N) f) =
      (Right.Hom.postcompZero (K := M) (InternalHom.mapTarget (N := N) f)).comp
        (equiv M N P).toLinearMap := by
  apply DirectSum.linearMap_ext
  intro k
  apply LinearMap.ext
  intro t
  change equiv M N P'
    (Right.Hom.postcompZero f (Right.Hom.of (RelativeTensor.obj M N) P k t)) =
    Right.Hom.postcompZero (InternalHom.mapTarget f)
      (equiv M N P (Right.Hom.of (RelativeTensor.obj M N) P k t))
  simp only [Right.Hom.postcompZero_of, equiv_of]
  exact congrArg (Right.Hom.of M (InternalHom.obj N P') k)
    (congrArg (fun e : _ →ₗ[R] _ => e t) (degreeEquiv_natural_target f k))

/-- Total graded uncurrying is covariantly natural in the target graded module. -/
theorem equiv_symm_natural_target (f : Right.HomogeneousMap P P' 0) :
    (equiv M N P').symm.toLinearMap.comp
        (Right.Hom.postcompZero (K := M) (InternalHom.mapTarget (N := N) f)) =
      (Right.Hom.postcompZero (K := RelativeTensor.obj M N) f).comp
        (equiv M N P).symm.toLinearMap := by
  apply LinearMap.ext
  intro g
  apply (equiv M N P').injective
  have h := congrArg (fun t : _ →ₗ[R] _ => t ((equiv M N P).symm g))
    (equiv_natural_target f)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h.symm

/-- Total graded currying is simultaneously natural in all three variables. -/
@[stacks 09LN "naturality of the graded tensor-Hom adjunction"]
theorem equiv_natural (f : Right.HomogeneousMap M' M 0)
    (g : Bimodule.Hom N N') (h : Right.HomogeneousMap P P' 0) :
    (equiv M' N P').toLinearMap.comp
        ((Right.Hom.postcompZero (K := RelativeTensor.obj M' N) h).comp
          (Right.Hom.precompZero (M := P) (RelativeTensor.map f g))) =
      (Right.Hom.postcompZero (K := M') (InternalHom.map g h)).comp
        ((Right.Hom.precompZero (M := InternalHom.obj N' P) f).comp
          (equiv M N' P).toLinearMap) := by
  apply DirectSum.linearMap_ext
  intro k
  apply LinearMap.ext
  intro t
  change (equiv M' N P')
    (Right.Hom.postcompZero h
      (Right.Hom.precompZero (RelativeTensor.map f g)
        (Right.Hom.of (RelativeTensor.obj M N') P k t))) =
    Right.Hom.postcompZero (InternalHom.map g h)
      (Right.Hom.precompZero f
        (equiv M N' P (Right.Hom.of (RelativeTensor.obj M N') P k t)))
  simp only [Right.Hom.precompZero_of, Right.Hom.postcompZero_of, equiv_of]
  exact congrArg (Right.Hom.of M' (InternalHom.obj N P') k)
    (congrArg (fun e : _ →ₗ[R] _ => e t) (degreeEquiv_natural f g h k))

/-- Total graded uncurrying is simultaneously natural in all three variables. -/
@[stacks 09LN "inverse naturality of the graded tensor-Hom adjunction"]
theorem equiv_symm_natural (f : Right.HomogeneousMap M' M 0)
    (g : Bimodule.Hom N N') (h : Right.HomogeneousMap P P' 0) :
    (equiv M' N P').symm.toLinearMap.comp
        ((Right.Hom.postcompZero (K := M') (InternalHom.map g h)).comp
          (Right.Hom.precompZero (M := InternalHom.obj N' P) f)) =
      ((Right.Hom.postcompZero (K := RelativeTensor.obj M' N) h).comp
        (Right.Hom.precompZero (M := P) (RelativeTensor.map f g))).comp
          (equiv M N' P).symm.toLinearMap := by
  apply LinearMap.ext
  intro t
  apply (equiv M' N P').injective
  have h' := congrArg (fun e : _ →ₗ[R] _ => e ((equiv M N' P).symm t))
    (equiv_natural f g h)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] using h'.symm

end Naturality

namespace DegreeZero

private theorem degreeZeroHomEquiv_comp
    {K L Q : Right.{i, x, v, u} 𝒜}
    (f : Right.HomogeneousMap K L 0) (g : Right.HomogeneousMap L Q 0) :
    Right.degreeZeroHomEquiv K Q (Right.HomogeneousMap.compZero g f) =
      Right.degreeZeroHomEquiv K L f ≫ Right.degreeZeroHomEquiv L Q g := by
  apply InducedWideCategory.Hom.ext
  change Right.Hom.of K Q 0 (Right.HomogeneousMap.compZero g f) =
    Right.Hom.comp (Right.Hom.of L Q 0 g) (Right.Hom.of K L 0 f)
  rw [Right.Hom.comp_of_of]
  apply Right.Hom.of_eq_of_degree_eq (zero_add (0 : ι)).symm
  apply LinearMap.ext
  intro m
  simp only [Right.HomogeneousMap.compZero_apply, Right.HomogeneousMap.comp_apply]

/-- The degree-zero tensor-Hom equivalence for the fixed-bimodule functors, retaining its
`R`-linear structure. -/
@[stacks 09LN "degree-zero graded tensor-Hom linear equivalence"]
def linearEquiv (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι)
    (P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι) :
    ((RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N).obj M ⟶ P) ≃ₗ[R]
      (M ⟶ (InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N).obj P) :=
  ((Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N) P.obj).symm.trans
    (degreeEquiv M.obj N P.obj 0)).trans
      (Right.degreeZeroHomEquiv M.obj (InternalHom.obj N P.obj))

/-- Degree-zero categorical currying is the degree-zero homogeneous tensor-Hom equivalence. -/
@[simp]
theorem linearEquiv_apply (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι)
    (P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι)
    (f : (RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N).obj M ⟶ P) :
    linearEquiv.{i, u, v, w, x, y} N M P f =
      Right.degreeZeroHomEquiv M.obj (InternalHom.obj N P.obj)
        (degreeEquiv M.obj N P.obj 0
          ((Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N) P.obj).symm f)) := by rfl

/-- Degree-zero categorical uncurrying is the inverse degree-zero homogeneous tensor-Hom
equivalence. -/
@[simp]
theorem linearEquiv_symm_apply (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι)
    (P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι)
    (g : M ⟶ (InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N).obj P) :
    (linearEquiv.{i, u, v, w, x, y} N M P).symm g =
      Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N) P.obj
        ((degreeEquiv M.obj N P.obj 0).symm
          ((Right.degreeZeroHomEquiv M.obj (InternalHom.obj N P.obj)).symm g)) := by rfl

/-- The plain Hom equivalence underlying degree-zero graded tensor-Hom currying. -/
def homEquiv (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι)
    (P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι) :
    ((RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N).obj M ⟶ P) ≃
      (M ⟶ (InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N).obj P) :=
  (linearEquiv.{i, u, v, w, x, y} N M P).toEquiv

/-- Plain degree-zero categorical currying is the underlying map of the linear equivalence. -/
@[simp]
theorem homEquiv_apply (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι)
    (P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι)
    (f : (RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N).obj M ⟶ P) :
    homEquiv.{i, u, v, w, x, y} N M P f =
      linearEquiv.{i, u, v, w, x, y} N M P f := by rfl

/-- Plain degree-zero categorical uncurrying is the underlying inverse of the linear
equivalence. -/
@[simp]
theorem homEquiv_symm_apply (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι)
    (P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι)
    (g : M ⟶ (InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N).obj P) :
    (homEquiv.{i, u, v, w, x, y} N M P).symm g =
      (linearEquiv.{i, u, v, w, x, y} N M P).symm g := by rfl

/-- The degree-zero Hom equivalence is contravariantly natural in its first right graded
module. -/
theorem homEquiv_naturality_left_symm (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    {M' M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι}
    {P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι}
    (f : M' ⟶ M)
    (g : M ⟶ (InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N).obj P) :
    (homEquiv.{i, u, v, w, x, y} N M' P).symm (f ≫ g) =
      (RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N).map f ≫
        (homEquiv.{i, u, v, w, x, y} N M P).symm g := by
  obtain ⟨f, rfl⟩ := (Right.degreeZeroHomEquiv M'.obj M.obj).surjective f
  obtain ⟨g, rfl⟩ :=
    (Right.degreeZeroHomEquiv M.obj (InternalHom.obj N P.obj)).surjective g
  erw [← degreeZeroHomEquiv_comp, RelativeTensor.DegreeZero.functor_map]
  change Right.degreeZeroHomEquiv _ _
      ((degreeEquiv _ _ _ 0).symm
        ((Right.degreeZeroHomEquiv _ _).symm
          (Right.degreeZeroHomEquiv _ _ (Right.HomogeneousMap.compZero g f)))) =
    Right.degreeZeroHomEquiv _ _
        (RelativeTensor.mapLeft ((Right.degreeZeroHomEquiv _ _).symm
          (Right.degreeZeroHomEquiv _ _ f))) ≫
      Right.degreeZeroHomEquiv _ _
        ((degreeEquiv _ _ _ 0).symm
          ((Right.degreeZeroHomEquiv _ _).symm (Right.degreeZeroHomEquiv _ _ g)))
  simp only [LinearEquiv.symm_apply_apply, ← degreeZeroHomEquiv_comp]
  exact congrArg (Right.degreeZeroHomEquiv _ _)
    (congrArg (fun e : _ →ₗ[R] _ => e g) (degreeEquiv_symm_natural_left f 0))

/-- The degree-zero Hom equivalence is covariantly natural in its target right graded module. -/
theorem homEquiv_naturality_right (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    {M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι}
    {P P' : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι}
    (f : (RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N).obj M ⟶ P)
    (g : P ⟶ P') :
    homEquiv.{i, u, v, w, x, y} N M P' (f ≫ g) =
      homEquiv.{i, u, v, w, x, y} N M P f ≫
        (InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N).map g := by
  obtain ⟨f, rfl⟩ :=
    (Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N) P.obj).surjective f
  obtain ⟨g, rfl⟩ := (Right.degreeZeroHomEquiv P.obj P'.obj).surjective g
  erw [← degreeZeroHomEquiv_comp]
  change Right.degreeZeroHomEquiv M.obj (InternalHom.obj N P'.obj)
      (degreeEquiv M.obj N P'.obj 0
        ((Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N) P'.obj).symm
          (Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N) P'.obj
            (Right.HomogeneousMap.compZero g f)))) =
    Right.degreeZeroHomEquiv M.obj (InternalHom.obj N P.obj)
        (degreeEquiv M.obj N P.obj 0
          ((Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N) P.obj).symm
            (Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N) P.obj f))) ≫
      Right.degreeZeroHomEquiv (InternalHom.obj N P.obj) (InternalHom.obj N P'.obj)
        (InternalHom.mapTarget (N := N)
          ((Right.degreeZeroHomEquiv P.obj P'.obj).symm
            (Right.degreeZeroHomEquiv P.obj P'.obj g)))
  simp only [LinearEquiv.symm_apply_apply, ← degreeZeroHomEquiv_comp]
  exact congrArg (Right.degreeZeroHomEquiv _ _)
    (congrArg (fun e : _ →ₗ[R] _ => e f) (degreeEquiv_natural_target g 0))

/-- The degree-zero tensor-Hom equivalence is contravariantly natural in the graded bimodule
parameter. -/
@[stacks 09LN "naturality of the graded tensor-Hom adjunction in the bimodule"]
theorem homEquiv_naturality_middle {N N' : Bimodule.{i, y, w, v, u} 𝒜 𝒝}
    (f : N ⟶ N')
    (M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι)
    (P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι)
    (g : (RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N').obj M ⟶ P) :
    homEquiv.{i, u, v, w, x, y} N M P
        ((RelativeTensor.DegreeZero.map.{i, u, v, w, x, y} f).app M ≫ g) =
      homEquiv.{i, u, v, w, x, y} N' M P g ≫
        (InternalHom.DegreeZero.map.{i, u, v, w, y, x} f).app P := by
  obtain ⟨g, rfl⟩ :=
    (Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N') P.obj).surjective g
  erw [RelativeTensor.DegreeZero.map_app, ← degreeZeroHomEquiv_comp]
  erw [InternalHom.DegreeZero.map_app]
  change Right.degreeZeroHomEquiv M.obj (InternalHom.obj N P.obj)
      (degreeEquiv M.obj N P.obj 0
        ((Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N) P.obj).symm
          (Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N) P.obj
            (Right.HomogeneousMap.compZero g (RelativeTensor.mapRight (M := M.obj) f))))) =
    Right.degreeZeroHomEquiv M.obj (InternalHom.obj N' P.obj)
        (degreeEquiv M.obj N' P.obj 0
          ((Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N') P.obj).symm
            (Right.degreeZeroHomEquiv (RelativeTensor.obj M.obj N') P.obj g))) ≫
      Right.degreeZeroHomEquiv (InternalHom.obj N' P.obj) (InternalHom.obj N P.obj)
        (InternalHom.mapSource (P := P.obj) f)
  simp only [LinearEquiv.symm_apply_apply, ← degreeZeroHomEquiv_comp]
  exact congrArg (Right.degreeZeroHomEquiv _ _)
    (congrArg (fun e : _ →ₗ[R] _ => e g) (degreeEquiv_natural_middle f 0))

/-- Tensoring with a fixed graded bimodule is left adjoint to fixed-source graded internal Hom
on the canonical degree-zero categories. -/
@[stacks 09LN "degree-zero graded tensor-Hom adjunction"]
def adjunction (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝) :
    RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N ⊣
      InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv.{i, u, v, w, x, y} N
      homEquiv_naturality_left_symm :=
        homEquiv_naturality_left_symm.{i, u, v, w, x, y} N
      homEquiv_naturality_right :=
        homEquiv_naturality_right.{i, u, v, w, x, y} N }

set_option backward.isDefEq.respectTransparency false in
/-- The explicit internal-Hom transformation induced by a graded bimodule morphism is the
mate of the corresponding relative tensor transformation. -/
@[stacks 09LN "mate compatibility of graded tensor and internal Hom"]
theorem internalHomMap_eq_conjugateEquiv
    {N N' : Bimodule.{i, y, w, v, u} 𝒜 𝒝} (f : N ⟶ N') :
    InternalHom.DegreeZero.map.{i, u, v, w, y, x} f =
      conjugateEquiv (adjunction.{i, u, v, w, x, y} N')
        (adjunction.{i, u, v, w, x, y} N)
        (RelativeTensor.DegreeZero.map.{i, u, v, w, x, y} f) := by
  apply NatTrans.ext
  funext P
  have h := homEquiv_naturality_middle.{i, u, v, w, x, y} f
    ((InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N').obj P) P
    ((adjunction.{i, u, v, w, x, y} N').counit.app P)
  have he (Q : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
      (M : CategoryTheory.GradedCategory.DegreeZero (R := R)
        (Right.{i, max i (max x y), v, u} 𝒜) ι) :
      (adjunction.{i, u, v, w, x, y} Q).homEquiv M P =
        homEquiv.{i, u, v, w, x, y} Q M P := by
    exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) M) P
  rw [← he N, ← he N'] at h
  have hc : (adjunction.{i, u, v, w, x, y} N').homEquiv _ P
      ((adjunction.{i, u, v, w, x, y} N').counit.app P) = 𝟙 _ := by
    rw [← (adjunction.{i, u, v, w, x, y} N').homEquiv_symm_id P,
      Equiv.apply_symm_apply]
  rw [hc, Category.id_comp] at h
  rw [Adjunction.homEquiv_apply, Functor.map_comp] at h
  rw [conjugateEquiv_apply_app]
  exact h.symm

/-- The Hom equivalences of the fixed-bimodule adjunctions are natural in their shared graded
bimodule parameter, expressed through the bundled parameter functors. -/
theorem homEquiv_naturality_parameter
    {N N' : Bimodule.{i, y, w, v, u} 𝒜 𝒝} (f : N ⟶ N')
    {M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι}
    {P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι}
    (g : ((RelativeTensor.DegreeZero.bimoduleFunctor.{i, u, v, w, x, y}
      (𝒜 := 𝒜) (𝒝 := 𝒝)).obj N').obj M ⟶ P) :
    (adjunction.{i, u, v, w, x, y} N).homEquiv M P
        (((RelativeTensor.DegreeZero.bimoduleFunctor.{i, u, v, w, x, y}
          (𝒜 := 𝒜) (𝒝 := 𝒝)).map f).app M ≫ g) =
      (adjunction.{i, u, v, w, x, y} N').homEquiv M P g ≫
        ((InternalHom.DegreeZero.bimoduleFunctor.{i, u, v, w, y, x}
          (𝒜 := 𝒜) (𝒝 := 𝒝)).map f.op).app P := by
  simpa only [adjunction, Adjunction.mkOfHomEquiv_homEquiv,
    RelativeTensor.DegreeZero.bimoduleFunctor, InternalHom.DegreeZero.bimoduleFunctor,
    Quiver.Hom.unop_op] using
    homEquiv_naturality_middle.{i, u, v, w, x, y} f M P g

/-- The graded relative tensor and internal-Hom bifunctors form a Mathlib-style adjunction
with the graded bimodule as parameter. -/
@[stacks 09LN "parametrized graded tensor-Hom adjunction"]
def parametrizedAdjunction :
    RelativeTensor.DegreeZero.bimoduleFunctor.{i, u, v, w, x, y}
        (𝒜 := 𝒜) (𝒝 := 𝒝) ⊣₂
      InternalHom.DegreeZero.bimoduleFunctor.{i, u, v, w, y, x}
        (𝒜 := 𝒜) (𝒝 := 𝒝) :=
  ParametrizedAdjunction.mk'
    (fun N => adjunction.{i, u, v, w, x, y} N)
    (fun {N N'} f {M} {P} g =>
      homEquiv_naturality_parameter.{i, u, v, w, x, y}
        (N := N) (N' := N') f (M := M) (P := P) g)

/-- The adjunction at a graded bimodule parameter is the fixed-bimodule tensor-Hom
adjunction. -/
@[simp]
theorem parametrizedAdjunction_adj
    (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝) :
    (parametrizedAdjunction.{i, u, v, w, x, y}
      (𝒜 := 𝒜) (𝒝 := 𝒝)).adj N = adjunction.{i, u, v, w, x, y} N := by rfl

/-- The fixed-bimodule relative tensor functor is recognized as a left adjoint. -/
instance tensorIsLeftAdjoint (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝) :
    (RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N).IsLeftAdjoint :=
  (adjunction.{i, u, v, w, x, y} N).isLeftAdjoint

/-- The fixed-source internal-Hom functor is recognized as a right adjoint. -/
instance internalHomIsRightAdjoint (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝) :
    (InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N).IsRightAdjoint :=
  (adjunction.{i, u, v, w, x, y} N).isRightAdjoint

/-- The Hom equivalence of the degree-zero adjunction is categorical tensor-Hom currying. -/
@[simp]
theorem adjunction_homEquiv (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι)
    (P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι) :
    (adjunction.{i, u, v, w, x, y} N).homEquiv M P =
      homEquiv.{i, u, v, w, x, y} N M P := by
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) M) P

/-- The degree-zero adjunction unit is currying of the identity tensor morphism. -/
theorem adjunction_unit_app (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (M : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), v, u} 𝒜) ι) :
    (adjunction.{i, u, v, w, x, y} N).unit.app M =
      homEquiv.{i, u, v, w, x, y} N M
        ((RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N).obj M)
        (𝟙 ((RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N).obj M)) := by
  rw [← Adjunction.homEquiv_id, adjunction_homEquiv]

/-- The degree-zero adjunction counit is uncurrying of the identity internal-Hom morphism. -/
theorem adjunction_counit_app (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max x y), w, u} 𝒝) ι) :
    (adjunction.{i, u, v, w, x, y} N).counit.app P =
      (homEquiv.{i, u, v, w, x, y} N
        ((InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N).obj P) P).symm
          (𝟙 ((InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N).obj P)) := by
  rw [← Adjunction.homEquiv_symm_id, adjunction_homEquiv]

end DegreeZero

#synth (RelativeTensor.DegreeZero.functor.{i, u, v, w, x, y} N).IsLeftAdjoint
#synth (InternalHom.DegreeZero.functor.{i, u, v, w, y, x} N).IsRightAdjoint

end GradedModule.TensorHom
