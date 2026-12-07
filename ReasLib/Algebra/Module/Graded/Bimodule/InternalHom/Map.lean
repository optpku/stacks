module

public import ReasLib.Algebra.Module.Graded.Bimodule.Category
public import ReasLib.Algebra.Module.Graded.Bimodule.InternalHom

/-!
# Maps on Graded Internal Hom

The graded internal Hom is contravariant in its bimodule source and covariant in its right
graded-module target.  This file constructs both actions degree by degree, extends them across
the finite direct sum of homogeneous maps, and then lifts them to canonical degree-zero maps
between the wrapped internal-Hom objects.
-/

@[expose] public section

noncomputable section

namespace GradedModule.InternalHom

open CategoryTheory
open scoped DirectSum

universe i u v w y z

variable {ι : Type i} [DecidableEq ι] [AddCommMonoid ι]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
variable {𝒝 : ι → Submodule R B} [GradedAlgebra 𝒝]

variable {N N' N'' : Bimodule.{i, y, w, v, u} 𝒜 𝒝}
variable {P P' P'' : Right.{i, z, w, u} 𝒝}

/-- Postcompose one degree-`k` map by a degree-zero target map. -/
def mapTargetComponent (f : Right.HomogeneousMap P P' 0) (k : ι) :
    Right.HomogeneousMap N.toRight P k →ₗ[R]
      Right.HomogeneousMap N.toRight P' k :=
  Right.HomogeneousMap.postcompZeroLinear f

/-- Postcomposition on the finite direct sum of all homogeneous map degrees. -/
def mapTargetHom (f : Right.HomogeneousMap P P' 0) :
    Right.Hom N.toRight P →ₗ[R] Right.Hom N.toRight P' :=
  Right.Hom.postcompZero f

private theorem action_op_of (j k : ι) (a : 𝒜 j)
    (h : Right.HomogeneousMap N.toRight P k) :
    action N P (MulOpposite.op a.1) (Right.Hom.of N.toRight P k h) =
      Right.Hom.of N.toRight P (k + j) (smulHomogeneous N P a h) := by
  change decomposedAction N P (DirectSum.decomposeLinearEquiv 𝒜 a.1)
    (Right.Hom.of N.toRight P k h) = _
  rw [DirectSum.decomposeLinearEquiv_apply_coe]
  simp only [decomposedAction, DirectSum.toModule_lof]
  exact DirectSum.toModule_lof R (φ := fun k ↦ componentAction N P j k a) k h

private theorem mapTargetHom_action (f : Right.HomogeneousMap P P' 0) (a : A)
    (h : Right.Hom N.toRight P) :
    mapTargetHom f (action N P (MulOpposite.op a) h) =
      action N P' (MulOpposite.op a) (mapTargetHom f h) := by
  induction a using DirectSum.Decomposition.inductionOn (ℳ := 𝒜) with
  | zero => simp
  | add a b ha hb =>
    simp only [MulOpposite.op_add, map_add, LinearMap.add_apply, ha, hb]
  | @homogeneous j a =>
    induction h using DirectSum.induction_on with
    | zero => simp
    | add h h' hh hh' => simp only [map_add, hh, hh']
    | of k h =>
      change mapTargetHom f
          (action N P (MulOpposite.op a.1) (Right.Hom.of N.toRight P k h)) =
        action N P' (MulOpposite.op a.1)
          (mapTargetHom f (Right.Hom.of N.toRight P k h))
      rw [action_op_of]
      simp only [mapTargetHom, Right.Hom.postcompZero_of]
      rw [action_op_of]
      apply congrArg (Right.Hom.of N.toRight P' (k + j))
      apply Subtype.ext
      apply LinearMap.ext
      intro n
      rw [Right.HomogeneousMap.postcompZero_apply]
      change f.1 (h.1 (a.1 • n)) =
        (Right.HomogeneousMap.postcompZero f h).1 (a.1 • n)
      exact (Right.HomogeneousMap.postcompZero_apply f h (a.1 • n)).symm

/-- Postcomposition lifted to the instance-safe internal-Hom wrappers. -/
def mapTargetLinear (f : Right.HomogeneousMap P P' 0) :
    InternalHom N P →ₗ[Aᵐᵒᵖ] InternalHom N P' where
  toFun g := ofHom (mapTargetHom (N := N) f g.toHom)
  map_add' := by
    intro h h'
    apply ext
    exact (mapTargetHom f).map_add h.toHom h'.toHom
  map_smul' := by
    intro a h
    apply ext
    exact mapTargetHom_action f (MulOpposite.unop a) h.toHom

/-- The covariant action of a degree-zero target map on graded internal-Hom objects. -/
@[stacks 09LN "covariance of graded relative internal Hom in the target"]
def mapTarget (f : Right.HomogeneousMap P P' 0) :
    Right.HomogeneousMap (obj N P) (obj N P') 0 :=
  ⟨mapTargetLinear (N := N) f, by
    intro k h hh
    change ofHom (mapTargetHom f h.toHom) ∈ grading N P' (k + 0)
    rw [add_zero]
    apply (mem_grading_iff N P' k _).mpr
    rcases (mem_grading_iff N P k h).mp hh with ⟨g, hg⟩
    refine ⟨Right.HomogeneousMap.postcompZero f g, ?_⟩
    change Right.Hom.of N.toRight P' k _ = mapTargetHom f h.toHom
    rw [← hg]
    exact (Right.Hom.postcompZero_of f k g).symm⟩

/-- Precompose one degree-`k` map by a degree-zero bimodule morphism. -/
def mapSourceComponent (f : Bimodule.Hom N N') (k : ι) :
    Right.HomogeneousMap N'.toRight P k →ₗ[R]
      Right.HomogeneousMap N.toRight P k :=
  Right.HomogeneousMap.precompZeroLinear (Bimodule.Hom.toRightHom f)

/-- Precomposition on the finite direct sum of all homogeneous map degrees. -/
def mapSourceHom (f : Bimodule.Hom N N') :
    Right.Hom N'.toRight P →ₗ[R] Right.Hom N.toRight P :=
  Right.Hom.precompZero (Bimodule.Hom.toRightHom f)

private theorem mapSourceHom_action (f : Bimodule.Hom N N') (a : A)
    (h : Right.Hom N'.toRight P) :
    mapSourceHom f (action N' P (MulOpposite.op a) h) =
      action N P (MulOpposite.op a) (mapSourceHom f h) := by
  induction a using DirectSum.Decomposition.inductionOn (ℳ := 𝒜) with
  | zero => simp
  | add a b ha hb =>
    simp only [MulOpposite.op_add, map_add, LinearMap.add_apply, ha, hb]
  | @homogeneous j a =>
    induction h using DirectSum.induction_on with
    | zero => simp
    | add h h' hh hh' => simp only [map_add, hh, hh']
    | of k h =>
      change mapSourceHom f
          (action N' P (MulOpposite.op a.1) (Right.Hom.of N'.toRight P k h)) =
        action N P (MulOpposite.op a.1)
          (mapSourceHom f (Right.Hom.of N'.toRight P k h))
      rw [action_op_of]
      simp only [mapSourceHom, Right.Hom.precompZero_of]
      rw [action_op_of]
      apply congrArg (Right.Hom.of N.toRight P (k + j))
      apply Subtype.ext
      apply LinearMap.ext
      intro n
      rw [Right.HomogeneousMap.precompZero_apply]
      change h.1 (a.1 • Bimodule.Hom.toLinearMap f n) =
        (Right.HomogeneousMap.precompZero h (Bimodule.Hom.toRightHom f)).1 (a.1 • n)
      rw [Right.HomogeneousMap.precompZero_apply]
      change h.1 (a.1 • Bimodule.Hom.toLinearMap f n) =
        h.1 (Bimodule.Hom.toLinearMap f (a.1 • n))
      exact congrArg h.1 (Bimodule.Hom.map_leftAction f a.1 n).symm

/-- Precomposition lifted to the instance-safe internal-Hom wrappers. -/
def mapSourceLinear (f : Bimodule.Hom N N') :
    InternalHom N' P →ₗ[Aᵐᵒᵖ] InternalHom N P where
  toFun g := ofHom (mapSourceHom (P := P) f g.toHom)
  map_add' := by
    intro h h'
    apply ext
    exact (mapSourceHom f).map_add h.toHom h'.toHom
  map_smul' := by
    intro a h
    apply ext
    exact mapSourceHom_action f (MulOpposite.unop a) h.toHom

/-- The contravariant action of a degree-zero bimodule morphism on graded internal-Hom objects. -/
@[stacks 09LN "contravariance of graded relative internal Hom in the source"]
def mapSource (f : Bimodule.Hom N N') :
    Right.HomogeneousMap (obj N' P) (obj N P) 0 :=
  ⟨mapSourceLinear (P := P) f, by
    intro k h hh
    change ofHom (mapSourceHom f h.toHom) ∈ grading N P (k + 0)
    rw [add_zero]
    apply (mem_grading_iff N P k _).mpr
    rcases (mem_grading_iff N' P k h).mp hh with ⟨g, hg⟩
    refine ⟨Right.HomogeneousMap.precompZero g (Bimodule.Hom.toRightHom f), ?_⟩
    change Right.Hom.of N.toRight P k _ = mapSourceHom f h.toHom
    rw [← hg]
    exact (Right.Hom.precompZero_of (Bimodule.Hom.toRightHom f) k g).symm⟩

/-- Simultaneous source precomposition and target postcomposition on graded internal Hom. -/
@[stacks 09LN "functoriality of graded relative internal Hom"]
def map (f : Bimodule.Hom N N') (g : Right.HomogeneousMap P P' 0) :
    Right.HomogeneousMap (obj N' P) (obj N P') 0 :=
  Right.HomogeneousMap.compZero (mapTarget (N := N) g) (mapSource (P := P) f)

/-- Target postcomposition on one homogeneous component evaluates by ordinary composition. -/
@[simp]
theorem mapTargetComponent_apply (f : Right.HomogeneousMap P P' 0) (k : ι)
    (g : Right.HomogeneousMap N.toRight P k) (n : N) :
    (mapTargetComponent (N := N) f k g).1 n = f.1 (g.1 n) := by
  exact Right.HomogeneousMap.postcompZero_apply f g n

/-- Source precomposition on one homogeneous component evaluates by ordinary composition. -/
@[simp]
theorem mapSourceComponent_apply (f : Bimodule.Hom N N') (k : ι)
    (g : Right.HomogeneousMap N'.toRight P k) (n : N) :
    (mapSourceComponent (P := P) f k g).1 n =
      g.1 (Bimodule.Hom.toLinearMap f n) := by
  exact Right.HomogeneousMap.precompZero_apply g (Bimodule.Hom.toRightHom f) n

/-- Target postcomposition on total graded Hom evaluates after forgetting the direct sum. -/
@[simp]
theorem mapTargetHom_apply (f : Right.HomogeneousMap P P' 0)
    (g : Right.Hom N.toRight P) (n : N) :
    Right.Hom.toLinearMap N.toRight P' (mapTargetHom (N := N) f g) n =
      f.1 (Right.Hom.toLinearMap N.toRight P g n) := by
  induction g using DirectSum.induction_on with
  | zero => simp
  | add g h hg hh => simp only [map_add, LinearMap.add_apply, hg, hh]
  | of k g =>
    change Right.Hom.toLinearMap N.toRight P'
        (Right.Hom.postcompZero f (Right.Hom.of N.toRight P k g)) n =
      f.1 (Right.Hom.toLinearMap N.toRight P (Right.Hom.of N.toRight P k g) n)
    rw [Right.Hom.postcompZero_of, Right.Hom.toLinearMap_of, Right.Hom.toLinearMap_of]
    exact Right.HomogeneousMap.postcompZero_apply f g n

/-- Source precomposition on total graded Hom evaluates after forgetting the direct sum. -/
@[simp]
theorem mapSourceHom_apply (f : Bimodule.Hom N N')
    (g : Right.Hom N'.toRight P) (n : N) :
    Right.Hom.toLinearMap N.toRight P (mapSourceHom (P := P) f g) n =
      Right.Hom.toLinearMap N'.toRight P g (Bimodule.Hom.toLinearMap f n) := by
  induction g using DirectSum.induction_on with
  | zero => simp
  | add g h hg hh => simp only [map_add, LinearMap.add_apply, hg, hh]
  | of k g =>
    change Right.Hom.toLinearMap N.toRight P
        (Right.Hom.precompZero (Bimodule.Hom.toRightHom f)
          (Right.Hom.of N'.toRight P k g)) n =
      Right.Hom.toLinearMap N'.toRight P (Right.Hom.of N'.toRight P k g)
        (Bimodule.Hom.toLinearMap f n)
    rw [Right.Hom.precompZero_of, Right.Hom.toLinearMap_of, Right.Hom.toLinearMap_of]
    exact Right.HomogeneousMap.precompZero_apply g (Bimodule.Hom.toRightHom f) n

/-- The target action on internal-Hom objects is pointwise postcomposition. -/
@[simp]
theorem mapTarget_apply (f : Right.HomogeneousMap P P' 0)
    (g : InternalHom N P) (n : N) :
    toLinearMap N P' ((mapTarget (N := N) f).1 g) n = f.1 (g n) := by
  exact mapTargetHom_apply f g.toHom n

/-- The source action on internal-Hom objects is pointwise precomposition. -/
@[simp]
theorem mapSource_apply (f : Bimodule.Hom N N')
    (g : InternalHom N' P) (n : N) :
    toLinearMap N P ((mapSource (P := P) f).1 g) n =
      g (Bimodule.Hom.toLinearMap f n) := by
  exact mapSourceHom_apply f g.toHom n

/-- The simultaneous action evaluates by precomposition followed by postcomposition. -/
@[simp]
theorem map_apply (f : Bimodule.Hom N N') (g : Right.HomogeneousMap P P' 0)
    (h : InternalHom N' P) (n : N) :
    toLinearMap N P' ((map f g).1 h) n =
      g.1 (h (Bimodule.Hom.toLinearMap f n)) := by
  simp only [map, Right.HomogeneousMap.compZero_apply, mapTarget_apply,
    coe_apply, mapSource_apply]

/-- Postcomposition by the degree-zero identity is the identity internal-Hom map. -/
@[simp]
theorem mapTarget_id (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (P : Right.{i, z, w, u} 𝒝) :
    mapTarget (N := N) (Right.HomogeneousMap.id P) =
      Right.HomogeneousMap.id (obj N P) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  simp only [GradedModule.HomogeneousMap.id_apply]
  apply ext
  change Right.Hom.postcompZero (Right.HomogeneousMap.id P) h.toHom = h.toHom
  rw [Right.Hom.postcompZero_id]
  rfl

/-- Target postcomposition preserves composition of degree-zero maps. -/
theorem mapTarget_comp (f : Right.HomogeneousMap P P' 0)
    (g : Right.HomogeneousMap P' P'' 0) :
    mapTarget (N := N) (Right.HomogeneousMap.compZero g f) =
      Right.HomogeneousMap.compZero (mapTarget (N := N) g) (mapTarget (N := N) f) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  simp only [Right.HomogeneousMap.compZero_apply]
  apply ext
  change Right.Hom.postcompZero (Right.HomogeneousMap.compZero g f) h.toHom =
    Right.Hom.postcompZero g (Right.Hom.postcompZero f h.toHom)
  rw [Right.Hom.postcompZero_comp]
  rfl

/-- Precomposition by the identity bimodule morphism is the identity internal-Hom map. -/
@[simp]
theorem mapSource_id (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (P : Right.{i, z, w, u} 𝒝) :
    mapSource (P := P) (Bimodule.Hom.id N) =
      Right.HomogeneousMap.id (obj N P) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  simp only [GradedModule.HomogeneousMap.id_apply]
  apply ext
  change Right.Hom.precompZero (Right.HomogeneousMap.id N.toRight) h.toHom = h.toHom
  rw [Right.Hom.precompZero_id]
  rfl

/-- Source precomposition reverses composition of bimodule morphisms. -/
theorem mapSource_comp (f : Bimodule.Hom N N') (g : Bimodule.Hom N' N'') :
    mapSource (P := P) (Bimodule.Hom.comp g f) =
      Right.HomogeneousMap.compZero (mapSource (P := P) f) (mapSource (P := P) g) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  simp only [Right.HomogeneousMap.compZero_apply]
  apply ext
  have hf : Bimodule.Hom.toRightHom (Bimodule.Hom.comp g f) =
      Right.HomogeneousMap.compZero (Bimodule.Hom.toRightHom g)
        (Bimodule.Hom.toRightHom f) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro n
    exact (Right.HomogeneousMap.compZero_apply (Bimodule.Hom.toRightHom g)
      (Bimodule.Hom.toRightHom f) n).symm
  change Right.Hom.precompZero (Bimodule.Hom.toRightHom (Bimodule.Hom.comp g f))
      h.toHom =
    Right.Hom.precompZero (Bimodule.Hom.toRightHom f)
      (Right.Hom.precompZero (Bimodule.Hom.toRightHom g) h.toHom)
  rw [hf, Right.Hom.precompZero_comp]
  rfl

/-- Source precomposition commutes with target postcomposition. -/
theorem map_interchange (f : Bimodule.Hom N N')
    (g : Right.HomogeneousMap P P' 0) :
    Right.HomogeneousMap.compZero (mapSource (P := P') f) (mapTarget (N := N') g) =
      Right.HomogeneousMap.compZero (mapTarget (N := N) g) (mapSource (P := P) f) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  simp only [Right.HomogeneousMap.compZero_apply]
  apply ext
  exact congrArg (fun F => F h.toHom)
    (Right.Hom.postcompZero_precompZero g (Bimodule.Hom.toRightHom f)).symm

/-- The simultaneous internal-Hom action sends identities to the identity. -/
@[simp]
theorem map_id (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (P : Right.{i, z, w, u} 𝒝) :
    map (Bimodule.Hom.id N) (Right.HomogeneousMap.id P) =
      Right.HomogeneousMap.id (obj N P) := by
  simp only [map, mapTarget_id, mapSource_id, Right.HomogeneousMap.compZero_id]

/-- Composition for the simultaneous contravariant-covariant internal-Hom action. -/
theorem map_comp (f : Bimodule.Hom N N') (f' : Bimodule.Hom N' N'')
    (g : Right.HomogeneousMap P P' 0) (g' : Right.HomogeneousMap P' P'' 0) :
    map (Bimodule.Hom.comp f' f) (Right.HomogeneousMap.compZero g' g) =
      Right.HomogeneousMap.compZero (map f g') (map f' g) := by
  rw [map, mapTarget_comp, mapSource_comp]
  simp only [map, Right.HomogeneousMap.compZero_assoc]
  rw [← Right.HomogeneousMap.compZero_assoc (mapTarget g) (mapSource f)]
  rw [← map_interchange f g]
  simp only [Right.HomogeneousMap.compZero_assoc]

private theorem mapTarget_add (f g : Right.HomogeneousMap P P' 0) :
    mapTarget (N := N) (f + g) = mapTarget f + mapTarget g := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  apply ext
  change Right.Hom.postcompZero (f + g) h.toHom =
    Right.Hom.postcompZero f h.toHom + Right.Hom.postcompZero g h.toHom
  generalize h.toHom = t
  induction t using DirectSum.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']; abel
  | of k t =>
    change Right.Hom.postcompZero (f + g) (Right.Hom.of N.toRight P k t) =
      Right.Hom.postcompZero f (Right.Hom.of N.toRight P k t) +
        Right.Hom.postcompZero g (Right.Hom.of N.toRight P k t)
    simp only [Right.Hom.postcompZero_of]
    rw [← map_add]
    apply congrArg (Right.Hom.of N.toRight P' k)
    apply Subtype.ext
    apply LinearMap.ext
    intro n
    change (Right.HomogeneousMap.postcompZero (f + g) t).1 n =
      (Right.HomogeneousMap.postcompZero f t).1 n +
        (Right.HomogeneousMap.postcompZero g t).1 n
    simp only [Right.HomogeneousMap.postcompZero_apply]
    rfl

private theorem mapTarget_smul (r : R) (f : Right.HomogeneousMap P P' 0) :
    mapTarget (N := N) (r • f) = r • mapTarget f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  apply ext
  change Right.Hom.postcompZero (r • f) h.toHom = r • Right.Hom.postcompZero f h.toHom
  generalize h.toHom = t
  induction t using DirectSum.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht', smul_add]
  | of k t =>
    change Right.Hom.postcompZero (r • f) (Right.Hom.of N.toRight P k t) =
      r • Right.Hom.postcompZero f (Right.Hom.of N.toRight P k t)
    simp only [Right.Hom.postcompZero_of]
    rw [← map_smul]
    apply congrArg (Right.Hom.of N.toRight P' k)
    apply Subtype.ext
    apply LinearMap.ext
    intro n
    change (Right.HomogeneousMap.postcompZero (r • f) t).1 n =
      r • (Right.HomogeneousMap.postcompZero f t).1 n
    simp only [Right.HomogeneousMap.postcompZero_apply]
    rfl

private theorem degreeZeroHomEquiv_comp
    {K L Q : Right.{i, z, w, u} 𝒝}
    (f : Right.HomogeneousMap K L 0) (g : Right.HomogeneousMap L Q 0) :
    Right.degreeZeroHomEquiv K Q (Right.HomogeneousMap.compZero g f) =
      Right.degreeZeroHomEquiv K L f ≫ Right.degreeZeroHomEquiv L Q g := by
  apply WideSubcategory.hom_ext
  change Right.Hom.of K Q 0 (Right.HomogeneousMap.compZero g f) =
    Right.Hom.comp (Right.Hom.of L Q 0 g) (Right.Hom.of K L 0 f)
  simp only [Right.Hom.comp, Right.Hom.compLinear, Right.HomogeneousMap.postcomp,
    Right.Hom.of, DirectSum.toModule_lof, LinearMap.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  have of_eq {a b : ι} (hab : a = b)
      (p : Right.HomogeneousMap K Q a) (q : Right.HomogeneousMap K Q b)
      (hpq : p.1 = q.1) : Right.Hom.of K Q a p = Right.Hom.of K Q b q := by
    subst b
    exact congrArg (Right.Hom.of K Q a) (Subtype.ext hpq)
  apply of_eq (zero_add (0 : ι)).symm
  apply LinearMap.ext
  intro n
  simp only [Right.HomogeneousMap.compZero_apply, Right.HomogeneousMap.comp_apply]

namespace DegreeZero

/-- Fixed-source graded internal Hom as a functor between the canonical degree-zero categories
of right graded modules. -/
@[stacks 09LN "fixed-bimodule graded internal Hom functor"]
def functor (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝) :
    CategoryTheory.GradedCategory.DegreeZero (R := R)
        (Right.{i, max i (max y z), w, u} 𝒝) ι ⥤
      CategoryTheory.GradedCategory.DegreeZero (R := R)
        (Right.{i, max i (max y z), v, u} 𝒜) ι where
  obj P := ⟨InternalHom.obj N P.obj⟩
  map {P P'} f :=
    Right.degreeZeroHomEquiv (InternalHom.obj N P.obj) (InternalHom.obj N P'.obj)
      (InternalHom.mapTarget (N := N)
        ((Right.degreeZeroHomEquiv P.obj P'.obj).symm f))
  map_id := by
    intro P
    rw [show (Right.degreeZeroHomEquiv P.obj P.obj).symm (𝟙 P) =
        Right.HomogeneousMap.id P.obj from
      (Right.degreeZeroHomEquiv P.obj P.obj).symm_apply_eq.mpr rfl,
      InternalHom.mapTarget_id]
    rfl
  map_comp := by
    intro P P' P'' f g
    obtain ⟨f, rfl⟩ := (Right.degreeZeroHomEquiv P.obj P'.obj).surjective f
    obtain ⟨g, rfl⟩ := (Right.degreeZeroHomEquiv P'.obj P''.obj).surjective g
    rw [← degreeZeroHomEquiv_comp]
    simp only [LinearEquiv.symm_apply_apply]
    rw [InternalHom.mapTarget_comp, degreeZeroHomEquiv_comp]

/-- The fixed-source internal-Hom functor has the canonical graded internal-Hom object at every
right graded module. -/
@[simp]
theorem functor_obj_obj (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    (P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max y z), w, u} 𝒝) ι) :
    ((functor.{i, u, v, w, y, z} N).obj P).obj =
      InternalHom.obj N P.obj := rfl

/-- The fixed-source internal-Hom functor maps a degree-zero morphism by canonical
postcomposition. -/
@[simp]
theorem functor_map (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝)
    {P P' : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max y z), w, u} 𝒝) ι}
    (f : P ⟶ P') :
    (functor.{i, u, v, w, y, z} N).map f =
      Right.degreeZeroHomEquiv (InternalHom.obj N P.obj) (InternalHom.obj N P'.obj)
        (InternalHom.mapTarget (N := N)
          ((Right.degreeZeroHomEquiv P.obj P'.obj).symm f)) := rfl

/-- Fixed-source graded internal Hom is additive on degree-zero morphisms. -/
instance functorAdditive (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝) :
    (functor.{i, u, v, w, y, z} N).Additive where
  map_add := by
    intro P P' f g
    simp only [functor_map, map_add, mapTarget_add]
    rfl

/-- Fixed-source graded internal Hom is `R`-linear on degree-zero morphisms. -/
instance functorLinear (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝) :
    Functor.Linear R (functor.{i, u, v, w, y, z} N) where
  map_smul := by
    intro P P' f r
    simp only [functor_map, map_smul, mapTarget_smul]
    rfl

/-- A graded bimodule morphism induces a contravariant natural transformation between the
corresponding fixed-source internal-Hom functors. -/
@[stacks 09LN "naturality of graded internal Hom in the bimodule"]
def map (f : N ⟶ N') :
    functor.{i, u, v, w, y, z} N' ⟶ functor.{i, u, v, w, y, z} N where
  app P :=
    Right.degreeZeroHomEquiv (InternalHom.obj N' P.obj) (InternalHom.obj N P.obj)
      (InternalHom.mapSource (P := P.obj) f)
  naturality := by
    intro P P' h
    obtain ⟨h, rfl⟩ := (Right.degreeZeroHomEquiv P.obj P'.obj).surjective h
    change Right.degreeZeroHomEquiv _ _
        (InternalHom.mapTarget (N := N')
          ((Right.degreeZeroHomEquiv P.obj P'.obj).symm
            (Right.degreeZeroHomEquiv P.obj P'.obj h))) ≫
        Right.degreeZeroHomEquiv _ _ (InternalHom.mapSource (P := P'.obj) f) =
      Right.degreeZeroHomEquiv _ _ (InternalHom.mapSource (P := P.obj) f) ≫
        Right.degreeZeroHomEquiv _ _
          (InternalHom.mapTarget (N := N)
            ((Right.degreeZeroHomEquiv P.obj P'.obj).symm
              (Right.degreeZeroHomEquiv P.obj P'.obj h)))
    simp only [LinearEquiv.symm_apply_apply, ← degreeZeroHomEquiv_comp]
    exact congrArg (Right.degreeZeroHomEquiv _ _) (InternalHom.map_interchange f h)

/-- A component of bimodule precomposition is the canonical source map on graded internal
Hom. -/
@[simp]
theorem map_app (f : N ⟶ N')
    (P : CategoryTheory.GradedCategory.DegreeZero (R := R)
      (Right.{i, max i (max y z), w, u} 𝒝) ι) :
    (map.{i, u, v, w, y, z} f).app P =
      Right.degreeZeroHomEquiv (InternalHom.obj N' P.obj) (InternalHom.obj N P.obj)
        (InternalHom.mapSource (P := P.obj) f) := rfl

/-- The identity graded bimodule morphism induces the identity internal-Hom transformation. -/
@[simp]
theorem map_id (N : Bimodule.{i, y, w, v, u} 𝒜 𝒝) :
    map.{i, u, v, w, y, z} (𝟙 N) = 𝟙 (functor.{i, u, v, w, y, z} N) := by
  apply NatTrans.ext
  funext P
  change Right.degreeZeroHomEquiv _ _ (InternalHom.mapSource (P := P.obj)
    (Bimodule.Hom.id N)) = 𝟙 _
  rw [InternalHom.mapSource_id]
  rfl

/-- Internal-Hom transformations reverse composition of graded bimodule morphisms. -/
@[simp]
theorem map_comp (f : N ⟶ N') (g : N' ⟶ N'') :
    map.{i, u, v, w, y, z} (f ≫ g) =
      map.{i, u, v, w, y, z} g ≫ map.{i, u, v, w, y, z} f := by
  apply NatTrans.ext
  funext P
  change Right.degreeZeroHomEquiv _ _ (InternalHom.mapSource (P := P.obj)
      (Bimodule.Hom.comp g f)) =
    Right.degreeZeroHomEquiv _ _ (InternalHom.mapSource (P := P.obj) g) ≫
      Right.degreeZeroHomEquiv _ _ (InternalHom.mapSource (P := P.obj) f)
  rw [InternalHom.mapSource_comp, degreeZeroHomEquiv_comp]

/-- Graded internal Hom as a contravariant functor of its bimodule source, valued in functors
between the canonical degree-zero graded-module categories. -/
@[stacks 09LN "graded internal Hom as a functor of the bimodule"]
def bimoduleFunctor :
    (Bimodule.{i, y, w, v, u} 𝒜 𝒝)ᵒᵖ ⥤
      (CategoryTheory.GradedCategory.DegreeZero (R := R)
          (Right.{i, max i (max y z), w, u} 𝒝) ι ⥤
        CategoryTheory.GradedCategory.DegreeZero (R := R)
          (Right.{i, max i (max y z), v, u} 𝒜) ι) where
  obj N := functor.{i, u, v, w, y, z} N.unop
  map f := map.{i, u, v, w, y, z} f.unop
  map_id := by
    intro N
    exact map_id N.unop
  map_comp := by
    intro N N' N'' f g
    exact map_comp g.unop f.unop

/-- Evaluating the bimodule-parameter internal-Hom functor gives the fixed-source internal-Hom
functor. -/
@[simp]
theorem bimoduleFunctor_obj (N : (Bimodule.{i, y, w, v, u} 𝒜 𝒝)ᵒᵖ) :
    (bimoduleFunctor.{i, u, v, w, y, z} (𝒜 := 𝒜) (𝒝 := 𝒝)).obj N =
      functor.{i, u, v, w, y, z} N.unop := rfl

/-- The bimodule-parameter internal-Hom functor maps an opposite morphism to canonical source
precomposition. -/
@[simp]
theorem bimoduleFunctor_map
    {N N' : (Bimodule.{i, y, w, v, u} 𝒜 𝒝)ᵒᵖ} (f : N ⟶ N') :
    (bimoduleFunctor.{i, u, v, w, y, z} (𝒜 := 𝒜) (𝒝 := 𝒝)).map f =
      map.{i, u, v, w, y, z} f.unop := rfl

end DegreeZero

end GradedModule.InternalHom
