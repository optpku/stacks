module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Logic.Small.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace ModuleValuedFunctor.TensorAdequate

/- The presheaf equivalence supplies genuine pointwise colimits for the
  bundled module-valued-functor category.  This is a proposition-valued
  instance; the resulting colimit object is the canonical `colimit` data. -/
noncomputable instance bundledHasColimitsOfShape (A : CommRingCat.{u})
    (J : Type u) [SmallCategory J] : HasColimitsOfShape J
      (ModuleValuedFunctor.bundled.{u, u} A) := by
  letI : Small.{u} J := small_self J
  letI : (ModuleValuedFunctor.presheafFunctor A).IsEquivalence :=
    (ModuleValuedFunctor.presheafEquivalence A).isEquivalence_functor
  exact Adjunction.hasColimitsOfShape_of_equivalence
    (ModuleValuedFunctor.presheafFunctor A)

/-- Colimits of the size of the module values exist, even though the algebra
category itself lives in the next universe. -/
noncomputable instance bundledHasColimitsOfSize (A : CommRingCat.{u}) :
    HasColimitsOfSize.{u, u} (ModuleValuedFunctor.bundled.{u, u} A) where
  has_colimits_of_shape J _ := bundledHasColimitsOfShape A J

end ModuleValuedFunctor.TensorAdequate

namespace ModuleValuedFunctor

/-- Small, explicit indices for all finite matrix kernel presentations over `A`.
The dimensions may be zero. -/
structure FiniteMatrix (A : CommRingCat.{u}) where
  sourceRank : ℕ
  targetRank : ℕ
  entries : Matrix (Fin targetRank) (Fin sourceRank) A

/-- The module map specified by a finite matrix in the standard bases. -/
noncomputable def FiniteMatrix.moduleMap {A : CommRingCat.{u}} (p : FiniteMatrix A) :
    ModuleCat.of A (Fin p.sourceRank → A) ⟶
      ModuleCat.of A (Fin p.targetRank → A) :=
  ModuleCat.ofHom (Matrix.toLin' p.entries)

/-- Coordinate formula for the map specified by the matrix. -/
@[simp] theorem FiniteMatrix.moduleMap_apply {A : CommRingCat.{u}}
    (p : FiniteMatrix A) (x : Fin p.sourceRank → A) (i : Fin p.targetRank) :
    p.moduleMap x i = ∑ j, p.entries i j * x j := rfl

/-- The image of a standard basis vector is the corresponding matrix column. -/
@[simp] theorem FiniteMatrix.moduleMap_single {A : CommRingCat.{u}}
    (p : FiniteMatrix A) (j : Fin p.sourceRank) (i : Fin p.targetRank) :
    p.moduleMap (Pi.single j 1) i = p.entries i j := by
  exact congrFun (Matrix.mulVec_single_one p.entries j) i

attribute [local instance] bundledHasZeroMorphisms bundledHasKernels

/-- The canonical kernel functor belonging to a finite matrix. No representative
of an isomorphism class is selected. -/
noncomputable def FiniteMatrix.kernelFunctor {A : CommRingCat.{u}}
    (p : FiniteMatrix A) : bundled.{u, u} A :=
  kernel ((tensorExtensionFunctor A).map p.moduleMap)

/-- The specified inclusion of a matrix kernel into its finite free source. -/
noncomputable def FiniteMatrix.kernelι {A : CommRingCat.{u}} (p : FiniteMatrix A) :
    p.kernelFunctor ⟶
      (tensorExtensionFunctor A).obj (ModuleCat.of A (Fin p.sourceRank → A)) :=
  kernel.ι ((tensorExtensionFunctor A).map p.moduleMap)

/-- Evaluating the categorical matrix kernel gives the usual kernel of the
specified scalar-extended module map. Both directions are supplied by the
proved preservation-of-kernels construction. -/
noncomputable def FiniteMatrix.kernelObjIso {A : CommRingCat.{u}}
    (p : FiniteMatrix A) (B : Under A) :
    p.kernelFunctor.obj B ≅
      kernel ((ModuleCat.extendScalars B.hom.hom).map p.moduleMap) := by
  let ev := presheafFunctor A ⋙
    PresheafOfModules.evaluation (coefficientPresheaf A) (Opposite.op (Opposite.op B))
  letI : (presheafFunctor A).IsEquivalence :=
    (presheafEquivalence A).isEquivalence_functor
  letI : (presheafFunctor A).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  exact PreservesKernel.iso ev ((tensorExtensionFunctor A).map p.moduleMap)

/-- The pointwise comparison carries the kernel inclusion to the categorical
kernel inclusion, so it is anchored to the specified matrix map. -/
@[reassoc (attr := simp)] theorem FiniteMatrix.kernelObjIso_hom_ι
    {A : CommRingCat.{u}} (p : FiniteMatrix A) (B : Under A) :
    (p.kernelObjIso B).hom ≫
        kernel.ι ((ModuleCat.extendScalars B.hom.hom).map p.moduleMap) =
      p.kernelι.app B := by
  let ev := presheafFunctor A ⋙
    PresheafOfModules.evaluation (coefficientPresheaf A) (Opposite.op (Opposite.op B))
  letI : (presheafFunctor A).IsEquivalence :=
    (presheafEquivalence A).isEquivalence_functor
  letI : (presheafFunctor A).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  change (PreservesKernel.iso ev ((tensorExtensionFunctor A).map p.moduleMap)).hom ≫
      kernel.ι (ev.map ((tensorExtensionFunctor A).map p.moduleMap)) =
    ev.map (kernel.ι ((tensorExtensionFunctor A).map p.moduleMap))
  rw [PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι _ _

/-- The inverse pointwise comparison also preserves the specified inclusions. -/
@[reassoc (attr := simp)] theorem FiniteMatrix.kernelObjIso_inv_ι
    {A : CommRingCat.{u}} (p : FiniteMatrix A) (B : Under A) :
    (p.kernelObjIso B).inv ≫ p.kernelι.app B =
      kernel.ι ((ModuleCat.extendScalars B.hom.hom).map p.moduleMap) := by
  exact (p.kernelObjIso B).inv_comp_eq.mpr (p.kernelObjIso_hom_ι B).symm

/-- Every matrix kernel has its specified finite-free presentation. -/
theorem FiniteMatrix.kernelFunctor_linearlyAdequate {A : CommRingCat.{u}}
    (p : FiniteMatrix A) : TensorLinearlyAdequate p.kernelFunctor :=
  ⟨p.sourceRank, p.targetRank, p.moduleMap, ⟨Iso.refl _⟩⟩

/-- Every matrix kernel also has its specified (unrestricted) module presentation. -/
theorem FiniteMatrix.kernelFunctor_adequate {A : CommRingCat.{u}}
    (p : FiniteMatrix A) : TensorAdequate p.kernelFunctor :=
  ⟨ModuleCat.of A (Fin p.sourceRank → A),
    ModuleCat.of A (Fin p.targetRank → A), p.moduleMap, ⟨Iso.refl _⟩⟩

/-- The explicit finite matrices cover every linearly adequate functor, up to
isomorphism. The isomorphism remains a proposition, not a chosen object. -/
theorem exists_finiteMatrix_kernel {A : CommRingCat.{u}}
    {F : bundled.{u, u} A} (hF : TensorLinearlyAdequate F) :
    ∃ p : FiniteMatrix A, Nonempty (F ≅ p.kernelFunctor) := by
  rcases hF with ⟨n, m, f, ⟨e⟩⟩
  let p : FiniteMatrix A := ⟨n, m, LinearMap.toMatrix' f.hom⟩
  have hp : p.moduleMap = f := by
    apply ModuleCat.hom_ext
    exact Matrix.toLin'_toMatrix' f.hom
  refine ⟨p, ?_⟩
  change Nonempty (F ≅ kernel ((tensorExtensionFunctor A).map p.moduleMap))
  rw [hp]
  exact ⟨e⟩


variable {A : CommRingCat.{u}}

namespace FiniteMatrix

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (p : FiniteMatrix A)

/-- The matrix acting on coordinate vectors over an `A`-algebra. -/
def matrixMap (B : Under A) : (Fin p.sourceRank → B) →ₗ[B] (Fin p.targetRank → B) :=
  LinearMap.pi fun i ↦ ∑ j, (algebraMap A B (p.entries i j)) • LinearMap.proj j

@[simp] theorem matrixMap_apply (B : Under A) (x : Fin p.sourceRank → B)
    (i : Fin p.targetRank) :
    p.matrixMap B x i = ∑ j, algebraMap A B (p.entries i j) * x j := by
  simp [matrixMap, Algebra.smul_def]

/-- The module of solutions of the matrix equations. -/
def solutionModule (B : Under A) : Submodule B (Fin p.sourceRank → B) :=
  LinearMap.ker (p.matrixMap B)

theorem mem_solutionModule (B : Under A) (x : Fin p.sourceRank → B) :
    x ∈ p.solutionModule B ↔
      ∀ i, ∑ j, algebraMap A B (p.entries i j) * x j = 0 := by
  simp [solutionModule, LinearMap.mem_ker, funext_iff]

theorem map_solution {B C : Under A} (f : B ⟶ C) (x : p.solutionModule B) :
    (fun j ↦ f.right (x.val j)) ∈ p.solutionModule C := by
  rw [mem_solutionModule]
  intro i
  have h := congrArg f.right ((p.mem_solutionModule B x.val).mp x.property i)
  simpa only [map_sum, map_mul, map_zero, ← CommRingCat.toAlgHom_apply,
    AlgHom.commutes] using h

/-- The matrix kernel as a module-valued functor, with coordinatewise transition maps. -/
def solutionFunctor : ModuleValuedFunctor.bundled.{u, u} A where
  obj B := ModuleCat.of B (p.solutionModule B)
  map f := ModuleCat.semilinearMapAddEquiv f.right.hom _ _
    { toFun := fun x ↦ ⟨fun j ↦ f.right (x.val j), p.map_solution f x⟩
      map_add' := by intros; apply Subtype.ext; funext j; exact map_add _ _ _
      map_smul' := by intros; apply Subtype.ext; funext j; exact map_mul _ _ _ }
  map_id B x := by apply Subtype.ext; rfl
  map_comp f g x := by apply Subtype.ext; rfl

/-- Evaluation of the explicit kernel is the usual linear algebra kernel. -/
def solutionObjIso (B : Under A) :
    p.solutionFunctor.obj B ≅ ModuleCat.of B (LinearMap.ker (p.matrixMap B)) :=
  Iso.refl _

/-- Extension of the specified matrix map is the same matrix in scalar-extended
coordinates. -/
theorem tensor_matrixMap_coordinates (B : Under A)
    (x : ((tensorExtensionFunctor A).obj (ModuleCat.of A (Fin p.sourceRank → A))).obj B) :
    tensorExtensionFreeEquiv A p.targetRank B
        (((ModuleCat.extendScalars B.hom.hom).map p.moduleMap) x) =
      p.matrixMap B (tensorExtensionFreeEquiv A p.sourceRank B x) := by
  change B.right ⊗[A] (Fin p.sourceRank → A) at x
  change TensorProduct.piScalarRight A B B (Fin p.targetRank)
      (TensorProduct.map LinearMap.id p.moduleMap.hom x) =
    p.matrixMap B (TensorProduct.piScalarRight A B B (Fin p.sourceRank) x)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b a =>
    change tensorExtensionFreeEquiv A p.targetRank B
        (b ⊗ₜ[A] (p.moduleMap a : Fin p.targetRank → A)) =
      p.matrixMap B (tensorExtensionFreeEquiv A p.sourceRank B (b ⊗ₜ[A] a))
    rw [tensorExtensionFreeEquiv_tmul, tensorExtensionFreeEquiv_tmul]
    funext i
    rw [moduleMap_apply]
    simp [matrixMap_apply, Algebra.smul_def, map_sum, map_mul,
      Finset.sum_mul, mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Restrict the finite-free coordinate equivalence to the actual kernel of the
scalar-extended matrix. The inverse uses the explicit inverse coordinate map. -/
def scalarKernelCoordinates (B : Under A) :
    LinearMap.ker ((ModuleCat.extendScalars B.hom.hom).map p.moduleMap).hom ≃ₗ[B]
      p.solutionModule B where
  toFun x := ⟨tensorExtensionFreeEquiv A p.sourceRank B x.val, by
    rw [solutionModule, LinearMap.mem_ker, ← tensor_matrixMap_coordinates]
    rw [x.property, map_zero]⟩
  invFun y := ⟨(tensorExtensionFreeEquiv A p.sourceRank B).symm y.val, by
    apply (tensorExtensionFreeEquiv A p.targetRank B).injective
    rw [tensor_matrixMap_coordinates, LinearEquiv.apply_symm_apply, map_zero]
    exact y.property⟩
  left_inv x := by apply Subtype.ext; exact LinearEquiv.symm_apply_apply _ x.val
  right_inv y := by apply Subtype.ext; exact LinearEquiv.apply_symm_apply _ y.val
  map_add' x y := by apply Subtype.ext; exact map_add _ _ _
  map_smul' b x := by apply Subtype.ext; exact map_smul _ _ _

/-- The original categorical kernel, evaluated and then expressed in coordinates.
Both inverse maps come from proved kernel universal properties and finite sums. -/
def kernelSolutionEquiv (B : Under A) : p.kernelFunctor.obj B ≃ₗ[B] p.solutionModule B :=
  ((p.kernelObjIso B ≪≫
    ModuleCat.kernelIsoKer ((ModuleCat.extendScalars B.hom.hom).map p.moduleMap)).toLinearEquiv).trans
      (p.scalarKernelCoordinates B)

/-- The coordinate map is anchored to the original specified kernel inclusion. -/
theorem kernelSolutionEquiv_apply (B : Under A) (x : p.kernelFunctor.obj B) :
    (p.kernelSolutionEquiv B x).val =
      tensorExtensionFreeEquiv A p.sourceRank B (p.kernelι.app B x) := by
  change tensorExtensionFreeEquiv A p.sourceRank B
      (((ModuleCat.kernelIsoKer ((ModuleCat.extendScalars B.hom.hom).map p.moduleMap)).hom
        ((p.kernelObjIso B).hom x)).val) = _
  apply congrArg (tensorExtensionFreeEquiv A p.sourceRank B)
  exact (ConcreteCategory.congr_hom
    (ModuleCat.kernelIsoKer_hom_ker_subtype
      ((ModuleCat.extendScalars B.hom.hom).map p.moduleMap))
    ((p.kernelObjIso B).hom x)).trans
      (ConcreteCategory.congr_hom (p.kernelObjIso_hom_ι B) x)

/-- The comparison with coordinate solutions commutes with every algebra map. -/
theorem kernelSolutionEquiv_naturality {B C : Under A} (f : B ⟶ C)
    (x : p.kernelFunctor.obj B) :
    p.kernelSolutionEquiv C (p.kernelFunctor.map f x) =
      p.solutionFunctor.map f (p.kernelSolutionEquiv B x) := by
  apply Subtype.ext
  rw [kernelSolutionEquiv_apply]
  change _ = fun j ↦ f.right ((p.kernelSolutionEquiv B x).val j)
  rw [kernelSolutionEquiv_apply, ← p.kernelι.naturality f x]
  exact tensorExtensionFreeEquiv_naturality A p.sourceRank f (p.kernelι.app B x)

/-- The original matrix kernel and its solution model, with specified maps in
both directions. No isomorphism or preimage is selected from a proposition. -/
def kernelSolutionIso : p.kernelFunctor ≅ p.solutionFunctor where
  hom :=
    { app := fun B ↦ ModuleCat.ofHom (p.kernelSolutionEquiv B).toLinearMap
      naturality := fun f x ↦ (p.kernelSolutionEquiv_naturality f x).symm }
  inv :=
    { app := fun B ↦ ModuleCat.ofHom (p.kernelSolutionEquiv B).symm.toLinearMap
      naturality := by
        intro B C f x
        change p.kernelFunctor.map f ((p.kernelSolutionEquiv B).symm x) =
          (p.kernelSolutionEquiv C).symm (p.solutionFunctor.map f x)
        apply (p.kernelSolutionEquiv C).injective
        rw [kernelSolutionEquiv_naturality, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply] }
  hom_inv_id := by
    apply ModuleValuedFunctor.hom_ext
    intro B
    ext x
    exact (p.kernelSolutionEquiv B).symm_apply_apply x
  inv_hom_id := by
    apply ModuleValuedFunctor.hom_ext
    intro B
    ext x
    exact (p.kernelSolutionEquiv B).apply_symm_apply x

/-- The polynomial expressing one row of the matrix equation. -/
def relation (i : Fin p.targetRank) : MvPolynomial (Fin p.sourceRank) A :=
  ∑ j, MvPolynomial.C (p.entries i j) * MvPolynomial.X j

/-- The ideal generated by the homogeneous linear relations. -/
def relationIdeal : Ideal (MvPolynomial (Fin p.sourceRank) A) :=
  Ideal.span (Set.range p.relation)

/-- The universal solution algebra `A[X_j]/(∑ pᵢⱼ X_j)`, in the base universe. -/
abbrev SolutionAlgebra := MvPolynomial (Fin p.sourceRank) A ⧸ p.relationIdeal

/-- The universal solution algebra as an object of the algebra category. -/
def solutionAlgebra : Under A := CommRingCat.mkUnder A p.SolutionAlgebra

/-- The residue classes of the variables satisfy the matrix equations. -/
theorem universalSolution_mem :
    (fun j ↦ Ideal.Quotient.mk p.relationIdeal (MvPolynomial.X j)) ∈
      p.solutionModule p.solutionAlgebra := by
  rw [mem_solutionModule]
  intro i
  have h : Ideal.Quotient.mk p.relationIdeal (p.relation i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  change (∑ j, Ideal.Quotient.mk p.relationIdeal (MvPolynomial.C (p.entries i j)) *
    Ideal.Quotient.mk p.relationIdeal (MvPolynomial.X j)) = (0 : p.SolutionAlgebra)
  simpa only [relation, map_sum, map_mul] using h

/-- The universal vector of solutions. -/
def universalSolution : p.solutionFunctor.obj p.solutionAlgebra :=
  ⟨fun j ↦ Ideal.Quotient.mk p.relationIdeal (MvPolynomial.X j),
    p.universalSolution_mem⟩

/-- Evaluation at a solution annihilates the ideal of the required relations. -/
theorem relationIdeal_le_eval_ker (B : Under A) (x : p.solutionFunctor.obj B) :
    ∀ a ∈ p.relationIdeal, MvPolynomial.aeval x.val a = 0 := by
  have hle : p.relationIdeal ≤ RingHom.ker (MvPolynomial.aeval x.val).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change MvPolynomial.aeval x.val (p.relation i) = 0
    simpa [relation] using (p.mem_solutionModule B x.val).mp x.property i
  exact fun _ ha ↦ hle ha

/-- The classifying algebra map is polynomial evaluation, descended to the quotient. -/
def classify (B : Under A) (x : p.solutionFunctor.obj B) : p.solutionAlgebra ⟶ B :=
  Under.homMk (CommRingCat.ofHom
    (Ideal.Quotient.liftₐ p.relationIdeal (MvPolynomial.aeval x.val)
      (p.relationIdeal_le_eval_ker B x)).toRingHom) (by
        ext a
        exact (Ideal.Quotient.liftₐ p.relationIdeal (MvPolynomial.aeval x.val)
          (p.relationIdeal_le_eval_ker B x)).commutes a)

@[simp] theorem classify_variable (B : Under A) (x : p.solutionFunctor.obj B)
    (j : Fin p.sourceRank) :
    (p.classify B x).right (Ideal.Quotient.mk p.relationIdeal (MvPolynomial.X j)) =
      x.val j := by
  change Ideal.Quotient.lift p.relationIdeal (MvPolynomial.aeval x.val).toRingHom _
    (Ideal.Quotient.mk p.relationIdeal (MvPolynomial.X j)) = x.val j
  rw [Ideal.Quotient.lift_mk]
  exact MvPolynomial.aeval_X x.val j

/-- Pull the universal vector along an algebra map. -/
def solutionOfHom {B : Under A} (f : p.solutionAlgebra ⟶ B) :
    p.solutionFunctor.obj B := p.solutionFunctor.map f p.universalSolution

@[simp] theorem solutionOfHom_classify (B : Under A) (x : p.solutionFunctor.obj B) :
    p.solutionOfHom (p.classify B x) = x := by
  apply Subtype.ext
  funext j
  exact p.classify_variable B x j

/-- Maps out of the solution algebra are determined by the images of its variables. -/
theorem solutionAlgebra_hom_ext {B : Under A} (f g : p.solutionAlgebra ⟶ B)
    (h : ∀ j, f.right (Ideal.Quotient.mk p.relationIdeal (MvPolynomial.X j)) =
      g.right (Ideal.Quotient.mk p.relationIdeal (MvPolynomial.X j))) : f = g := by
  have hRing : f.right.hom = g.right.hom := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      exact ((CommRingCat.toAlgHom f).commutes a).trans
        ((CommRingCat.toAlgHom g).commutes a).symm
    · exact h
  apply CommRingCat.mkUnder_ext
  intro x
  exact DFunLike.congr_fun hRing x

@[simp] theorem classify_solutionOfHom {B : Under A} (f : p.solutionAlgebra ⟶ B) :
    p.classify B (p.solutionOfHom f) = f := by
  apply p.solutionAlgebra_hom_ext
  intro j
  exact p.classify_variable B (p.solutionOfHom f) j

/-- The representing equivalence, with explicit maps in both directions. -/
def solutionEquiv (B : Under A) :
    (p.solutionAlgebra ⟶ B) ≃ p.solutionFunctor.obj B where
  toFun := p.solutionOfHom
  invFun := p.classify B
  left_inv := p.classify_solutionOfHom
  right_inv := p.solutionOfHom_classify B

theorem solutionOfHom_naturality {B C : Under A}
    (f : p.solutionAlgebra ⟶ B) (g : B ⟶ C) :
    p.solutionOfHom (f ≫ g) = p.solutionFunctor.map g (p.solutionOfHom f) :=
  p.solutionFunctor.map_comp f g p.universalSolution

theorem classify_naturality {B C : Under A} (f : B ⟶ C)
    (x : p.solutionFunctor.obj B) :
    p.classify C (p.solutionFunctor.map f x) = p.classify B x ≫ f := by
  apply p.solutionAlgebra_hom_ext
  intro j
  simp only [CommRingCat.comp_apply, Under.comp_right, classify_variable]
  rfl

@[simp] theorem classify_universalSolution :
    p.classify p.solutionAlgebra p.universalSolution = 𝟙 _ := by
  apply p.solutionAlgebra_hom_ext
  intro j
  exact p.classify_variable p.solutionAlgebra p.universalSolution j

variable (F : ModuleValuedFunctor.bundled.{u, u} A)

/-- The transition function with its codomain explicitly the original target
module, rather than a restriction-of-scalars wrapper. -/
def transition {B C : Under A} (f : B ⟶ C) : F.obj B → F.obj C :=
  fun x ↦ F.map f x

/-- The two conditions on a universal value: its evaluations preserve addition and
scalar multiplication over every algebra. These are properties, so the subtype of
`F(solutionAlgebra)` remains in `Type u`, despite quantifying over all algebras. -/
def Compatible (t : F.obj p.solutionAlgebra) : Prop :=
  (∀ (B : Under A) (x y : p.solutionFunctor.obj B),
    transition F (p.classify B (x + y)) t =
      transition F (p.classify B x) t + transition F (p.classify B y) t) ∧
  (∀ (B : Under A) (b : B) (x : p.solutionFunctor.obj B),
    transition F (p.classify B (b • x)) t =
      b • transition F (p.classify B x) t)

/-- A genuinely small parameter type for morphisms from a matrix kernel. -/
def HomCode : Type u := {t : F.obj p.solutionAlgebra // p.Compatible F t}

/-- Naturality determines a morphism by its universal value. -/
theorem hom_apply_universal (φ : p.solutionFunctor ⟶ F) (B : Under A)
    (x : p.solutionFunctor.obj B) :
    transition F (p.classify B x) (φ.app p.solutionAlgebra p.universalSolution) =
      φ.app B x := by
  change F.map (p.classify B x) (φ.app p.solutionAlgebra p.universalSolution) = _
  rw [φ.naturality]
  change φ.app B (p.solutionOfHom (p.classify B x)) = _
  rw [solutionOfHom_classify]

theorem hom_universal_compatible (φ : p.solutionFunctor ⟶ F) :
    p.Compatible F (φ.app p.solutionAlgebra p.universalSolution) := by
  constructor
  · intro B x y
    rw [hom_apply_universal, hom_apply_universal, hom_apply_universal]
    exact (φ.app B).hom.map_add x y
  · intro B b x
    rw [hom_apply_universal, hom_apply_universal]
    exact (φ.app B).hom.map_smul b x

/-- Encoding is evaluation at the specified universal solution. -/
def encodeSolution (φ : p.solutionFunctor ⟶ F) : p.HomCode F :=
  ⟨φ.app p.solutionAlgebra p.universalSolution, p.hom_universal_compatible F φ⟩

/-- Decoding evaluates the given universal value at each solution. -/
def decodeSolution (t : p.HomCode F) : p.solutionFunctor ⟶ F where
  app B := ModuleCat.ofHom
    { toFun := fun x ↦ transition F (p.classify B x) t.val
      map_add' := t.property.1 B
      map_smul' := t.property.2 B }
  naturality f x := by
    change F.map f (F.map (p.classify _ x) t.val) =
      F.map (p.classify _ (p.solutionFunctor.map f x)) t.val
    rw [classify_naturality, F.map_comp]

@[simp] theorem decodeSolution_encodeSolution (φ : p.solutionFunctor ⟶ F) :
    p.decodeSolution F (p.encodeSolution F φ) = φ := by
  apply ModuleValuedFunctor.hom_ext
  intro B
  ext x
  exact p.hom_apply_universal F φ B x

@[simp] theorem encodeSolution_decodeSolution (t : p.HomCode F) :
    p.encodeSolution F (p.decodeSolution F t) = t := by
  apply Subtype.ext
  change F.map (p.classify p.solutionAlgebra p.universalSolution) t.val = t.val
  rw [classify_universalSolution, F.map_id]

/-- The small encoding uses neither a smallness assumption nor any chosen preimage. -/
def solutionHomCodeEquiv : (p.solutionFunctor ⟶ F) ≃ p.HomCode F where
  toFun := p.encodeSolution F
  invFun := p.decodeSolution F
  left_inv := p.decodeSolution_encodeSolution F
  right_inv := p.encodeSolution_decodeSolution F

/-- Smallness follows from the explicit injection into the small code type. -/
theorem solutionHom_small : Small.{u} (p.solutionFunctor ⟶ F) :=
  small_of_injective (p.solutionHomCodeEquiv F).injective

/-- The representing equivalence for the original tensor-defined matrix kernel. -/
def kernelRepresentableEquiv (B : Under A) :
    (p.solutionAlgebra ⟶ B) ≃ p.kernelFunctor.obj B :=
  (p.solutionEquiv B).trans (p.kernelSolutionEquiv B).symm.toEquiv

theorem kernelRepresentableEquiv_naturality {B C : Under A}
    (f : p.solutionAlgebra ⟶ B) (g : B ⟶ C) :
    p.kernelRepresentableEquiv C (f ≫ g) =
      p.kernelFunctor.map g (p.kernelRepresentableEquiv B f) := by
  apply (p.kernelSolutionEquiv C).injective
  change p.kernelSolutionEquiv C ((p.kernelSolutionEquiv C).symm _) = _
  rw [LinearEquiv.apply_symm_apply, kernelSolutionEquiv_naturality]
  change p.solutionOfHom (f ≫ g) =
    p.solutionFunctor.map g (p.kernelSolutionEquiv B ((p.kernelSolutionEquiv B).symm _))
  rw [LinearEquiv.apply_symm_apply, solutionOfHom_naturality]
  rfl

/-- The universal element in the original categorical kernel. -/
def kernelUniversalSolution : p.kernelFunctor.obj p.solutionAlgebra :=
  (p.kernelSolutionEquiv p.solutionAlgebra).symm p.universalSolution

/-- Encoding for the original kernel is evaluation at its specified universal element. -/
def encode (φ : p.kernelFunctor ⟶ F) : p.HomCode F :=
  p.encodeSolution F (p.kernelSolutionIso.inv ≫ φ)

/-- Decoding for the original kernel uses the explicitly constructed coordinate map. -/
def decode (t : p.HomCode F) : p.kernelFunctor ⟶ F :=
  p.kernelSolutionIso.hom ≫ p.decodeSolution F t

@[simp] theorem encode_val (φ : p.kernelFunctor ⟶ F) :
    (p.encode F φ).val = φ.app p.solutionAlgebra p.kernelUniversalSolution := rfl

@[simp] theorem decode_encode (φ : p.kernelFunctor ⟶ F) :
    p.decode F (p.encode F φ) = φ := by
  simp only [decode, encode, decodeSolution_encodeSolution]
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

@[simp] theorem encode_decode (t : p.HomCode F) :
    p.encode F (p.decode F t) = t := by
  simp only [encode, decode, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    encodeSolution_decodeSolution]

/-- The explicit small parameter encoding for the original matrix kernel. -/
def homCodeEquiv : (p.kernelFunctor ⟶ F) ≃ p.HomCode F where
  toFun := p.encode F
  invFun := p.decode F
  left_inv := p.decode_encode F
  right_inv := p.encode_decode F

/-- No smallness assumption on natural transformations is needed. -/
theorem hom_small : Small.{u} (p.kernelFunctor ⟶ F) :=
  small_of_injective (p.homCodeEquiv F).injective

end

end FiniteMatrix

/-! ### The small category of all matrix generators and triangles

The object `⟨p,t⟩` records a finite matrix and an encoded value of a map from
its kernel to `F`. A morphism records the map of kernels itself together with
the commuting triangle over `F`. In particular, no representative of an
isomorphism class and no preimage under an existence theorem is selected.
-/

structure GeneratorObject {A : CommRingCat.{u}}
    (F : ModuleValuedFunctor.bundled.{u, u} A) where
  matrix : FiniteMatrix A
  code : matrix.HomCode F

namespace GeneratorObject

variable {A : CommRingCat.{u}} {F : ModuleValuedFunctor.bundled.{u, u} A}

noncomputable def arrow (X : GeneratorObject F) : X.matrix.kernelFunctor ⟶ F :=
  X.matrix.decode F X.code

end GeneratorObject

structure GeneratorHom {A : CommRingCat.{u}}
    {F : ModuleValuedFunctor.bundled.{u, u} A}
    (X Y : GeneratorObject F) where
  map : X.matrix.kernelFunctor ⟶ Y.matrix.kernelFunctor
  triangle : map ≫ Y.arrow = X.arrow

namespace GeneratorHom

@[ext]
theorem ext {A : CommRingCat.{u}}
    {F : ModuleValuedFunctor.bundled.{u, u} A}
    {X Y : GeneratorObject F} (f g : GeneratorHom X Y)
    (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

end GeneratorHom

namespace GeneratorIndex

variable {A : CommRingCat.{u}} (F : ModuleValuedFunctor.bundled.{u, u} A)

abbrev Obj := GeneratorObject F

abbrev Hom (X Y : Obj F) := GeneratorHom X Y

instance smallObj : Small.{u} (Obj F) := small_self _

noncomputable instance : Category (Obj F) where
  Hom := fun X Y => GeneratorHom X Y
  id X :=
    { map := 𝟙 _
      triangle := by simp [GeneratorObject.arrow] }
  comp f g :=
    { map := f.map ≫ g.map
      triangle := by
        rw [Category.assoc, g.triangle, f.triangle] }
  id_comp f := by
    apply GeneratorHom.ext
    exact Category.id_comp _
  comp_id f := by
    apply GeneratorHom.ext
    exact Category.comp_id _
  assoc f g h := by
    apply GeneratorHom.ext
    exact Category.assoc _ _ _

@[ext]
theorem hom_ext {X Y : Obj F} (f g : X ⟶ Y) (h : f.map = g.map) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The original triangle category is locally small in the module-value universe.
The map component injects into the already constructed matrix Hom code. -/
instance smallHom (X Y : Obj F) : Small.{u} (X ⟶ Y) := by
  letI := X.matrix.hom_small Y.matrix.kernelFunctor
  exact small_of_injective (f := fun f : X ⟶ Y ↦ f.map)
    (fun f g h ↦ hom_ext F f g h)

/- The forgetful functor remembers precisely the commuting triangle in the
   usual costructured-arrow category over `F`. -/
noncomputable def toOver : (Obj F) ⥤ CostructuredArrow (𝟭 (ModuleValuedFunctor.bundled.{u, u} A)) F where
  obj X := CostructuredArrow.mk X.arrow
  map f := CostructuredArrow.homMk f.map f.triangle
  map_id X := by rfl
  map_comp f g := by rfl

theorem toOver_map_hom {X Y : Obj F} (f : X ⟶ Y) :
    (toOver F).map f = CostructuredArrow.homMk f.map f.triangle := rfl

/- The generator diagram keeps the actual kernel map carried by each triangle. -/
noncomputable def diagram : (Obj F) ⥤ ModuleValuedFunctor.bundled.{u, u} A where
  obj X := X.matrix.kernelFunctor
  map f := f.map
  map_id X := rfl
  map_comp f g := rfl

/- The canonical cocone into `F`; its naturality field is exactly the triangle
   carried by a morphism of `GeneratorIndex`. -/
noncomputable def cocone : Cocone (diagram F) where
  pt := F
  ι :=
    { app := fun X => X.arrow
      naturality := by
        intro X Y f
        exact f.triangle }

end GeneratorIndex

end ModuleValuedFunctor

namespace ModuleValuedFunctor.TensorAdequate

variable {A : CommRingCat.{u}}

/-- The specified coproduct of all finite-matrix generators over `F`. -/
noncomputable def generatorCoproduct (F : ModuleValuedFunctor.bundled.{u, u} A) :
    ModuleValuedFunctor.bundled.{u, u} A :=
  ∐ fun X : GeneratorObject F ↦ X.matrix.kernelFunctor

/-- The canonical map from the generator coproduct, without any chosen cover. -/
noncomputable def generatorCoproductMap (F : ModuleValuedFunctor.bundled.{u, u} A) :
    generatorCoproduct F ⟶ F := Sigma.desc (fun X ↦ X.arrow)

@[reassoc (attr := simp)] theorem generatorCoproduct_ι_map
    (F : ModuleValuedFunctor.bundled.{u, u} A) (X : GeneratorObject F) :
    Sigma.ι (fun Y : GeneratorObject F ↦ Y.matrix.kernelFunctor) X ≫
      generatorCoproductMap F = X.arrow := Sigma.ι_desc _ X

/-- The finite-matrix lifting statement in Stacks, Tag 06UX: every value of an
adequate functor is hit by one of the specified finite-matrix generators. -/
theorem exists_generator_preimage
    {F : ModuleValuedFunctor.bundled.{u, u} A} (hF : TensorAdequate F)
    (B : Under A) (x : F.obj B) :
    ∃ (X : GeneratorObject F) (y : X.matrix.kernelFunctor.obj B),
      X.arrow.app B y = x := sorry

/-- Every adequate module-valued functor is the objectwise-surjective image of a
coproduct of linearly adequate module-valued functors. -/
theorem exists_surjective_from_coproduct
    {F : ModuleValuedFunctor.bundled.{u, u} A}
    (hF : ModuleValuedFunctor.TensorAdequate F) :
    ∃ (ι : Type u) (G : ι → ModuleValuedFunctor.bundled.{u, u} A)
      (L : ModuleValuedFunctor.bundled.{u, u} A) (ιG : ∀ i, G i ⟶ L)
      (_ : IsColimit (Cofan.mk L ιG)) (π : L ⟶ F),
      (∀ i, ModuleValuedFunctor.TensorLinearlyAdequate (G i)) ∧
        ∀ B, Function.Surjective (π.app B) := by
  refine ⟨GeneratorObject F, (fun X ↦ X.matrix.kernelFunctor),
    generatorCoproduct F, Sigma.ι _, coproductIsCoproduct _,
    generatorCoproductMap F, (fun X ↦ X.matrix.kernelFunctor_linearlyAdequate), ?_⟩
  intro B x
  obtain ⟨X, y, hy⟩ := exists_generator_preimage hF B x
  refine ⟨(Sigma.ι (fun Y : GeneratorObject F ↦ Y.matrix.kernelFunctor) X).app B y, ?_⟩
  change ((Sigma.ι (fun Y : GeneratorObject F ↦ Y.matrix.kernelFunctor) X ≫
    generatorCoproductMap F).app B) y = x
  rw [generatorCoproduct_ι_map]
  exact hy

end ModuleValuedFunctor.TensorAdequate
