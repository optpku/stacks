module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Graded.Pullback

/-! # Graded modules and local finite homogeneous generation on algebraic spaces -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.Modules.PullbackTilde
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open SheafOfModules
open scoped BigOperators DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}}

namespace PullbackTilde.OXGradedAlgebra

open scoped TensorProduct
open CategoryTheory.MonoidalCategory

variable {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules}

/-- The original commutative ring of sections, with its original ring operations. -/
local instance sectionCommRing (U : (smallEtaleSite X)ᵒᵖ) :
    CommRing ((structureSheaf X).obj.obj U) :=
  inferInstanceAs (CommRing Γ(U.unop.left.left, ⊤))

/-- The sectionwise tensor product of the homogeneous pieces, using the original
commutative structure presheaf of the small étale site. -/
abbrev tensorPresheaf (𝓑 : ℤ → X.Modules) (n m : ℤ) :=
  PresheafOfModules.Monoidal.tensorObj
    (R := (smallEtaleToScheme X).op ⋙ Scheme.Γ) (𝓑 n).val (𝓑 m).val

/-- The canonical map from the tensor of local homogeneous sections to their product.
Its data is the tensor lift of the specified bilinear multiplication. -/
def tensorMulLocal (alg : OXGradedAlgebra 𝓑) (n m : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) :
    (tensorPresheaf 𝓑 n m).obj U ⟶ (𝓑 (n + m)).val.obj U :=
  ModuleCat.MonoidalCategory.tensorLift (alg.mul U n m)
    (alg.mul_add U n m) (alg.smul_mul U n m)
    (alg.add_mul U n m) (alg.mul_smul U n m)

/-- The tensor lift computes to the original multiplication on pure tensors. -/
@[simp]
theorem tensorMulLocal_tmul (alg : OXGradedAlgebra 𝓑) (n m : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U) :
    alg.tensorMulLocal n m U (a ⊗ₜ[((smallEtaleToScheme X).op ⋙ Scheme.Γ).obj U] b) =
      alg.mul U n m a b := rfl

/-- A map out of a homogeneous tensor is determined by its multiplication formula. -/
theorem tensorMulLocal_unique (alg : OXGradedAlgebra 𝓑) (n m : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ)
    (φ : (tensorPresheaf 𝓑 n m).obj U ⟶ (𝓑 (n + m)).val.obj U)
    (hφ : ∀ (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U),
      φ (a ⊗ₜ[((smallEtaleToScheme X).op ⋙ Scheme.Γ).obj U] b) = alg.mul U n m a b) :
    φ = alg.tensorMulLocal n m U :=
  ModuleCat.MonoidalCategory.tensor_ext hφ

/-- Multiplication of homogeneous tensors commutes with every restriction.
This is an equality of maps, hence applies to arbitrary tensors. -/
theorem tensorMulLocal_naturality (alg : OXGradedAlgebra 𝓑) (n m : ℤ)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) :
    (tensorPresheaf 𝓑 n m).map i ≫
        (ModuleCat.restrictScalars ((structureSheaf X).obj.map i).hom).map
          (alg.tensorMulLocal n m V) =
      alg.tensorMulLocal n m U ≫ (𝓑 (n + m)).val.map i := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  exact (alg.map_mul i n m a b).symm

/-- The canonical multiplication morphism on the source tensor presheaf. -/
def tensorMulPresheaf (alg : OXGradedAlgebra 𝓑) (n m : ℤ) :
    tensorPresheaf 𝓑 n m ⟶ (𝓑 (n + m)).val where
  app U := alg.tensorMulLocal n m U
  naturality {U V} i := alg.tensorMulLocal_naturality n m i

/-- The sheaf tensor product, presented as sheafification of the sectionwise tensor.
No degreewise presentation isomorphism is used in this construction. -/
abbrev tensorSource (𝓑 : ℤ → X.Modules) (n m : ℤ) : X.Modules :=
  (PresheafOfModules.sheafification.{u} (𝟙 (structureSheaf X).obj)).obj
    (tensorPresheaf 𝓑 n m)

/-- Multiplication descends canonically to the sheaf tensor by the actual
module-sheafification adjunction. -/
def tensorMul (alg : OXGradedAlgebra 𝓑) (n m : ℤ) :
    tensorSource 𝓑 n m ⟶ 𝓑 (n + m) :=
  ((PresheafOfModules.sheafificationAdjunction.{u} (𝟙 (structureSheaf X).obj)).homEquiv
    (tensorPresheaf 𝓑 n m) (𝓑 (n + m))).symm (alg.tensorMulPresheaf n m)

/-- The descended morphism is characterized by its source presheaf multiplication. -/
theorem tensorMul_fac (alg : OXGradedAlgebra 𝓑) (n m : ℤ) :
    (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 (structureSheaf X).obj)).homEquiv
      (tensorPresheaf 𝓑 n m) (𝓑 (n + m)) (alg.tensorMul n m) =
        alg.tensorMulPresheaf n m :=
  Equiv.apply_symm_apply _ _

/-- The canonical map from the tensor presheaf into the sheaf tensor. -/
def tensorToSheaf (𝓑 : ℤ → X.Modules) (n m : ℤ) :
    tensorPresheaf 𝓑 n m ⟶ (tensorSource 𝓑 n m).val :=
  (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 (structureSheaf X).obj)).unit.app
    (tensorPresheaf 𝓑 n m)

/-- The sheaf tensor multiplication has the original local product on generators. -/
@[simp]
theorem tensorMul_tmul (alg : OXGradedAlgebra 𝓑) (n m : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U) :
    (alg.tensorMul n m).val.app U
      ((tensorToSheaf 𝓑 n m).app U (a ⊗ₜ[((smallEtaleToScheme X).op ⋙ Scheme.Γ).obj U] b)) =
        alg.mul U n m a b := by
  exact congrArg (fun φ ↦ φ.app U (a ⊗ₜ[((smallEtaleToScheme X).op ⋙ Scheme.Γ).obj U] b))
    (alg.tensorMul_fac n m)

/-- Associativity of tensor multiplication on the generating local sections.
Together with tensor extensionality, this is the associativity law for the tensor maps. -/
theorem tensorMulLocal_assoc (alg : OXGradedAlgebra 𝓑) (i j k : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (𝓑 i).val.obj U)
    (b : (𝓑 j).val.obj U) (c : (𝓑 k).val.obj U) :
    HEq (alg.tensorMulLocal (i + j) k U
      (alg.tensorMulLocal i j U (a ⊗ₜ[((smallEtaleToScheme X).op ⋙ Scheme.Γ).obj U] b) ⊗ₜ[_] c))
      (alg.tensorMulLocal i (j + k) U
        (a ⊗ₜ[((smallEtaleToScheme X).op ⋙ Scheme.Γ).obj U] alg.tensorMulLocal j k U (b ⊗ₜ[_] c))) :=
  alg.mul_assoc U i j k a b c

/-- Commutativity of tensor multiplication, with the canonical change of degree. -/
theorem tensorMulLocal_comm (alg : OXGradedAlgebra 𝓑) (i j : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (𝓑 i).val.obj U) (b : (𝓑 j).val.obj U) :
    HEq (alg.tensorMulLocal i j U (a ⊗ₜ[((smallEtaleToScheme X).op ⋙ Scheme.Γ).obj U] b))
      (alg.tensorMulLocal j i U (b ⊗ₜ[((smallEtaleToScheme X).op ⋙ Scheme.Γ).obj U] a)) :=
  alg.mul_comm U i j a b

/-- Left unit law for the tensor multiplication. -/
theorem tensorMulLocal_one_mul (alg : OXGradedAlgebra 𝓑) (n : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (𝓑 n).val.obj U) :
    HEq (alg.tensorMulLocal 0 n U (alg.one U ⊗ₜ[((smallEtaleToScheme X).op ⋙ Scheme.Γ).obj U] a)) a :=
  alg.one_mul U n a

/-- Right unit law for the tensor multiplication. -/
theorem tensorMulLocal_mul_one (alg : OXGradedAlgebra 𝓑) (n : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (𝓑 n).val.obj U) :
    HEq (alg.tensorMulLocal n 0 U (a ⊗ₜ[((smallEtaleToScheme X).op ⋙ Scheme.Γ).obj U] alg.one U)) a :=
  alg.mul_one U n a

private theorem degreeCast_apply {n m : ℤ} (h : n = m)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (𝓑 n).val.obj U) (b : (𝓑 m).val.obj U)
    (hab : HEq a b) :
    (eqToHom (congrArg (fun d ↦ (𝓑 d).val.obj U) h)).hom a = b := by
  cases h
  exact eq_of_heq hab

/-- The local unit morphism sends a scalar to its multiple of the unit section. -/
def tensorUnitLocal (alg : OXGradedAlgebra 𝓑) (U : (smallEtaleSite X)ᵒᵖ) :
    𝟙_ (ModuleCat ((structureSheaf X).obj.obj U)) ⟶ (𝓑 0).val.obj U :=
  ModuleCat.ofHom
    { toFun := fun r ↦ r • alg.one U
      map_add' := fun r s ↦ add_smul r s (alg.one U)
      map_smul' := fun r s ↦ SemigroupAction.mul_smul r s (alg.one U) }

/-- The left unit diagram, as an equality of maps on the entire tensor product. -/
theorem tensorMulLocal_left_unit_diagram (alg : OXGradedAlgebra 𝓑) (n : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) :
    (alg.tensorUnitLocal U ⊗ₘ 𝟙 ((𝓑 n).val.obj U)) ≫
        alg.tensorMulLocal 0 n U ≫
        eqToHom (congrArg (fun d ↦ (𝓑 d).val.obj U) (zero_add n)) =
      (λ_ ((𝓑 n).val.obj U)).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro r a
  change (eqToHom (congrArg (fun d ↦ (𝓑 d).val.obj U) (zero_add n))).hom
    (alg.mul U 0 n (r • alg.one U) a) = r • a
  rw [alg.smul_mul, map_smul]
  rw [degreeCast_apply (zero_add n) U _ _ (alg.one_mul U n a)]

/-- The right unit diagram, as an equality of maps on the entire tensor product. -/
theorem tensorMulLocal_right_unit_diagram (alg : OXGradedAlgebra 𝓑) (n : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) :
    (𝟙 ((𝓑 n).val.obj U) ⊗ₘ alg.tensorUnitLocal U) ≫
        alg.tensorMulLocal n 0 U ≫
        eqToHom (congrArg (fun d ↦ (𝓑 d).val.obj U) (add_zero n)) =
      (ρ_ ((𝓑 n).val.obj U)).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a r
  change (eqToHom (congrArg (fun d ↦ (𝓑 d).val.obj U) (add_zero n))).hom
    (alg.mul U n 0 a (r • alg.one U)) = r • a
  rw [alg.mul_smul, map_smul]
  rw [degreeCast_apply (add_zero n) U _ _ (alg.mul_one U n a)]

/-- The commutativity diagram for the local tensor maps, on all tensors. -/
theorem tensorMulLocal_comm_diagram (alg : OXGradedAlgebra 𝓑) (i j : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) :
    alg.tensorMulLocal i j U ≫
        eqToHom (congrArg (fun d ↦ (𝓑 d).val.obj U) (add_comm i j)) =
      (β_ ((𝓑 i).val.obj U) ((𝓑 j).val.obj U)).hom ≫ alg.tensorMulLocal j i U := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  exact degreeCast_apply (add_comm i j) U _ _ (alg.mul_comm U i j a b)

/-- The associativity diagram for the local tensor maps, on all triple tensors. -/
theorem tensorMulLocal_assoc_diagram (alg : OXGradedAlgebra 𝓑) (i j k : ℤ)
    (U : (smallEtaleSite X)ᵒᵖ) :
    (alg.tensorMulLocal i j U ▷ (𝓑 k).val.obj U) ≫
        alg.tensorMulLocal (i + j) k U ≫
        eqToHom (congrArg (fun d ↦ (𝓑 d).val.obj U) (add_assoc i j k)) =
      (α_ ((𝓑 i).val.obj U) ((𝓑 j).val.obj U) ((𝓑 k).val.obj U)).hom ≫
        ((𝓑 i).val.obj U ◁ alg.tensorMulLocal j k U) ≫
        alg.tensorMulLocal i (j + k) U := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro a b c
  exact degreeCast_apply (add_assoc i j k) U _ _ (alg.mul_assoc U i j k a b c)

/-- The descended multiplication is the unique sheaf morphism with the specified
source-level multiplication formula. -/
theorem tensorMul_unique (alg : OXGradedAlgebra 𝓑) (n m : ℤ)
    (φ : tensorSource 𝓑 n m ⟶ 𝓑 (n + m))
    (hφ : (PresheafOfModules.sheafificationAdjunction.{u}
      (𝟙 (structureSheaf X).obj)).homEquiv _ _ φ = alg.tensorMulPresheaf n m) :
    φ = alg.tensorMul n m := by
  apply ((PresheafOfModules.sheafificationAdjunction.{u}
    (𝟙 (structureSheaf X).obj)).homEquiv _ _).injective
  exact hφ.trans (alg.tensorMul_fac n m).symm

end PullbackTilde.OXGradedAlgebra

/-- A graded module over a degreewise `𝒪_X`-algebra on an algebraic space, given by a
degreewise family of coefficient modules and an `𝒪_X`-linear restriction-compatible action. -/
structure GradedModule {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules}
    (alg : OXGradedAlgebra 𝓑) where
  /-- The degreewise family of coefficient modules. -/
  obj : ℤ → X.Modules
  /-- The local `𝒪_X`-bilinear homogeneous action. -/
  smul : ∀ (n m : ℤ) (U : (smallEtaleSite X)ᵒᵖ),
    (obj n).val.obj U → (𝓑 m).val.obj U → (obj (n + m)).val.obj U
  /-- The action maps commute with restriction. -/
  map_smul : ∀ {n m : ℤ} {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
      (x : (obj n).val.obj U) (a : (𝓑 m).val.obj U),
      ((obj (n + m)).val.map i).hom (smul n m U x a) =
        smul n m V (((obj n).val.map i).hom x) (((𝓑 m).val.map i).hom a)
  /-- The action is additive in the coefficient module. -/
  smul_add : ∀ (n m : ℤ) (U : (smallEtaleSite X)ᵒᵖ)
      (x y : (obj n).val.obj U) (a : (𝓑 m).val.obj U),
      smul n m U (x + y) a = smul n m U x a + smul n m U y a
  /-- The action is additive in the algebra section. -/
  add_smul : ∀ (n m : ℤ) (U : (smallEtaleSite X)ᵒᵖ)
      (x : (obj n).val.obj U) (a b : (𝓑 m).val.obj U),
      smul n m U x (a + b) = smul n m U x a + smul n m U x b
  /-- The action is `𝒪_X`-linear in the coefficient module. -/
  smul_smul : ∀ (n m : ℤ) (U : (smallEtaleSite X)ᵒᵖ)
      (r : (structureSheaf X).obj.obj U) (x : (obj n).val.obj U) (a : (𝓑 m).val.obj U),
      smul n m U (r • x) a = r • smul n m U x a
  /-- The action is `𝒪_X`-linear in the algebra section. -/
  smul_smul_right : ∀ (n m : ℤ) (U : (smallEtaleSite X)ᵒᵖ)
      (r : (structureSheaf X).obj.obj U) (x : (obj n).val.obj U) (a : (𝓑 m).val.obj U),
      smul n m U x (r • a) = r • smul n m U x a
  /-- The action is associative with the graded multiplication on the algebra. -/
  smul_assoc : ∀ (n m l : ℤ) (U : (smallEtaleSite X)ᵒᵖ)
      (x : (obj n).val.obj U) (a : (𝓑 m).val.obj U) (b : (𝓑 l).val.obj U),
      HEq (smul (n + m) l U (smul n m U x a) b) (smul n (m + l) U x (alg.mul U m l a b))
  /-- The degree-zero unit section acts trivially. -/
  smul_one : ∀ (n : ℤ) (U : (smallEtaleSite X)ᵒᵖ) (x : (obj n).val.obj U),
      HEq (smul n 0 U x (alg.one U)) x

namespace GradedModule

/-- Constructs a graded module from a degreewise family and an `𝒪_X`-linear action. -/
def ofComponents {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules} (alg : OXGradedAlgebra 𝓑)
    (obj : ℤ → X.Modules)
    (smul : ∀ (n m : ℤ) (U : (smallEtaleSite X)ᵒᵖ),
      (obj n).val.obj U → (𝓑 m).val.obj U → (obj (n + m)).val.obj U)
    (map_smul : ∀ {n m : ℤ} {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
      (x : (obj n).val.obj U) (a : (𝓑 m).val.obj U),
      ((obj (n + m)).val.map i).hom (smul n m U x a) =
        smul n m V (((obj n).val.map i).hom x) (((𝓑 m).val.map i).hom a))
    (smul_add : ∀ (n m : ℤ) (U : (smallEtaleSite X)ᵒᵖ)
      (x y : (obj n).val.obj U) (a : (𝓑 m).val.obj U),
      smul n m U (x + y) a = smul n m U x a + smul n m U y a)
    (add_smul : ∀ (n m : ℤ) (U : (smallEtaleSite X)ᵒᵖ)
      (x : (obj n).val.obj U) (a b : (𝓑 m).val.obj U),
      smul n m U x (a + b) = smul n m U x a + smul n m U x b)
    (smul_smul : ∀ (n m : ℤ) (U : (smallEtaleSite X)ᵒᵖ)
      (r : (structureSheaf X).obj.obj U) (x : (obj n).val.obj U) (a : (𝓑 m).val.obj U),
      smul n m U (r • x) a = r • smul n m U x a)
    (smul_smul_right : ∀ (n m : ℤ) (U : (smallEtaleSite X)ᵒᵖ)
      (r : (structureSheaf X).obj.obj U) (x : (obj n).val.obj U) (a : (𝓑 m).val.obj U),
      smul n m U x (r • a) = r • smul n m U x a)
    (smul_assoc : ∀ (n m l : ℤ) (U : (smallEtaleSite X)ᵒᵖ)
      (x : (obj n).val.obj U) (a : (𝓑 m).val.obj U) (b : (𝓑 l).val.obj U),
      HEq (smul (n + m) l U (smul n m U x a) b) (smul n (m + l) U x (alg.mul U m l a b)))
    (smul_one : ∀ (n : ℤ) (U : (smallEtaleSite X)ᵒᵖ) (x : (obj n).val.obj U),
      HEq (smul n 0 U x (alg.one U)) x) :
    GradedModule alg :=
  { obj := obj
    smul := smul
    map_smul := map_smul
    smul_add := smul_add
    add_smul := add_smul
    smul_smul := smul_smul
    smul_smul_right := smul_smul_right
    smul_assoc := smul_assoc
    smul_one := smul_one }

/-- The action package of a graded module: restriction, associativity, and the unit law. -/
theorem spec {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules} {alg : OXGradedAlgebra 𝓑}
    (F : GradedModule alg) :
    (∀ {n m : ℤ} {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
      (x : (F.obj n).val.obj U) (a : (𝓑 m).val.obj U),
      ((F.obj (n + m)).val.map i).hom (F.smul n m U x a) =
        F.smul n m V (((F.obj n).val.map i).hom x) (((𝓑 m).val.map i).hom a)) ∧
    (∀ (n m l : ℤ) (U : (smallEtaleSite X)ᵒᵖ)
      (x : (F.obj n).val.obj U) (a : (𝓑 m).val.obj U) (b : (𝓑 l).val.obj U),
      HEq (F.smul (n + m) l U (F.smul n m U x a) b)
        (F.smul n (m + l) U x (alg.mul U m l a b))) ∧
    (∀ (n : ℤ) (U : (smallEtaleSite X)ᵒᵖ) (x : (F.obj n).val.obj U),
      HEq (F.smul n 0 U x (alg.one U)) x) :=
  sorry

/-- Multiplication by a compatible algebra section induces a degree-shifting morphism of
coefficient modules. -/
def smulHom {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules} {alg : OXGradedAlgebra 𝓑}
    (F : GradedModule alg) (n m : ℤ) (s : (𝓑 m).sections) : F.obj n ⟶ F.obj (n + m) :=
  ⟨{ app := fun U ↦
      ModuleCat.ofHom
        { toFun := fun x ↦ F.smul n m U x (s.1 U)
          map_add' := fun x y ↦ F.smul_add n m U x y (s.1 U)
          map_smul' := fun r x ↦ F.smul_smul n m U r x (s.1 U) }
     naturality := sorry }⟩

/-- Evaluating `smulHom` on local sections recovers the local action. -/
theorem smulHom_apply {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules} {alg : OXGradedAlgebra 𝓑}
    (F : GradedModule alg) (n m : ℤ) (s : (𝓑 m).sections) (U : (smallEtaleSite X)ᵒᵖ)
    (x : (F.obj n).val.obj U) :
    (F.smulHom n m s).val.app U x = F.smul n m U x (s.1 U) :=
  sorry

/-- A fixed finite homogeneous family generates on an étale object if every homogeneous
section over an object above it admits a coefficient expression on a covering sieve.
The generating family is independent of the degree, section, and covering sieve. -/
def HomogeneouslyGeneratesOn {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules}
    {alg : OXGradedAlgebra 𝓑} (F : GradedModule alg) (U : smallEtaleSite X) (r : ℕ)
    (degree : Fin r → ℤ)
    (generator : ∀ j : Fin r, (F.obj (degree j)).val.obj (Opposite.op U)) : Prop :=
  ∀ ⦃V : smallEtaleSite X⦄ (i : V ⟶ U) (n : ℤ) (x : (F.obj n).val.obj (Opposite.op V)),
    ∃ (cover : Sieve V), cover ∈ smallEtaleTopology X V ∧
      ∀ ⦃W : smallEtaleSite X⦄ (restriction : W ⟶ V), cover restriction →
        ∃ (coefficientDegree : Fin r → ℤ)
          (degree_eq : ∀ j : Fin r, degree j + coefficientDegree j = n)
          (coefficient : ∀ j : Fin r, (𝓑 (coefficientDegree j)).val.obj (Opposite.op W)),
          (((F.obj n).val.map restriction.op).hom x) = ∑ j : Fin r,
            cast (congrArg (fun k : ℤ ↦ ((F.obj k).val.obj (Opposite.op W) : Type u)) (degree_eq j))
              (F.smul (degree j) (coefficientDegree j) (Opposite.op W)
                (((F.obj (degree j)).val.map (restriction ≫ i).op).hom (generator j))
                (coefficient j))

/-- Homogeneous generation is the covering-local finite coefficient expression criterion. -/
theorem homogeneouslyGeneratesOn_iff {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules}
    {alg : OXGradedAlgebra 𝓑} (F : GradedModule alg) (U : smallEtaleSite X) (r : ℕ)
    (degree : Fin r → ℤ)
    (generator : ∀ j : Fin r, (F.obj (degree j)).val.obj (Opposite.op U)) :
    HomogeneouslyGeneratesOn F U r degree generator ↔
      ∀ ⦃V : smallEtaleSite X⦄ (i : V ⟶ U) (n : ℤ) (x : (F.obj n).val.obj (Opposite.op V)),
        ∃ (cover : Sieve V), cover ∈ smallEtaleTopology X V ∧
          ∀ ⦃W : smallEtaleSite X⦄ (restriction : W ⟶ V), cover restriction →
            ∃ (coefficientDegree : Fin r → ℤ)
              (degree_eq : ∀ j : Fin r, degree j + coefficientDegree j = n)
              (coefficient : ∀ j : Fin r, (𝓑 (coefficientDegree j)).val.obj (Opposite.op W)),
              (((F.obj n).val.map restriction.op).hom x) = ∑ j : Fin r,
                cast (congrArg (fun k : ℤ ↦ ((F.obj k).val.obj (Opposite.op W) : Type u)) (degree_eq j))
                  (F.smul (degree j) (coefficientDegree j) (Opposite.op W)
                    (((F.obj (degree j)).val.map (restriction ≫ i).op).hom (generator j))
                    (coefficient j)) :=
  sorry

/-- A graded module is of finite type if a cover of the small étale site carries finite
homogeneous families whose restrictions generate sections locally on covering sieves.
One generating family on each cover member serves all degrees and sections. -/
def IsFiniteType {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules} {alg : OXGradedAlgebra 𝓑}
    (F : GradedModule alg) : Prop :=
  ∃ (I : Type u) (U : I → smallEtaleSite X),
    (smallEtaleTopology X).CoversTop U ∧
      ∀ i : I, ∃ (r : ℕ) (degree : Fin r → ℤ)
        (generator : ∀ j : Fin r, (F.obj (degree j)).val.obj (Opposite.op (U i))),
        HomogeneouslyGeneratesOn F (U i) r degree generator

/-- Finite type is finite homogeneous generation on a cover, with coefficient expressions
local on covering sieves above each member. -/
theorem isFiniteType_iff {X : AlgebraicSpace S} {𝓑 : ℤ → X.Modules} {alg : OXGradedAlgebra 𝓑}
    (F : GradedModule alg) :
    IsFiniteType F ↔
      ∃ (I : Type u) (U : I → smallEtaleSite X),
        (smallEtaleTopology X).CoversTop U ∧
          ∀ i : I, ∃ (r : ℕ) (degree : Fin r → ℤ)
            (generator : ∀ j : Fin r, (F.obj (degree j)).val.obj (Opposite.op (U i))),
            HomogeneouslyGeneratesOn F (U i) r degree generator :=
  sorry

end GradedModule

end AlgebraicGeometry.AlgebraicSpace.Modules
