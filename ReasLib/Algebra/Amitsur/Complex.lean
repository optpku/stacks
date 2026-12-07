module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.Algebra.Category.CommAlgCat.Module
public import ReasLib.AlgebraicTopology.CosimplicialObject.Augmented.AlternatingCoface

/-!
# The augmented Amitsur complex

This module constructs the augmented Amitsur complex of a commutative algebra with
coefficients in a module.  The algebraic Čech conerve supplies all tensor powers and their
cofaces; forgetting to modules and tensoring on the right supplies the coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology ModuleCat
open CategoryTheory.MonoidalCategory
open scoped MonoidalCategory TensorProduct

universe u

namespace Algebra.Amitsur

variable (R A M : Type u) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- The arrow from the base algebra to the given algebra whose Čech conerve underlies the
Amitsur construction. -/
abbrev ringArrow : Arrow (CommAlgCat R) :=
  Arrow.mk (CommAlgCat.ofHom (Algebra.ofId R A))

/-- The functor which forgets an `R`-algebra to an `R`-module and then tensors it on the right
with the coefficient module `M`. -/
abbrev coefficientFunctor : CommAlgCat R ⥤ ModuleCat R :=
  CommAlgCat.forgetToModule R ⋙ tensorRight (ModuleCat.of R M)

/-- The augmented algebraic Čech conerve after forgetting to modules and tensoring with `M`.
Its augmentation point is canonically isomorphic to `M`. -/
abbrev tensorAugmented : CosimplicialObject.Augmented (ModuleCat R) :=
  ((CosimplicialObject.Augmented.whiskering (CommAlgCat R) (ModuleCat R)).obj
    (coefficientFunctor R M)).obj (ringArrow R A).augmentedCechConerve

/-- The augmented cosimplicial `R`-module defining the Amitsur complex, with augmentation
point exactly `M`. -/
def augmented : CosimplicialObject.Augmented (ModuleCat R) where
  left := ModuleCat.of R M
  right := (tensorAugmented R A M).right
  hom := (CosimplicialObject.const (ModuleCat R)).map ((λ_ (ModuleCat.of R M)).symm.hom) ≫
    (tensorAugmented R A M).hom

/-- The ordinary nonnegative Amitsur cochain complex, before adjoining the coefficient module
in degree zero. -/
abbrev complex : CochainComplex (ModuleCat R) ℕ :=
  (alternatingCofaceMapComplex (ModuleCat R)).obj (augmented R A M).right

/-- The canonical map from `M` to the degree-zero object of the ordinary Amitsur complex. -/
abbrev augmentationMap : ModuleCat.of R M ⟶ (complex R A M).X 0 :=
  (augmented R A M).hom.app (SimplexCategory.mk 0)

/-- The canonical augmentation from `M` concentrated in degree zero to the ordinary Amitsur
complex. -/
abbrev augmentation :
    (CochainComplex.single₀ (ModuleCat R)).obj (ModuleCat.of R M) ⟶ complex R A M :=
  AlternatingCofaceMapComplex.coaugmentationApp (augmented R A M)

/-- The augmented Amitsur cochain complex.  Lean degree `0` is textbook degree `-1`, occupied
by `M`; Lean degree `n + 1` is the alternating Čech term of textbook degree `n`. -/
def extended : CochainComplex (ModuleCat R) ℕ :=
  AlternatingCofaceMapComplex.extended (augmented R A M)

/-- The coefficient module is the degree-zero object of the augmented Amitsur complex. -/
theorem extended_X_zero : (extended R A M).X 0 = ModuleCat.of R M := rfl

/-- Positive degrees of the augmented Amitsur complex are the degrees of its ordinary
alternating-coface complex. -/
theorem extended_X_succ (n : ℕ) :
    (extended R A M).X (n + 1) = (complex R A M).X n := rfl

/-- The first differential of the augmented Amitsur complex is its canonical augmentation
map, corresponding to `m ↦ 1 ⊗ₜ[R] m`. -/
theorem extended_d_zero_one :
    (extended R A M).d 0 1 = augmentationMap R A M := by
  exact AlternatingCofaceMapComplex.extended_d_zero_one (augmented R A M)

namespace BaseChange

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory.Limits
open scoped Simplicial

variable (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A]

/-- Extension of scalars on commutative algebras, with its explicit tensor-product
objects and maps. -/
def algebraFunctor : CommAlgCat R ⥤ CommAlgCat S where
  obj B := CommAlgCat.of S (S ⊗[R] B)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id S S) f.hom)
  map_id B := by ext b; rfl
  map_comp f g := by ext b; rfl

/-- The actual algebraic Čech term, before adjoining coefficients. -/
abbrev term (n : ℕ) : CommAlgCat R := (ringArrow R A).cechConerve.obj ⦋n⦌

-- Canonical restriction of scalars, used only within these comparison constructions.
local instance (priority := 50) restrictedAlgebra (B : CommAlgCat S) : Algebra R B :=
  ((algebraMap S B).comp (algebraMap R S)).toAlgebra

local instance (priority := 50) restrictedTower (B : CommAlgCat S) : IsScalarTower R S B :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The canonical map from the base-changed Čech term to the tensor of the original term.
Each factor is sent by scalar extension of its original coprojection. -/
def fromConerve (n : ℕ) :
    term S (S ⊗[R] A) n →ₐ[S] S ⊗[R] term R A n :=
  (WidePushout.desc
    (CommAlgCat.ofHom (Algebra.ofId S (S ⊗[R] term R A n)))
    (fun i ↦ CommAlgCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id S S)
        (WidePushout.ι (fun _ : Fin (n + 1) ↦ (ringArrow R A).hom) i).hom))
    (fun i ↦ by ext) :
      term S (S ⊗[R] A) n ⟶ CommAlgCat.of S (S ⊗[R] term R A n)).hom

/-- The inclusion of the original algebra into its scalar extension, with the restricted
scalar structure used by the Čech universal property. -/
def factorToBaseChange : A →ₐ[R] (ringArrow S (S ⊗[R] A)).right where
  __ := (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A).toRingHom
  commutes' r := by
    change (1 : S) ⊗ₜ[R] algebraMap R A r =
      algebraMap S (S ⊗[R] A) (algebraMap R S r)
    rw [Algebra.TensorProduct.algebraMap_apply]
    change (1 : S) ⊗ₜ[R] algebraMap R A r = (algebraMap R S r) ⊗ₜ[R] (1 : A)
    simp only [Algebra.algebraMap_eq_smul_one, _root_.TensorProduct.smul_tmul]

@[simp]
theorem factorToBaseChange_apply (a : A) :
    factorToBaseChange R S A a = (1 : S) ⊗ₜ[R] a := rfl

/-- The map in the opposite direction, induced by the universal property of the original
Čech term and the tensor product. -/
def toConerve (n : ℕ) :
    S ⊗[R] term R A n →ₐ[S] term S (S ⊗[R] A) n := by
  let f : term R A n →ₐ[R] term S (S ⊗[R] A) n :=
    (WidePushout.desc
      (CommAlgCat.ofHom (Algebra.ofId R (term S (S ⊗[R] A) n)))
      (fun i ↦ CommAlgCat.ofHom
        (((WidePushout.ι (fun _ : Fin (n + 1) ↦
          (ringArrow S (S ⊗[R] A)).hom) i :
            (ringArrow S (S ⊗[R] A)).right ⟶ term S (S ⊗[R] A) n).hom.restrictScalars R).comp
            (factorToBaseChange R S A)))
      (fun i ↦ by ext) :
        term R A n ⟶ CommAlgCat.of R (term S (S ⊗[R] A) n)).hom
  exact Algebra.TensorProduct.lift (Algebra.ofId S _) f (fun _ _ ↦ .all _ _)

/-- The comparison towards the tensor product sends each coprojection to its scalar
extension. -/
@[simp]
theorem fromConerve_ι (n : ℕ) (i : Fin (n + 1)) (s : S) (a : A) :
    fromConerve R S A n
      ((WidePushout.ι (fun _ : Fin (n + 1) ↦
        (ringArrow S (S ⊗[R] A)).hom) i).hom (s ⊗ₜ[R] a)) =
      s ⊗ₜ[R] (WidePushout.ι (fun _ : Fin (n + 1) ↦
        (ringArrow R A).hom) i).hom a := by
  change (WidePushout.ι (fun _ : Fin (n + 1) ↦
    (ringArrow S (S ⊗[R] A)).hom) i ≫
      WidePushout.desc _ _ _ :
        (ringArrow S (S ⊗[R] A)).right ⟶
          CommAlgCat.of S (S ⊗[R] term R A n)).hom (s ⊗ₜ[R] a) = _
  rw [WidePushout.ι_desc]
  rfl

/-- The reverse comparison sends a scalar times an original coprojection to the
corresponding base-changed coprojection. -/
@[simp]
theorem toConerve_ι (n : ℕ) (i : Fin (n + 1)) (s : S) (a : A) :
    toConerve R S A n
      (s ⊗ₜ[R] (WidePushout.ι (fun _ : Fin (n + 1) ↦
        (ringArrow R A).hom) i).hom a) =
      (WidePushout.ι (fun _ : Fin (n + 1) ↦
        (ringArrow S (S ⊗[R] A)).hom) i).hom (s ⊗ₜ[R] a) := by
  simp only [toConerve, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
  change algebraMap S (term S (S ⊗[R] A) n) s *
    (WidePushout.ι (fun _ : Fin (n + 1) ↦ (ringArrow R A).hom) i ≫
      WidePushout.desc _ _ _ :
        (ringArrow R A).right ⟶ CommAlgCat.of R (term S (S ⊗[R] A) n)).hom a = _
  simp only [WidePushout.ι_desc]
  rw [show s ⊗ₜ[R] a = s • ((1 : S) ⊗ₜ[R] a) by
    rw [_root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  rw [map_smul, Algebra.smul_def]
  rfl

/-- The comparisons are inverse on the base-changed Čech term. -/
theorem fromConerve_toConerve (n : ℕ) :
    CommAlgCat.ofHom (fromConerve R S A n) ≫
      CommAlgCat.ofHom (toConerve R S A n) = 𝟙 _ := by
  apply WidePushout.hom_ext
  · intro i
    apply CommAlgCat.hom_ext
    change (_ : S ⊗[R] A →ₐ[S] term S (S ⊗[R] A) n) = _
    ext a
    change toConerve R S A n (fromConerve R S A n
      ((WidePushout.ι (fun _ : Fin (n + 1) ↦
        (ringArrow S (S ⊗[R] A)).hom) i).hom (1 ⊗ₜ[R] a))) = _
    rw [fromConerve_ι, toConerve_ι]
    rfl
  · ext

/-- The comparisons are inverse on the tensor of the original Čech term. -/
theorem toConerve_fromConerve (n : ℕ) :
    CommAlgCat.ofHom (toConerve R S A n) ≫
      CommAlgCat.ofHom (fromConerve R S A n) = 𝟙 _ := by
  have h :
      CommAlgCat.ofHom
        ((((fromConerve R S A n).comp (toConerve R S A n)).restrictScalars R).comp
          Algebra.TensorProduct.includeRight) =
        CommAlgCat.ofHom
          (Algebra.TensorProduct.includeRight :
            term R A n →ₐ[R] S ⊗[R] term R A n) := by
    apply WidePushout.hom_ext
    · intro i
      ext a
      change fromConerve R S A n (toConerve R S A n
        (1 ⊗ₜ[R] (WidePushout.ι (fun _ : Fin (n + 1) ↦ (ringArrow R A).hom) i).hom a)) =
          1 ⊗ₜ[R] (WidePushout.ι (fun _ : Fin (n + 1) ↦ (ringArrow R A).hom) i).hom a
      rw [toConerve_ι, fromConerve_ι]
    · ext
  ext x
  have hx := congrArg (fun f ↦ f.hom x) h
  change fromConerve R S A n (toConerve R S A n (1 ⊗ₜ[R] x)) =
    1 ⊗ₜ[R] x at hx
  exact hx

/-- Scalar extension commutes with every actual Čech term. Both directions are the explicit
maps from the tensor and wide-pushout universal properties. -/
def conerveIso (n : ℕ) :
    CommAlgCat.of S (S ⊗[R] term R A n) ≅ term S (S ⊗[R] A) n where
  hom := CommAlgCat.ofHom (toConerve R S A n)
  inv := CommAlgCat.ofHom (fromConerve R S A n)
  hom_inv_id := toConerve_fromConerve R S A n
  inv_hom_id := fromConerve_toConerve R S A n

/-- Simplex operators reindex the canonical coprojections. -/
theorem term_ι_map {n m : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)) :
    WidePushout.ι (fun _ : Fin (n + 1) ↦ (ringArrow R A).hom) i ≫
        (ringArrow R A).cechConerve.map g =
      WidePushout.ι (fun _ : Fin (m + 1) ↦ (ringArrow R A).hom) (g.toOrderHom i) := by
  dsimp [Arrow.cechConerve]
  rw [WidePushout.ι_desc]

/-- The reverse comparisons commute with every simplex operator. -/
theorem fromConerve_naturality {n m : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) :
    (conerveIso R S A n).inv ≫
        (algebraFunctor R S).map ((ringArrow R A).cechConerve.map g) =
      (ringArrow S (S ⊗[R] A)).cechConerve.map g ≫
        (conerveIso R S A m).inv := by
  apply WidePushout.hom_ext
  · intro i
    apply CommAlgCat.hom_ext
    apply AlgHom.toLinearMap_injective
    apply _root_.TensorProduct.AlgebraTensorModule.ext
    intro s a
    change Algebra.TensorProduct.map (AlgHom.id S S)
      ((ringArrow R A).cechConerve.map g).hom
        (fromConerve R S A n
          ((WidePushout.ι (fun _ : Fin (n + 1) ↦
            (ringArrow S (S ⊗[R] A)).hom) i).hom (s ⊗ₜ[R] a))) =
      fromConerve R S A m
        (((WidePushout.ι (fun _ : Fin (n + 1) ↦
          (ringArrow S (S ⊗[R] A)).hom) i) ≫
            (ringArrow S (S ⊗[R] A)).cechConerve.map g).hom (s ⊗ₜ[R] a))
    rw [fromConerve_ι, term_ι_map]
    simp only [Algebra.TensorProduct.map_tmul]
    change s ⊗ₜ[R]
      ((WidePushout.ι (fun _ : Fin (n + 1) ↦ (ringArrow R A).hom) i ≫
        (ringArrow R A).cechConerve.map g).hom a) = _
    rw [term_ι_map]
    exact (fromConerve_ι R S A m (g.toOrderHom i) s a).symm
  · ext

/-- Naturality of scalar extension of the actual Čech conerve. -/
theorem toConerve_naturality {n m : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) :
    (algebraFunctor R S).map ((ringArrow R A).cechConerve.map g) ≫
        (conerveIso R S A m).hom =
      (conerveIso R S A n).hom ≫
        (ringArrow S (S ⊗[R] A)).cechConerve.map g := by
  rw [← cancel_epi (conerveIso R S A n).inv]
  simp only [Iso.inv_hom_id_assoc]
  rw [← Category.assoc, fromConerve_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Scalar extension commutes with the coefficient module in every positive degree. -/
def coefficientEquiv (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) :
    S ⊗[R] (term R A n ⊗[R] M) ≃ₗ[S]
      term S (S ⊗[R] A) n ⊗[S] (S ⊗[R] M) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange R S (term R A n) M ≪≫ₗ
    _root_.TensorProduct.congr
      (((CommAlgCat.forgetToModule S).mapIso (conerveIso R S A n)).toLinearEquiv)
      (LinearEquiv.refl S (S ⊗[R] M))

/-- Formula for the coefficient comparison on pure tensors. -/
@[simp]
theorem coefficientEquiv_tmul (M : Type u) [AddCommGroup M] [Module R M]
    (n : ℕ) (s : S) (x : term R A n) (m : M) :
    coefficientEquiv R S A M n (s ⊗ₜ[R] (x ⊗ₜ[R] m)) =
      toConerve R S A n (s ⊗ₜ[R] x) ⊗ₜ[S] (1 ⊗ₜ[R] m) := rfl

/-- Comparison in every degree of the actual extended complexes, including the coefficient
module in degree zero. -/
def extendedEquiv (M : Type u) [AddCommGroup M] [Module R M] :
    (n : ℕ) → S ⊗[R] (extended R A M).X n ≃ₗ[S]
      (extended S (S ⊗[R] A) (S ⊗[R] M)).X n
  | 0 => LinearEquiv.refl S (S ⊗[R] M)
  | n + 1 => coefficientEquiv R S A M n

/-- The coefficient comparisons commute with every cosimplicial operator. -/
theorem coefficientEquiv_naturality (M : Type u) [AddCommGroup M] [Module R M]
    {n m : ℕ} (g : ⦋n⦌ ⟶ ⦋m⦌) :
    _root_.TensorProduct.map
        ((ringArrow S (S ⊗[R] A)).cechConerve.map g).hom.toLinearMap LinearMap.id ∘ₗ
          (coefficientEquiv R S A M n).toLinearMap =
      (coefficientEquiv R S A M m).toLinearMap ∘ₗ
        TensorProduct.AlgebraTensorModule.lTensor S S
          (_root_.TensorProduct.map ((ringArrow R A).cechConerve.map g).hom.toLinearMap
            (LinearMap.id : M →ₗ[R] M)) := by
  ext x y
  change ((ringArrow S (S ⊗[R] A)).cechConerve.map g).hom
      (toConerve R S A n ((1 : S) ⊗ₜ[R] x)) ⊗ₜ[S] (1 ⊗ₜ[R] y) =
    toConerve R S A m
      ((1 : S) ⊗ₜ[R] ((ringArrow R A).cechConerve.map g).hom x) ⊗ₜ[S] (1 ⊗ₜ[R] y)
  have h := congrArg (fun f ↦ f.hom ((1 : S) ⊗ₜ[R] x))
    (toConerve_naturality R S A g)
  exact congrArg (fun z ↦ z ⊗ₜ[S] (1 ⊗ₜ[R] y)) h.symm

/-- The augmentation in the selected wide-pushout model has the expected tensor formula. -/
theorem augmentationMap_apply (M : Type u) [AddCommGroup M] [Module R M] (m : M) :
    augmentationMap R A M m = (1 : term R A 0) ⊗ₜ[R] m := by
  change (WidePushout.head (fun _ : Fin 1 ↦ (ringArrow R A).hom)).hom 1 ⊗ₜ[R] m = _
  rw [map_one]

/-- The coefficient comparison respects the actual augmentation, for arbitrary modules. -/
theorem coefficientEquiv_augmentation (M : Type u) [AddCommGroup M] [Module R M] :
    (coefficientEquiv R S A M 0).toLinearMap ∘ₗ
        TensorProduct.AlgebraTensorModule.lTensor S S (augmentationMap R A M).hom =
      (augmentationMap S (S ⊗[R] A) (S ⊗[R] M)).hom := by
  apply LinearMap.ext
  intro z
  induction z using _root_.TensorProduct.induction_on with
  | zero =>
    change coefficientEquiv R S A M 0
      (TensorProduct.AlgebraTensorModule.lTensor S S (augmentationMap R A M).hom 0) =
        (augmentationMap S (S ⊗[R] A) (S ⊗[R] M)).hom 0
    rw [map_zero, map_zero, map_zero]
  | tmul s m =>
    change coefficientEquiv R S A M 0
      (s ⊗ₜ[R] augmentationMap R A M m) =
        augmentationMap S (S ⊗[R] A) (S ⊗[R] M) (s ⊗ₜ[R] m)
    rw [augmentationMap_apply, augmentationMap_apply, coefficientEquiv_tmul]
    have h : toConerve R S A 0 (s ⊗ₜ[R] (1 : term R A 0)) =
        s • (1 : term S (S ⊗[R] A) 0) := by
      rw [_root_.TensorProduct.tmul_eq_smul_one_tmul, map_smul]
      congr 1
      exact map_one (toConerve R S A 0)
    rw [h, _root_.TensorProduct.smul_tmul]
    congr 1
    rw [_root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add z w hz hw => simpa only [map_add] using congrArg₂ (· + ·) hz hw

/-- Positive differentials of the actual extended complex are the alternating coface sums. -/
theorem extended_d_succ (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) :
    (extended R A M).d (n + 1) (n + 2) =
      AlternatingCofaceMapComplex.objD (augmented R A M).right n := by
  change ((alternatingCofaceMapComplex _).obj (augmented R A M).right).d n (n + 1) = _
  simp [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj]

/-- Scalar extension of the actual extended differential agrees with the differential of
the base-changed extended complex, including its augmentation. -/
theorem extendedEquiv_d (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ) :
    (extendedEquiv R S A M (n + 1)).toLinearMap ∘ₗ
        TensorProduct.AlgebraTensorModule.lTensor S S ((extended R A M).d n (n + 1)).hom =
      ((extended S (S ⊗[R] A) (S ⊗[R] M)).d n (n + 1)).hom ∘ₗ
        (extendedEquiv R S A M n).toLinearMap := by
  cases n with
  | zero =>
    rw [extended_d_zero_one, extended_d_zero_one]
    change (coefficientEquiv R S A M 0).toLinearMap ∘ₗ
        TensorProduct.AlgebraTensorModule.lTensor S S (augmentationMap R A M).hom =
      (augmentationMap S (S ⊗[R] A) (S ⊗[R] M)).hom ∘ₗ
        (LinearEquiv.refl S (S ⊗[R] M)).toLinearMap
    rw [LinearEquiv.refl_toLinearMap, LinearMap.comp_id]
    exact coefficientEquiv_augmentation R S A M
  | succ n =>
    rw [extended_d_succ, extended_d_succ]
    change (coefficientEquiv R S A M (n + 1)).toLinearMap ∘ₗ
        TensorProduct.AlgebraTensorModule.lTensor S S
          (AlternatingCofaceMapComplex.objD (augmented R A M).right n).hom =
      (AlternatingCofaceMapComplex.objD
        (augmented S (S ⊗[R] A) (S ⊗[R] M)).right n).hom ∘ₗ
          (coefficientEquiv R S A M n).toLinearMap
    apply LinearMap.ext
    intro z
    change coefficientEquiv R S A M (n + 1)
        (TensorProduct.AlgebraTensorModule.lTensor S S
          (AlternatingCofaceMapComplex.objD (augmented R A M).right n).hom z) =
      (AlternatingCofaceMapComplex.objD
        (augmented S (S ⊗[R] A) (S ⊗[R] M)).right n).hom
          (coefficientEquiv R S A M n z)
    simp only [AlternatingCofaceMapComplex.objD,
      ModuleCat.hom_sum, ModuleCat.hom_zsmul, map_sum, map_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    exact congrArg (fun f ↦ f z)
      (coefficientEquiv_naturality R S A M (SimplexCategory.δ i)).symm

end BaseChange

end Algebra.Amitsur

end
