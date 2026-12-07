module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Cech.Amitsur
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.SmallAffine
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Faithfully flat restrictions on the small affine étale site

A finite jointly covering family of actual site arrows gives the canonical map
from target sections to the product of chart sections. Affineness and étaleness
come from the site itself; only joint surjectivity is assumed. The all-degree tensor/sections
equivalences apply to the actual finite coproduct, its product restriction, and the actual
small affine étale coproduct arrow, including empty families.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TensorProduct
open scoped TensorProduct

noncomputable section

universe u v

namespace Algebra.Amitsur

open scoped Classical in
/-- The tensor/free-module comparison commutes with coefficient restriction. -/
theorem finsuppScalarRight_naturality
    {R : Type u} [CommRing R] {B C : Type u}
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (I : Type v) (f : B →ₗ[R] C) (z : B ⊗[R] (I →₀ R)) :
    TensorProduct.finsuppScalarRight R R C I (_root_.TensorProduct.map f LinearMap.id z) =
      (TensorProduct.finsuppScalarRight R R B I z).mapRange f f.map_zero := by
  ext k
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b m => simp
  | add x y hx hy =>
    simpa only [map_add, Finsupp.mapRange_add f.map_add, Finsupp.add_apply] using
      congrArg₂ (· + ·) hx hy

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (M : Type v) [AddCommGroup M] [Module R M]

/-- The canonical augmentation `m ↦ 1 ⊗ m`. -/
def coefficientUnit : M →ₗ[R] A ⊗[R] M := TensorProduct.mk R A M 1

/-- The first Amitsur differential `(a ⊗ m) ↦ (a ⊗ 1 - 1 ⊗ a) ⊗ m`. -/
def coefficientDifferential : A ⊗[R] M →ₗ[R] (A ⊗[R] A) ⊗[R] M :=
  (Algebra.TensorProduct.includeLeftSubRight R A).rTensor M

@[simp] theorem coefficientDifferential_tmul (a : A) (m : M) :
    coefficientDifferential R A M (a ⊗ₜ[R] m) =
      (a ⊗ₜ[R] 1 - 1 ⊗ₜ[R] a) ⊗ₜ[R] m :=
  LinearMap.rTensor_tmul M (Algebra.TensorProduct.includeLeftSubRight R A) m a

private def coefficientContraction : A ⊗[R] (A ⊗[R] M) →ₗ[R] A ⊗[R] M :=
  (LinearMap.mul' R A).rTensor M ∘ₗ
    (_root_.TensorProduct.assoc R A A M).symm.toLinearMap

private def coefficientContractionNext : A ⊗[R] ((A ⊗[R] A) ⊗[R] M) →ₗ[R] A ⊗[R] (A ⊗[R] M) :=
  coefficientContraction R A (A ⊗[R] M) ∘ₗ
    (_root_.TensorProduct.assoc R A A M).toLinearMap.lTensor A

/-- The first two maps form a complex. -/
lemma coefficientDifferential_comp_unit : coefficientDifferential R A M ∘ₗ coefficientUnit R A M = 0 := by
  ext m
  simp [coefficientDifferential, coefficientUnit, Algebra.TensorProduct.includeLeftSubRight_apply]

private lemma coefficientContraction_identity :
    (coefficientUnit R A M).lTensor A ∘ₗ coefficientContraction R A M -
      coefficientContractionNext R A M ∘ₗ (coefficientDifferential R A M).lTensor A =
        LinearMap.id := by
  ext a b m
  simp [coefficientUnit, coefficientDifferential, coefficientContraction, coefficientContractionNext,
    Algebra.TensorProduct.includeLeftSubRight_apply, sub_tmul, tmul_sub]

/-- Exactness with arbitrary coefficients, proved after faithfully flat base change using
explicit multiplication contractions. -/
theorem coefficientUnit_exact [Module.FaithfullyFlat R A] :
    Function.Exact (coefficientUnit R A M) (coefficientDifferential R A M) := by
  apply Module.FaithfullyFlat.lTensor_reflects_exact R A
  intro x
  constructor
  · intro hx
    refine ⟨coefficientContraction R A M x, ?_⟩
    have h := congrArg (fun f ↦ f x) (coefficientContraction_identity R A M)
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      hx, map_zero, sub_zero] using h
  · rintro ⟨m, rfl⟩
    have h := congrArg (fun f ↦ f m)
      (congrArg (LinearMap.lTensor A) (coefficientDifferential_comp_unit R A M))
    simpa only [LinearMap.lTensor_comp, LinearMap.comp_apply, LinearMap.lTensor_zero,
      LinearMap.zero_apply] using h

/-- Faithfully flat augmentation is injective for every coefficient module. -/
theorem coefficientUnit_injective [Module.FaithfullyFlat R A] :
    Function.Injective (coefficientUnit R A M) :=
  Module.FaithfullyFlat.tensorProduct_mk_injective M

end Algebra.Amitsur

namespace AlgebraicGeometry.AffineFamilyOver

variable {T : Scheme.{u}} (family : AffineFamilyOver T)
    (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M]

/-- Extension of a coefficient section along the actual product restriction. -/
def moduleAugmentation :
    letI := (family.sectionsPiMap).toAlgebra
    M →ₗ[Γ(T, ⊤)] (∀ i, Γ(family.U i, ⊤)) ⊗[Γ(T, ⊤)] M := by
  letI := (family.sectionsPiMap).toAlgebra
  exact Algebra.Amitsur.coefficientUnit Γ(T, ⊤) (∀ i, Γ(family.U i, ⊤)) M

/-- The difference of the two tensor-factor restriction maps with coefficients. -/
def moduleDifference :
    letI := (family.sectionsPiMap).toAlgebra
    ((∀ i, Γ(family.U i, ⊤)) ⊗[Γ(T, ⊤)] M) →ₗ[Γ(T, ⊤)]
      (((∀ i, Γ(family.U i, ⊤)) ⊗[Γ(T, ⊤)] (∀ i, Γ(family.U i, ⊤))) ⊗[Γ(T, ⊤)] M) := by
  letI := (family.sectionsPiMap).toAlgebra
  exact Algebra.Amitsur.coefficientDifferential Γ(T, ⊤) (∀ i, Γ(family.U i, ⊤)) M

@[simp] theorem moduleDifference_tmul (a : ∀ i, Γ(family.U i, ⊤)) (m : M) :
    letI := family.sectionsPiMap.toAlgebra
    family.moduleDifference M (a ⊗ₜ[Γ(T, ⊤)] m) =
      (a ⊗ₜ[Γ(T, ⊤)] 1 - 1 ⊗ₜ[Γ(T, ⊤)] a) ⊗ₜ[Γ(T, ⊤)] m := by
  letI := family.sectionsPiMap.toAlgebra
  exact Algebra.Amitsur.coefficientDifferential_tmul Γ(T, ⊤)
    (∀ i, Γ(family.U i, ⊤)) M a m

/-- A jointly covering finite flat affine family has injective augmentation for every module. -/
theorem moduleAugmentation_injective [IsAffine T]
    (hflat : ∀ i, Flat (family.map i)) (hcover : family.Covers) :
    Function.Injective (family.moduleAugmentation M) := by
  letI := family.sectionsPiMap.toAlgebra
  letI : Module.FaithfullyFlat Γ(T, ⊤) (∀ i, Γ(family.U i, ⊤)) :=
    family.sectionsPiMap_faithfullyFlat hflat hcover
  exact Algebra.Amitsur.coefficientUnit_injective Γ(T, ⊤) (∀ i, Γ(family.U i, ⊤)) M

/-- The augmented degree-zero Amitsur sequence of the actual product restriction is exact. -/
theorem moduleAugmentation_exact [IsAffine T]
    (hflat : ∀ i, Flat (family.map i)) (hcover : family.Covers) :
    Function.Exact (family.moduleAugmentation M) (family.moduleDifference M) := by
  letI := family.sectionsPiMap.toAlgebra
  letI : Module.FaithfullyFlat Γ(T, ⊤) (∀ i, Γ(family.U i, ⊤)) :=
    family.sectionsPiMap_faithfullyFlat hflat hcover
  exact Algebra.Amitsur.coefficientUnit_exact Γ(T, ⊤) (∀ i, Γ(family.U i, ⊤)) M

/-- The coefficient module of an empty covering is a zero module. -/
theorem module_subsingleton_of_empty_cover
    (hcover : family.Covers) (hzero : family.n = 0) : Subsingleton M := by
  letI : IsEmpty T := family.isEmpty_of_cover_of_n_eq_zero hcover hzero
  exact Module.subsingleton Γ(T, ⊤) M

/-- The same exact sequence applies on an empty target with any finite number of empty charts. -/
theorem moduleAugmentation_exact_of_isEmpty [IsEmpty T] :
    Function.Exact (family.moduleAugmentation M) (family.moduleDifference M) := by
  apply moduleAugmentation_exact
  · intro i
    infer_instance
  · intro x
    exact isEmptyElim x

end AlgebraicGeometry.AffineFamilyOver

namespace Algebra.Amitsur
variable (R : Type u) [CommRing R] {n : ℕ} (B : Fin n → Type u)
  [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
  (M : Type v) [AddCommGroup M] [Module R M]
/-- Distribute a coefficient module over the actual finite product of modules. -/
def tensorPiCoefficients : (∀ i, B i) ⊗[R] M ≃ₗ[R] ∀ i, B i ⊗[R] M :=
  _root_.TensorProduct.comm R _ _ ≪≫ₗ _root_.TensorProduct.piRight R R M B ≪≫ₗ
    LinearEquiv.piCongrRight (fun i ↦ _root_.TensorProduct.comm R M (B i))
@[simp] theorem tensorPiCoefficients_tmul (b : ∀ i, B i) (m : M) (i : Fin n) :
    tensorPiCoefficients R B M (b ⊗ₜ[R] m) i = b i ⊗ₜ[R] m := rfl
end Algebra.Amitsur

namespace AlgebraicGeometry.AffineFamilyOver
variable {T : Scheme.{u}} [IsAffine T] (F : AffineFamilyOver T)
local instance chartAlgebra (i : Fin F.n) : Algebra Γ(T, ⊤) Γ(F.U i, ⊤) :=
  (F.map i).appTop.hom.toAlgebra
local instance sectionsPiAlgebra : Algebra Γ(T, ⊤) (∀ i, Γ(F.U i, ⊤)) := F.sectionsPiMap.toAlgebra
local instance overlapAlgebra (i j : Fin F.n) :
    Algebra Γ(T, ⊤) Γ(pullback (F.map i) (F.map j), ⊤) :=
  (pullback.fst (F.map i) (F.map j) ≫ F.map i).appTop.hom.toAlgebra
local instance chartIsAffine (i : Fin F.n) : IsAffine (F.U i) := F.isAffine i
variable (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M]
/-- The degree-zero coefficient comparison with the product of chart coefficient modules. -/
def cechZeroEquiv : (∀ i, Γ(F.U i, ⊤)) ⊗[Γ(T, ⊤)] M ≃ₗ[Γ(T, ⊤)]
    ∀ i, Γ(F.U i, ⊤) ⊗[Γ(T, ⊤)] M :=
  Algebra.Amitsur.tensorPiCoefficients Γ(T, ⊤) (fun i ↦ Γ(F.U i, ⊤)) M

/-- Decompose the two tensor factors of the product restriction into pairs of charts. -/
def chartTensorPiEquiv : (∀ i, Γ(F.U i, ⊤)) ⊗[Γ(T, ⊤)] (∀ i, Γ(F.U i, ⊤)) ≃ₗ[Γ(T, ⊤)]
    ∀ i j, Γ(F.U i, ⊤) ⊗[Γ(T, ⊤)] Γ(F.U j, ⊤) :=
  Algebra.Amitsur.tensorPiCoefficients Γ(T, ⊤) (fun i ↦ Γ(F.U i, ⊤)) (∀ i, Γ(F.U i, ⊤)) ≪≫ₗ
    LinearEquiv.piCongrRight (fun i ↦
      TensorProduct.piRight Γ(T, ⊤) Γ(T, ⊤) Γ(F.U i, ⊤) (fun j ↦ Γ(F.U j, ⊤)))

/-- Distribute the degree-one tensor coefficients over the finite chart pairs. -/
def cechOneTensorEquiv : (((∀ i, Γ(F.U i, ⊤)) ⊗[Γ(T, ⊤)] (∀ i, Γ(F.U i, ⊤))) ⊗[Γ(T, ⊤)] M) ≃ₗ[Γ(T, ⊤)]
    ∀ i j, (Γ(F.U i, ⊤) ⊗[Γ(T, ⊤)] Γ(F.U j, ⊤)) ⊗[Γ(T, ⊤)] M :=
  TensorProduct.congr (chartTensorPiEquiv F) (LinearEquiv.refl Γ(T, ⊤) M) ≪≫ₗ
    Algebra.Amitsur.tensorPiCoefficients Γ(T, ⊤)
      (fun i ↦ ∀ j, Γ(F.U i, ⊤) ⊗[Γ(T, ⊤)] Γ(F.U j, ⊤)) M ≪≫ₗ
    LinearEquiv.piCongrRight (fun i ↦ Algebra.Amitsur.tensorPiCoefficients Γ(T, ⊤)
      (fun j ↦ Γ(F.U i, ⊤) ⊗[Γ(T, ⊤)] Γ(F.U j, ⊤)) M)

/-- The canonical comparison from degree-one Amitsur coefficients to sections on the actual overlaps. -/
def cechOneEquiv : (((∀ i, Γ(F.U i, ⊤)) ⊗[Γ(T, ⊤)] (∀ i, Γ(F.U i, ⊤))) ⊗[Γ(T, ⊤)] M) ≃ₗ[Γ(T, ⊤)]
    ∀ i j, Γ(pullback (F.map i) (F.map j), ⊤) ⊗[Γ(T, ⊤)] M :=
  cechOneTensorEquiv F M ≪≫ₗ LinearEquiv.piCongrRight (fun i ↦ LinearEquiv.piCongrRight (fun j ↦
    TensorProduct.congr (Scheme.Hom.pullbackSectionsTensorAlgEquiv (F.map i) (F.map j)).toLinearEquiv
      (LinearEquiv.refl Γ(T, ⊤) M)))

@[simp] theorem cechOneEquiv_tmul (a b : ∀ i, Γ(F.U i, ⊤)) (m : M) (i j : Fin F.n) :
    cechOneEquiv F M ((a ⊗ₜ[Γ(T, ⊤)] b) ⊗ₜ[Γ(T, ⊤)] m) i j =
      ((pullback.fst (F.map i) (F.map j)).appTop (a i) *
        (pullback.snd (F.map i) (F.map j)).appTop (b j)) ⊗ₜ[Γ(T, ⊤)] m := by
  change ((Scheme.Hom.pullbackSectionsTensorIso (F.map i) (F.map j)).hom
    (a i ⊗ₜ[Γ(T, ⊤)] b j)) ⊗ₜ[Γ(T, ⊤)] m = _
  rw [Scheme.Hom.pullbackSectionsTensorIso_hom_tmul]

/-- The concrete Čech augmentation into the product of the chart coefficient modules. -/
def cechAugmentation : M →ₗ[Γ(T, ⊤)] ∀ i, Γ(F.U i, ⊤) ⊗[Γ(T, ⊤)] M :=
  (cechZeroEquiv F M).toLinearMap ∘ₗ F.moduleAugmentation M

/-- The concrete Čech difference, first restriction minus second restriction, on actual overlaps. -/
def cechDifference : (∀ i, Γ(F.U i, ⊤) ⊗[Γ(T, ⊤)] M) →ₗ[Γ(T, ⊤)]
    ∀ i j, Γ(pullback (F.map i) (F.map j), ⊤) ⊗[Γ(T, ⊤)] M :=
  (cechOneEquiv F M).toLinearMap ∘ₗ F.moduleDifference M ∘ₗ (cechZeroEquiv F M).symm.toLinearMap

omit [IsAffine T] in
@[simp] theorem cechAugmentation_apply (m : M) (i : Fin F.n) : cechAugmentation F M m i = (1 : Γ(F.U i, ⊤)) ⊗ₜ[Γ(T, ⊤)] m := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The concrete difference is the difference of the actual projection restrictions on tensor generators. -/
theorem cechDifference_tmul (a : ∀ i, Γ(F.U i, ⊤)) (m : M) (i j : Fin F.n) :
    cechDifference F M (cechZeroEquiv F M (a ⊗ₜ[Γ(T, ⊤)] m)) i j =
      ((pullback.fst (F.map i) (F.map j)).appTop (a i) -
        (pullback.snd (F.map i) (F.map j)).appTop (a j)) ⊗ₜ[Γ(T, ⊤)] m := by
  change cechOneEquiv F M (F.moduleDifference M ((cechZeroEquiv F M).symm
    ((cechZeroEquiv F M) (a ⊗ₜ[Γ(T, ⊤)] m)))) i j = _
  rw [LinearEquiv.symm_apply_apply]
  rw [F.moduleDifference_tmul M a m, TensorProduct.sub_tmul, map_sub]
  change cechOneEquiv F M ((a ⊗ₜ[Γ(T, ⊤)] 1) ⊗ₜ[Γ(T, ⊤)] m) i j -
    cechOneEquiv F M ((1 ⊗ₜ[Γ(T, ⊤)] a) ⊗ₜ[Γ(T, ⊤)] m) i j = _
  rw [cechOneEquiv_tmul, cechOneEquiv_tmul]
  simp only [Pi.one_apply, map_one, mul_one, one_mul, TensorProduct.sub_tmul]

/-- Faithfully flat descent gives injectivity in the concrete geometric Čech sequence. -/
theorem cechAugmentation_injective (hf : ∀ i, Flat (F.map i)) (hc : F.Covers) :
    Function.Injective (cechAugmentation F M) :=
  (cechZeroEquiv F M).injective.comp (F.moduleAugmentation_injective M hf hc)

/-- The concrete geometric Čech sequence is exact for every coefficient module. -/
theorem cechAugmentation_exact (hf : ∀ i, Flat (F.map i)) (hc : F.Covers) :
    Function.Exact (cechAugmentation F M) (cechDifference F M) := by
  intro x
  constructor
  · intro hx
    have hz : F.moduleDifference M ((cechZeroEquiv F M).symm x) = 0 := by
      apply (cechOneEquiv F M).injective
      exact hx.trans (map_zero (cechOneEquiv F M)).symm
    obtain ⟨m, hm⟩ := (F.moduleAugmentation_exact M hf hc _).mp hz
    refine ⟨m, ?_⟩
    change (cechZeroEquiv F M) (F.moduleAugmentation M m) = x
    rw [hm, LinearEquiv.apply_symm_apply]
  · rintro ⟨m, rfl⟩
    change cechOneEquiv F M (F.moduleDifference M ((cechZeroEquiv F M).symm
      ((cechZeroEquiv F M) (F.moduleAugmentation M m)))) = 0
    rw [LinearEquiv.symm_apply_apply]
    have hz := (F.moduleAugmentation_exact M hf hc _).mpr ⟨m, rfl⟩
    rw [hz]
    exact (cechOneEquiv F M).map_zero
end AlgebraicGeometry.AffineFamilyOver

namespace AlgebraicGeometry.AffineFamilyOver

/-- For an empty cover the concrete geometric Čech sequence is injective and exact;
its target and every coefficient module are necessarily empty and zero, respectively. -/
theorem emptyCover_cech_exact {T : Scheme.{u}} (F : AffineFamilyOver T)
    (hzero : F.n = 0) (hc : F.Covers)
    (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M] :
    letI : IsEmpty T := F.isEmpty_of_cover_of_n_eq_zero hc hzero
    Function.Injective (F.cechAugmentation M) ∧
      Function.Exact (F.cechAugmentation M) (F.cechDifference M) := by
  letI : IsEmpty T := F.isEmpty_of_cover_of_n_eq_zero hc hzero
  constructor
  · exact F.cechAugmentation_injective M (fun i ↦ Fin.elim0 (Fin.cast hzero i)) hc
  · exact F.cechAugmentation_exact M (fun i ↦ Fin.elim0 (Fin.cast hzero i)) hc

end AlgebraicGeometry.AffineFamilyOver


namespace AlgebraicGeometry.SmallStandardTopology.Affine

/-- The affine étale coproduct is the spectrum of the sections of the finite
scheme coproduct, transported along its canonical affine isomorphism. -/
def etaleCoproductCofan (S : Scheme.{u}) (n : ℕ) (F : Fin n → AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) :
    Cofan F := by
  let X := fun i ↦ Spec (F i).left.unop
  letI (i : Fin n) : IsAffine (X i) := inferInstanceAs (IsAffine (Spec (F i).left.unop))
  letI (i : Fin n) : Etale (F i).hom := (F i).prop
  let f : (∐ X) ⟶ S := Sigma.desc (fun i ↦ (F i).hom)
  have hf : Etale f := IsZariskiLocalAtSource.sigmaDesc (fun i ↦ (F i).prop)
  let d : Spec Γ(∐ X, ⊤) ⟶ S := (∐ X).isoSpec.inv ≫ f
  letI : Etale d := MorphismProperty.comp_mem (@Etale) _ _ (by infer_instance) hf
  refine Cofan.mk (Scheme.AffineEtale.mk d)
    (fun i ↦ MorphismProperty.CostructuredArrow.homMk
      (Scheme.Spec.preimage (Sigma.ι X i ≫ (∐ X).isoSpec.hom)) trivial ?_)
  rw [Functor.map_preimage]
  change (Sigma.ι X i ≫ (∐ X).isoSpec.hom) ≫ ((∐ X).isoSpec.inv ≫ f) = (F i).hom
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact Sigma.ι_desc (fun i ↦ (F i).hom) i

/-- The source-scheme image of the displayed affine étale cocone is a coproduct. -/
def etaleCoproductCofanMapIsColimit
    (S : Scheme.{u}) (n : ℕ) (F : Fin n → AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) :
    IsColimit (((toOver .etale S ⋙ Over.forget S)).mapCocone (etaleCoproductCofan S n F)) := by
  let p := (toOver .etale S ⋙ Over.forget S)
  letI (i : Fin n) : IsAffine (p.obj (F i)) :=
    inferInstanceAs (IsAffine (Spec (F i).left.unop))
  dsimp only [etaleCoproductCofan]
  apply (isColimitMapCoconeCofanMkEquiv p F _).symm.toFun
  refine IsColimit.ofIsoColimit (coproductIsCoproduct (fun i ↦ p.obj (F i)))
    (Cofan.ext (∐ fun i ↦ p.obj (F i)).isoSpec ?_)
  intro i
  change _ = Scheme.Spec.map (Scheme.Spec.preimage _)
  rw [Functor.map_preimage]
  rfl

/-- The displayed affine étale cocone has the coproduct universal property. -/
def etaleCoproductCofanIsColimit
    (S : Scheme.{u}) (n : ℕ) (F : Fin n → AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) :
    IsColimit (etaleCoproductCofan S n F) := by
  have hover : IsColimit (((Scheme.AffineEtale.Spec S) ⋙ Scheme.Etale.forget S).mapCocone
      (etaleCoproductCofan S n F)) :=
    isColimitOfReflects (Over.forget S) (etaleCoproductCofanMapIsColimit S n F)
  have hsmall : IsColimit ((Scheme.AffineEtale.Spec S).mapCocone
      (etaleCoproductCofan S n F)) :=
    isColimitOfReflects (Scheme.Etale.forget S) hover
  exact isColimitOfReflects (Scheme.AffineEtale.Spec S) hsmall

/-- Finite coproducts exist on the actual small affine étale site, including the empty one. -/
theorem etale_hasCoproduct (S : Scheme.{u}) (n : ℕ) (F : Fin n → AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) :
    HasCoproduct F := ⟨⟨etaleCoproductCofan S n F, etaleCoproductCofanIsColimit S n F⟩⟩

/-- The affine étale source-scheme functor preserves these finite coproducts. -/
theorem etaleToScheme_preservesCoproduct
    (S : Scheme.{u}) (n : ℕ) (F : Fin n → AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) :
    PreservesColimit (Discrete.functor F) ((toOver .etale S ⋙ Over.forget S)) :=
  preservesColimit_of_preserves_colimit_cocone (etaleCoproductCofanIsColimit S n F)
    (etaleCoproductCofanMapIsColimit S n F)

/-- The finite affine scheme family underlying actual small affine étale arrows. -/
def etaleFamily (S : Scheme.{u}) (U : AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) (n : ℕ)
    (family : Fin n → Over U) : AffineFamilyOver (((toOver .etale S ⋙ Over.forget S)).obj U) :=
  AffineFamilyOver.ofSiteFamily ((toOver .etale S ⋙ Over.forget S)) U n family
    (fun i ↦ by
      change IsAffine (Spec ((family i).left.left.unop))
      infer_instance)

/-- Every arrow between objects of the small affine étale site is étale. -/
theorem etaleFamily_map_etale
    (S : Scheme.{u}) (U : AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) (n : ℕ) (family : Fin n → Over U)
    (i : Fin n) : Etale ((etaleFamily S U n family).map i) := by
  change Etale (((Scheme.AffineEtale.Spec S).map (family i).hom).left)
  infer_instance

/-- Joint surjectivity supplies the only missing condition for an actual étale cover. -/
theorem etaleFamily_isCover
    (S : Scheme.{u}) (U : AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) (n : ℕ) (family : Fin n → Over U)
    (hc : (etaleFamily S U n family).Covers) :
    StandardTopology.etale.IsCover (etaleFamily S U n family) := by
  refine ⟨?_, hc, etaleFamily_map_etale S U n family⟩
  change IsAffine (Spec U.left.unop)
  infer_instance

/-- The canonical product restriction of an actual finite jointly covering étale family
is faithfully flat, including an empty covering of an empty target. -/
theorem etaleFamily_sectionsPiMap_faithfullyFlat_of_covers
    (S : Scheme.{u}) (U : AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) (n : ℕ) (family : Fin n → Over U)
    (hc : (etaleFamily S U n family).Covers) :
    ((etaleFamily S U n family).sectionsPiMap).FaithfullyFlat := by
  let hcover := etaleFamily_isCover S U n family hc
  letI : IsAffine (((toOver .etale S ⋙ Over.forget S)).obj U) := hcover.1
  apply AffineFamilyOver.sectionsPiMap_faithfullyFlat
  · intro i
    letI := etaleFamily_map_etale S U n family i
    infer_instance
  · exact hc

/-- The Over coproduct on the actual affine étale site has the same sections
as the product of its chart rings. -/
def etaleFamily_coproductSectionsIso
    (S : Scheme.{u}) (U : AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) (n : ℕ) (family : Fin n → Over U)
    [HasCoproduct (fun i ↦ (family i).left)] :
    Γ(((toOver .etale S ⋙ Over.forget S)).obj (∐ fun i ↦ (family i).left), ⊤) ≅
      CommRingCat.of (∀ i, Γ((etaleFamily S U n family).U i, ⊤)) := by
  letI := etaleToScheme_preservesCoproduct S n (fun i ↦ (family i).left)
  exact siteCoproductSectionsIso ((toOver .etale S ⋙ Over.forget S)) U family
    (etaleFamily S U n family).isAffine

/-- The affine étale sections comparison computes as restriction to each chart. -/
@[reassoc] theorem etaleFamily_coproductSectionsIso_hom_eval
    (S : Scheme.{u}) (U : AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) (n : ℕ) (family : Fin n → Over U)
    [HasCoproduct (fun i ↦ (family i).left)] (i : Fin n) :
    (etaleFamily_coproductSectionsIso S U n family).hom ≫
      CommRingCat.ofHom (Pi.evalRingHom _ i) =
        (((toOver .etale S ⋙ Over.forget S)).map (Sigma.ι (fun j ↦ (family j).left) i)).appTop := by
  letI := etaleToScheme_preservesCoproduct S n (fun i ↦ (family i).left)
  exact siteCoproductSectionsIso_hom_eval ((toOver .etale S ⋙ Over.forget S)) U family
    (etaleFamily S U n family).isAffine i

/-- The actual Over coproduct restriction and the product restriction agree. -/
theorem etaleFamily_coproductSectionsMap_eq
    (S : Scheme.{u}) (U : AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) (n : ℕ) (family : Fin n → Over U)
    [HasCoproduct (fun i ↦ (family i).left)] :
    (etaleFamily S U n family).sectionsPiMap =
      (etaleFamily_coproductSectionsIso S U n family).hom.hom.comp
        (SheafOfModules.RingedSite.Cech.coproductSectionsMap
          (((toOver .etale S ⋙ Over.forget S)).op ⋙ Scheme.Γ) U family) := by
  letI := etaleToScheme_preservesCoproduct S n (fun i ↦ (family i).left)
  exact siteCoproductSectionsMap_eq ((toOver .etale S ⋙ Over.forget S)) U family
    (etaleFamily S U n family).isAffine

/-- Faithful flatness also holds for the actual Over coproduct restriction. -/
theorem etaleFamily_coproductSectionsMap_faithfullyFlat
    (S : Scheme.{u}) (U : AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) (n : ℕ) (family : Fin n → Over U)
    (hc : (etaleFamily S U n family).Covers)
    [HasCoproduct (fun i ↦ (family i).left)] :
    (SheafOfModules.RingedSite.Cech.coproductSectionsMap
      (((toOver .etale S ⋙ Over.forget S)).op ⋙ Scheme.Γ) U family).FaithfullyFlat := by
  letI := etaleToScheme_preservesCoproduct S n (fun i ↦ (family i).left)
  letI : IsAffine (((toOver .etale S ⋙ Over.forget S)).obj U) := (etaleFamily_isCover S U n family hc).1
  apply coproductSectionsMap_faithfullyFlat_of_flat ((toOver .etale S ⋙ Over.forget S)) U family
    (etaleFamily S U n family).isAffine
  · intro i
    letI : Etale (((toOver .etale S ⋙ Over.forget S)).map (family i).hom) :=
      etaleFamily_map_etale S U n family i
    infer_instance
  · exact hc

/-- Compatibility with the standard finite-cover interface. -/
theorem etaleFamily_sectionsPiMap_faithfullyFlat
    (S : Scheme.{u}) (U : AlgebraicGeometry.SmallStandardTopology.Affine.site .etale S) (n : ℕ) (family : Fin n → Over U)
    (hcover : StandardTopology.etale.IsCover (etaleFamily S U n family)) :
    ((etaleFamily S U n family).sectionsPiMap).FaithfullyFlat :=
  etaleFamily_sectionsPiMap_faithfullyFlat_of_covers S U n family hcover.2.1

end AlgebraicGeometry.SmallStandardTopology.Affine

namespace AlgebraicGeometry.AffineFamilyOver

/-- Apply the all-degree geometric comparison to the actual finite disjoint union of charts.
This needs affineness of the base and charts, and works without a cover assumption, including
an empty family. In the covering case `coproduct_appTop_faithfullyFlat` supplies faithful flatness
of precisely this restriction map. -/
def coproductCechTensorCoefficientsEquiv {T : Scheme.{u}} [IsAffine T]
    (F : AffineFamilyOver T) (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    (Scheme.Hom.cechTensor (Sigma.desc F.map) p ⊗[Γ(T, ⊤)] M) ≃ₗ[Γ(T, ⊤)]
      (Scheme.Hom.cechIteratedSections (Sigma.desc F.map) p ⊗[Γ(T, ⊤)] M) := by
  letI : ∀ i, IsAffine (F.U i) := F.isAffine
  exact Scheme.Hom.cechTensorCoefficientsEquiv (Sigma.desc F.map) M p

/-- For a finite affine family the comparison intertwines the actual alternating restrictions
on the iterated disjoint-union intersections with tensor unit insertions in every degree. -/
theorem coproductCechTensorCoefficientsEquiv_differential
    {T : Scheme.{u}} [IsAffine T] (F : AffineFamilyOver T)
    (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    (coproductCechTensorCoefficientsEquiv F M (p + 1)).toLinearMap ∘ₗ
        Scheme.Hom.cechTensorDifferential (Sigma.desc F.map) M p =
      Scheme.Hom.cechIteratedDifferential (Sigma.desc F.map) M p ∘ₗ
        (coproductCechTensorCoefficientsEquiv F M p).toLinearMap := by
  letI : ∀ i, IsAffine (F.U i) := F.isAffine
  exact Scheme.Hom.cechTensorCoefficientsEquiv_differential (Sigma.desc F.map) M p

end AlgebraicGeometry.AffineFamilyOver

namespace AlgebraicGeometry.AffineFamilyOver

/-- The public Amitsur terms of the actual finite scheme coproduct are sections on
its iterated intersections. The equivalence includes a recursively constructed inverse. -/
def coproductCechAmitsurCoefficientsEquiv {T : Scheme.{u}} [IsAffine T]
    (F : AffineFamilyOver T) (M : Type u) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    letI := (Sigma.desc F.map).appTop.hom.toAlgebra
    (Algebra.Amitsur.complex Γ(T, ⊤) Γ(∐ F.U, ⊤) M).X p ≃ₗ[Γ(T, ⊤)]
      (Scheme.Hom.cechIteratedSections (Sigma.desc F.map) p ⊗[Γ(T, ⊤)] M) := by
  letI : ∀ i, IsAffine (F.U i) := F.isAffine
  exact Scheme.Hom.cechAmitsurCoefficientsEquiv (Sigma.desc F.map) M p

/-- The public Amitsur differential equals alternating geometric restriction under the
finite-family equivalence, including the empty-family case. -/
theorem coproductCechAmitsurCoefficientsEquiv_differential
    {T : Scheme.{u}} [IsAffine T] (F : AffineFamilyOver T)
    (M : Type u) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    letI := (Sigma.desc F.map).appTop.hom.toAlgebra
    (coproductCechAmitsurCoefficientsEquiv F M (p + 1)).toLinearMap ∘ₗ
        ((Algebra.Amitsur.complex Γ(T, ⊤) Γ(∐ F.U, ⊤) M).d p (p + 1)).hom =
      Scheme.Hom.cechIteratedDifferential (Sigma.desc F.map) M p ∘ₗ
        (coproductCechAmitsurCoefficientsEquiv F M p).toLinearMap := by
  letI : ∀ i, IsAffine (F.U i) := F.isAffine
  exact Scheme.Hom.cechAmitsurCoefficientsEquiv_differential (Sigma.desc F.map) M p

end AlgebraicGeometry.AffineFamilyOver

namespace AlgebraicGeometry.AffineFamilyOver

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The coproduct/product sections identification respects the actual base restriction.
This supplies the algebra identification required by the public Amitsur construction. -/
def coproductSectionsAlgEquiv {T : Scheme.{u}} (F : AffineFamilyOver T) :
    letI := (Sigma.desc F.map).appTop.hom.toAlgebra
    letI := F.sectionsPiMap.toAlgebra
    Γ(∐ F.U, ⊤) ≃ₐ[Γ(T, ⊤)] (∀ i, Γ(F.U i, ⊤)) := by
  letI := (Sigma.desc F.map).appTop.hom.toAlgebra
  letI := F.sectionsPiMap.toAlgebra
  refine { F.coproductSectionsIso.commRingCatIsoToRingEquiv with commutes' := ?_ }
  intro r
  exact (congrArg (fun k ↦ k r) F.sectionsPiMap_eq).symm

/-- The arrows defining Amitsur for coproduct sections and product sections are isomorphic
by the actual sections restriction comparison. -/
def coproductSectionsArrowIso {T : Scheme.{u}} (F : AffineFamilyOver T) :
    letI := (Sigma.desc F.map).appTop.hom.toAlgebra
    letI := F.sectionsPiMap.toAlgebra
    Algebra.Amitsur.ringArrow Γ(T, ⊤) Γ(∐ F.U, ⊤) ≅
      Algebra.Amitsur.ringArrow Γ(T, ⊤) (∀ i, Γ(F.U i, ⊤)) := by
  letI := (Sigma.desc F.map).appTop.hom.toAlgebra
  letI := F.sectionsPiMap.toAlgebra
  exact Arrow.isoMk (Iso.refl _) (CommAlgCat.isoMk F.coproductSectionsAlgEquiv) (by ext)

/-- The two existing public Amitsur complexes agree under the actual finite product
of chart sections. Both maps come from functorial wide-pushout descent. -/
def coproductAmitsurProductComplexIso {T : Scheme.{u}} (F : AffineFamilyOver T)
    (M : Type u) [AddCommGroup M] [Module Γ(T, ⊤) M] :
    letI := (Sigma.desc F.map).appTop.hom.toAlgebra
    letI := F.sectionsPiMap.toAlgebra
    Algebra.Amitsur.complex Γ(T, ⊤) Γ(∐ F.U, ⊤) M ≅
      Algebra.Amitsur.complex Γ(T, ⊤) (∀ i, Γ(F.U i, ⊤)) M := by
  letI := (Sigma.desc F.map).appTop.hom.toAlgebra
  letI := F.sectionsPiMap.toAlgebra
  exact (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat Γ(T, ⊤))).mapIso
    (Functor.isoWhiskerRight
      (CosimplicialObject.cechConerve.mapIso F.coproductSectionsArrowIso)
      (Algebra.Amitsur.coefficientFunctor Γ(T, ⊤) M))

/-- All-degree bidirectional sections comparison for the actual product restriction
`sectionsPiMap`. This identifies terms of the existing public Amitsur complex. -/
def sectionsPiAmitsurCoefficientsEquiv {T : Scheme.{u}} [IsAffine T]
    (F : AffineFamilyOver T) (M : Type u) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    letI := F.sectionsPiMap.toAlgebra
    (Algebra.Amitsur.complex Γ(T, ⊤) (∀ i, Γ(F.U i, ⊤)) M).X p ≃ₗ[Γ(T, ⊤)]
      (Scheme.Hom.cechIteratedSections (Sigma.desc F.map) p ⊗[Γ(T, ⊤)] M) := by
  letI := (Sigma.desc F.map).appTop.hom.toAlgebra
  letI := F.sectionsPiMap.toAlgebra
  exact (HomologicalComplex.Hom.isoApp (F.coproductAmitsurProductComplexIso M) p).symm.toLinearEquiv ≪≫ₗ
    F.coproductCechAmitsurCoefficientsEquiv M p

/-- The finite product restriction comparison commutes with all public Amitsur differentials. -/
theorem sectionsPiAmitsurCoefficientsEquiv_differential {T : Scheme.{u}} [IsAffine T]
    (F : AffineFamilyOver T) (M : Type u) [AddCommGroup M] [Module Γ(T, ⊤) M] (p : ℕ) :
    letI := F.sectionsPiMap.toAlgebra
    (F.sectionsPiAmitsurCoefficientsEquiv M (p + 1)).toLinearMap ∘ₗ
        ((Algebra.Amitsur.complex Γ(T, ⊤) (∀ i, Γ(F.U i, ⊤)) M).d p (p + 1)).hom =
      Scheme.Hom.cechIteratedDifferential (Sigma.desc F.map) M p ∘ₗ
        (F.sectionsPiAmitsurCoefficientsEquiv M p).toLinearMap := by
  letI := (Sigma.desc F.map).appTop.hom.toAlgebra
  letI := F.sectionsPiMap.toAlgebra
  apply LinearMap.ext
  intro y
  have h := congrArg (fun k ↦ k.hom y)
    ((F.coproductAmitsurProductComplexIso M).inv.comm p (p + 1)).symm
  have hg := LinearMap.congr_fun (F.coproductCechAmitsurCoefficientsEquiv_differential M p)
    ((F.coproductAmitsurProductComplexIso M).inv.f p y)
  change F.coproductCechAmitsurCoefficientsEquiv M (p + 1)
      ((F.coproductAmitsurProductComplexIso M).inv.f (p + 1)
        (((Algebra.Amitsur.complex Γ(T, ⊤) (∀ i, Γ(F.U i, ⊤)) M).d p (p + 1)) y)) = _
  change ((F.coproductAmitsurProductComplexIso M).inv.f (p + 1))
      (((Algebra.Amitsur.complex Γ(T, ⊤) (∀ i, Γ(F.U i, ⊤)) M).d p (p + 1)) y) = _ at h
  rw [h]
  exact hg

end AlgebraicGeometry.AffineFamilyOver

namespace AlgebraicGeometry.SmallStandardTopology.Affine

open Opposite
open SheafOfModules.RingedSite.Cech

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- All degrees for the actual small affine étale site coproduct arrow. The scalar map
is the existing ringed-site `coproductSectionsMap`, and its ring is compared with the
product of chart rings by `etaleFamily_coproductSectionsIso`. No cover or nonemptiness
assumption is needed for this sections comparison. -/
def etaleFamily_amitsurCoefficientsEquiv
    (S : Scheme.{u}) (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    [HasCoproduct (fun i ↦ (family i).left)]
    (M : Type u) [AddCommGroup M]
    [Module Γ(((toOver .etale S ⋙ Over.forget S)).obj U, ⊤) M] (p : ℕ) :
    let q := (toOver .etale S ⋙ Over.forget S)
    letI : Algebra Γ(q.obj U, ⊤) Γ(q.obj (∐ fun i ↦ (family i).left), ⊤) :=
      (coproductSectionsMap (q.op ⋙ Scheme.Γ) U family).toAlgebra
    (Algebra.Amitsur.complex Γ(q.obj U, ⊤)
      Γ(q.obj (∐ fun i ↦ (family i).left), ⊤) M).X p ≃ₗ[Γ(q.obj U, ⊤)]
      (Scheme.Hom.cechIteratedSections
        (q.map (Sigma.desc (fun i ↦ (family i).hom))) p ⊗[Γ(q.obj U, ⊤)] M) := by
  let q := (toOver .etale S ⋙ Over.forget S)
  letI : IsAffine (q.obj U) := inferInstanceAs (IsAffine (Spec U.left.unop))
  letI : IsAffine (q.obj (∐ fun i ↦ (family i).left)) :=
    inferInstanceAs (IsAffine (Spec (∐ fun i ↦ (family i).left).left.unop))
  exact Scheme.Hom.cechAmitsurCoefficientsEquiv
    (q.map (Sigma.desc (fun i ↦ (family i).hom))) M p

/-- The actual affine étale coproduct comparison intertwines the public Amitsur
and geometric differentials in every degree. -/
theorem etaleFamily_amitsurCoefficientsEquiv_differential
    (S : Scheme.{u}) (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    [HasCoproduct (fun i ↦ (family i).left)]
    (M : Type u) [AddCommGroup M]
    [Module Γ(((toOver .etale S ⋙ Over.forget S)).obj U, ⊤) M] (p : ℕ) :
    let q := (toOver .etale S ⋙ Over.forget S)
    letI : Algebra Γ(q.obj U, ⊤) Γ(q.obj (∐ fun i ↦ (family i).left), ⊤) :=
      (coproductSectionsMap (q.op ⋙ Scheme.Γ) U family).toAlgebra
    (etaleFamily_amitsurCoefficientsEquiv S U n family M (p + 1)).toLinearMap ∘ₗ
        ((Algebra.Amitsur.complex Γ(q.obj U, ⊤)
          Γ(q.obj (∐ fun i ↦ (family i).left), ⊤) M).d p (p + 1)).hom =
      Scheme.Hom.cechIteratedDifferential
        (q.map (Sigma.desc (fun i ↦ (family i).hom))) M p ∘ₗ
        (etaleFamily_amitsurCoefficientsEquiv S U n family M p).toLinearMap := by
  let q := (toOver .etale S ⋙ Over.forget S)
  letI : IsAffine (q.obj U) := inferInstanceAs (IsAffine (Spec U.left.unop))
  letI : IsAffine (q.obj (∐ fun i ↦ (family i).left)) :=
    inferInstanceAs (IsAffine (Spec (∐ fun i ↦ (family i).left).left.unop))
  exact Scheme.Hom.cechAmitsurCoefficientsEquiv_differential
    (q.map (Sigma.desc (fun i ↦ (family i).hom))) M p

end AlgebraicGeometry.SmallStandardTopology.Affine

namespace AlgebraicGeometry.SmallStandardTopology.Affine

section Overlap

variable (S : Scheme.{u}) (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
  (i j : Fin n)

/-- The actual affine overlap, represented by the spectrum of its global sections. -/
def etaleFamily_overlap : site .etale S := by
  let q := toOver .etale S ⋙ Over.forget S
  let fi := q.map (family i).hom
  let fj := q.map (family j).hom
  letI : IsAffine (q.obj U) := inferInstanceAs (IsAffine (Spec U.left.unop))
  letI : IsAffine (q.obj (family i).left) := inferInstanceAs (IsAffine (Spec (family i).left.left.unop))
  letI : IsAffine (q.obj (family j).left) := inferInstanceAs (IsAffine (Spec (family j).left.left.unop))
  letI : Etale fi := etaleFamily_map_etale S U n family i
  letI : Etale fj := etaleFamily_map_etale S U n family j
  let P := pullback fi fj
  letI : IsAffine P := by infer_instance
  let b := ((toOver .etale S).obj U).hom
  have hb : Etale b := U.prop
  let d := P.isoSpec.inv ≫ pullback.fst fi fj ≫ fi ≫ b
  have h1 : Etale (fi ≫ b) :=
    MorphismProperty.comp_mem (@Etale) _ _ (by infer_instance) hb
  have h2 : Etale (pullback.fst fi fj ≫ fi ≫ b) :=
    MorphismProperty.comp_mem (@Etale) _ _ (by infer_instance) h1
  letI : Etale d :=
    MorphismProperty.comp_mem (@Etale) _ _ (by infer_instance) h2
  exact Scheme.AffineEtale.mk d

/-- First projection of the specified affine overlap. -/
def etaleFamily_overlap_first : etaleFamily_overlap S U n family i j ⟶ (family i).left := by
  let q := toOver .etale S ⋙ Over.forget S
  let fi := q.map (family i).hom
  let fj := q.map (family j).hom
  letI : IsAffine (q.obj U) := inferInstanceAs (IsAffine (Spec U.left.unop))
  letI : IsAffine (q.obj (family i).left) := inferInstanceAs (IsAffine (Spec (family i).left.left.unop))
  letI : IsAffine (q.obj (family j).left) := inferInstanceAs (IsAffine (Spec (family j).left.left.unop))
  let P := pullback fi fj
  letI : IsAffine P := by infer_instance
  refine MorphismProperty.CostructuredArrow.homMk
    (Scheme.Spec.preimage (P.isoSpec.inv ≫ pullback.fst fi fj)) trivial ?_
  rw [Scheme.Spec.map_preimage]
  change (P.isoSpec.inv ≫ pullback.fst fi fj) ≫ ((toOver .etale S).obj (family i).left).hom = _
  rw [show ((toOver .etale S).obj (family i).left).hom = fi ≫ ((toOver .etale S).obj U).hom from
    (((toOver .etale S).map (family i).hom).w).symm]
  simp only [Category.assoc]
  rfl

/-- Second projection of the specified affine overlap. -/
def etaleFamily_overlap_second : etaleFamily_overlap S U n family i j ⟶ (family j).left := by
  let q := toOver .etale S ⋙ Over.forget S
  let fi := q.map (family i).hom
  let fj := q.map (family j).hom
  letI : IsAffine (q.obj U) := inferInstanceAs (IsAffine (Spec U.left.unop))
  letI : IsAffine (q.obj (family i).left) := inferInstanceAs (IsAffine (Spec (family i).left.left.unop))
  letI : IsAffine (q.obj (family j).left) := inferInstanceAs (IsAffine (Spec (family j).left.left.unop))
  let P := pullback fi fj
  letI : IsAffine P := by infer_instance
  let b := ((toOver .etale S).obj U).hom
  refine MorphismProperty.CostructuredArrow.homMk
    (Scheme.Spec.preimage (P.isoSpec.inv ≫ pullback.snd fi fj)) trivial ?_
  rw [Scheme.Spec.map_preimage]
  change (P.isoSpec.inv ≫ pullback.snd fi fj) ≫ ((toOver .etale S).obj (family j).left).hom = _
  rw [show ((toOver .etale S).obj (family j).left).hom = fj ≫ b from
    (((toOver .etale S).map (family j).hom).w).symm]
  change (P.isoSpec.inv ≫ pullback.snd fi fj) ≫ (fj ≫ b) =
    P.isoSpec.inv ≫ pullback.fst fi fj ≫ fi ≫ b
  rw [Category.assoc]
  exact congrArg (fun k ↦ P.isoSpec.inv ≫ k)
    ((pullback.condition_assoc (f := fi) (g := fj) b).symm)

local instance overlapBaseAffine : IsAffine ((toOver .etale S ⋙ Over.forget S).obj U) :=
  inferInstanceAs (IsAffine (Spec U.left.unop))
local instance overlapChartAffine (k : Fin n) : IsAffine ((etaleFamily S U n family).U k) :=
  (etaleFamily S U n family).isAffine k

@[simp] theorem etaleFamily_overlap_toScheme_first :
    (toOver .etale S ⋙ Over.forget S).map (etaleFamily_overlap_first S U n family i j) =
      (pullback ((etaleFamily S U n family).map i) ((etaleFamily S U n family).map j)).isoSpec.inv ≫
        pullback.fst ((etaleFamily S U n family).map i) ((etaleFamily S U n family).map j) := by
  change Scheme.Spec.map (Scheme.Spec.preimage _) = _
  exact Functor.map_preimage _ _

@[simp] theorem etaleFamily_overlap_toScheme_second :
    (toOver .etale S ⋙ Over.forget S).map (etaleFamily_overlap_second S U n family i j) =
      (pullback ((etaleFamily S U n family).map i) ((etaleFamily S U n family).map j)).isoSpec.inv ≫
        pullback.snd ((etaleFamily S U n family).map i) ((etaleFamily S U n family).map j) := by
  change Scheme.Spec.map (Scheme.Spec.preimage _) = _
  exact Functor.map_preimage _ _

/-- Both actual site projections have the same composite to the base chart. -/
theorem etaleFamily_overlap_condition :
    etaleFamily_overlap_first S U n family i j ≫ (family i).hom =
      etaleFamily_overlap_second S U n family i j ≫ (family j).hom := by
  let q := toOver .etale S ⋙ Over.forget S
  letI : q.Faithful := inferInstanceAs
    (((Scheme.AffineEtale.Spec S ⋙ Scheme.Etale.forget S) ⋙ Over.forget S).Faithful)
  apply q.map_injective
  rw [Functor.map_comp, Functor.map_comp,
    etaleFamily_overlap_toScheme_first, etaleFamily_overlap_toScheme_second]
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k ↦
      (pullback ((etaleFamily S U n family).map i)
        ((etaleFamily S U n family).map j)).isoSpec.inv ≫ k)
      (pullback.condition (f := (etaleFamily S U n family).map i)
        (g := (etaleFamily S U n family).map j))).trans (Category.assoc _ _ _).symm)

end Overlap

/-- The scheme pullback underlying a pairwise affine étale overlap is affine.
This is a theorem, so its use does not register any new global instance. -/
theorem etaleFamily_overlap_isAffine
    (S : Scheme.{u}) (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    (i j : Fin n) :
    IsAffine (pullback
      ((toOver .etale S ⋙ Over.forget S).map (family i).hom)
      ((toOver .etale S ⋙ Over.forget S).map (family j).hom)) := by
  let q := toOver .etale S ⋙ Over.forget S
  letI : IsAffine (q.obj U) := inferInstanceAs (IsAffine (Spec U.left.unop))
  letI : IsAffine (q.obj (family i).left) :=
    inferInstanceAs (IsAffine (Spec (family i).left.left.unop))
  letI : IsAffine (q.obj (family j).left) :=
    inferInstanceAs (IsAffine (Spec (family j).left.left.unop))
  infer_instance

/-- The first site projection is the actual first scheme projection,
precomposed with the canonical affine presentation. -/
@[simp] theorem etaleFamily_overlap_first_toScheme
    (S : Scheme.{u}) (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    (i j : Fin n) :
    let q := toOver .etale S ⋙ Over.forget S
    let fi := q.map (family i).hom
    let fj := q.map (family j).hom
    letI := etaleFamily_overlap_isAffine S U n family i j
    q.map (etaleFamily_overlap_first S U n family i j) =
      (pullback fi fj).isoSpec.inv ≫ pullback.fst fi fj := by
  dsimp only
  change Scheme.Spec.map (Scheme.Spec.preimage _) = _
  exact Scheme.Spec.map_preimage _

/-- The second site projection is the actual second scheme projection,
precomposed with the same canonical affine presentation. -/
@[simp] theorem etaleFamily_overlap_second_toScheme
    (S : Scheme.{u}) (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    (i j : Fin n) :
    let q := toOver .etale S ⋙ Over.forget S
    let fi := q.map (family i).hom
    let fj := q.map (family j).hom
    letI := etaleFamily_overlap_isAffine S U n family i j
    q.map (etaleFamily_overlap_second S U n family i j) =
      (pullback fi fj).isoSpec.inv ≫ pullback.snd fi fj := by
  dsimp only
  change Scheme.Spec.map (Scheme.Spec.preimage _) = _
  exact Scheme.Spec.map_preimage _


end AlgebraicGeometry.SmallStandardTopology.Affine

namespace AlgebraicGeometry.AffineFamilyOver

variable {T : Scheme.{u}} [IsAffine T] (D : AffineFamilyOver T)
local instance chartAlgebra' (i : Fin D.n) : Algebra Γ(T, ⊤) Γ(D.U i, ⊤) :=
  (D.map i).appTop.hom.toAlgebra
local instance overlapAlgebra' (i j : Fin D.n) :
    Algebra Γ(T, ⊤) Γ(pullback (D.map i) (D.map j), ⊤) :=
  (pullback.fst (D.map i) (D.map j) ≫ D.map i).appTop.hom.toAlgebra
variable (M : Type v) [AddCommGroup M] [Module Γ(T, ⊤) M]

/-- Coefficient restriction along the first scheme projection. -/
def cechRestrictFirst (i j : Fin D.n) :
    Γ(D.U i, ⊤) ⊗[Γ(T, ⊤)] M →ₗ[Γ(T, ⊤)]
      Γ(pullback (D.map i) (D.map j), ⊤) ⊗[Γ(T, ⊤)] M :=
  TensorProduct.map
    ({ (pullback.fst (D.map i) (D.map j)).appTop.hom with
        commutes' := fun _ ↦ rfl } :
      Γ(D.U i, ⊤) →ₐ[Γ(T, ⊤)] Γ(pullback (D.map i) (D.map j), ⊤)).toLinearMap
    LinearMap.id

/-- Coefficient restriction along the second scheme projection, using the common base map. -/
def cechRestrictSecond (i j : Fin D.n) :
    Γ(D.U j, ⊤) ⊗[Γ(T, ⊤)] M →ₗ[Γ(T, ⊤)]
      Γ(pullback (D.map i) (D.map j), ⊤) ⊗[Γ(T, ⊤)] M :=
  TensorProduct.map
    ({ (pullback.snd (D.map i) (D.map j)).appTop.hom with
        commutes' := fun r ↦ congrArg (fun f ↦ f.appTop r)
          (pullback.condition (f := D.map i) (g := D.map j)).symm } :
      Γ(D.U j, ⊤) →ₐ[Γ(T, ⊤)] Γ(pullback (D.map i) (D.map j), ⊤)).toLinearMap
    LinearMap.id

/-- The difference formula for arbitrary chart tensor tuples. -/
theorem cechDifference_apply (x : ∀ i, Γ(D.U i, ⊤) ⊗[Γ(T, ⊤)] M) (i j : Fin D.n) :
    D.cechDifference M x i j =
      D.cechRestrictFirst M i j (x i) - D.cechRestrictSecond M i j (x j) := by
  obtain ⟨z, rfl⟩ := (D.cechZeroEquiv M).surjective x
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    rw [D.cechDifference_tmul]
    exact TensorProduct.sub_tmul _ _ _
  | add x y hx hy =>
    simp only [map_add, LinearEquiv.map_add, Pi.add_apply] at *
    rw [hx, hy]
    abel

/-- Compatible coefficient sections on a finite flat affine cover glue uniquely.
The compatibility is expressed using the actual two scheme projections, rather
than the transported Amitsur differential. No nonemptiness assumption is needed. -/
theorem existsUnique_of_cechRestrict_eq
    (hf : ∀ i, Flat (D.map i)) (hc : D.Covers)
    (x : ∀ i, Γ(D.U i, ⊤) ⊗[Γ(T, ⊤)] M)
    (hx : ∀ i j, D.cechRestrictFirst M i j (x i) =
      D.cechRestrictSecond M i j (x j)) :
    ∃! m : M, ∀ i, (1 : Γ(D.U i, ⊤)) ⊗ₜ[Γ(T, ⊤)] m = x i := by
  have hz : D.cechDifference M x = 0 := by
    ext i j
    rw [D.cechDifference_apply, hx i j, sub_self]
    rfl
  obtain ⟨m, hm⟩ := (D.cechAugmentation_exact M hf hc x).mp hz
  refine ⟨m, fun i ↦ congrFun hm i, ?_⟩
  intro m' hm'
  apply D.cechAugmentation_injective M hf hc
  exact (funext hm').trans hm.symm

/-- Arbitrary-rank free coefficients satisfy finite-cover descent. The glued
coefficient vector is a `Finsupp`, so has finite support even when `I` is infinite.
This also includes an empty cover of an empty target. -/
theorem existsUnique_freeCoefficients_of_cechRestrict_eq
    (I : Type v) (hf : ∀ i, Flat (D.map i)) (hc : D.Covers)
    (x : ∀ i, Γ(D.U i, ⊤) ⊗[Γ(T, ⊤)] (I →₀ Γ(T, ⊤)))
    (hx : ∀ i j, D.cechRestrictFirst (I →₀ Γ(T, ⊤)) i j (x i) =
      D.cechRestrictSecond (I →₀ Γ(T, ⊤)) i j (x j)) :
    ∃! m : I →₀ Γ(T, ⊤), ∀ i,
      (1 : Γ(D.U i, ⊤)) ⊗ₜ[Γ(T, ⊤)] m = x i :=
  D.existsUnique_of_cechRestrict_eq (I →₀ Γ(T, ⊤)) hf hc x hx

/-- Pointwise free modules glue on a finite flat affine cover, for an arbitrary
index type. Both matching and restriction are the actual coefficientwise maps
on global functions. Finite support of the descended vector follows from
coefficient descent, without a finiteness assumption on the rank. -/
theorem existsUnique_finsupp_of_compatible
    (I : Type v) (hf : ∀ i, Flat (D.map i)) (hc : D.Covers)
    (x : ∀ i, I →₀ Γ(D.U i, ⊤))
    (hx : ∀ i j k,
      (pullback.fst (D.map i) (D.map j)).appTop (x i k) =
        (pullback.snd (D.map i) (D.map j)).appTop (x j k)) :
    ∃! m : I →₀ Γ(T, ⊤), ∀ i k, (D.map i).appTop (m k) = x i k := by
  classical
  let e (i : Fin D.n) := TensorProduct.finsuppScalarRight Γ(T, ⊤) Γ(T, ⊤)
    Γ(D.U i, ⊤) I
  have hmatch : ∀ i j,
      D.cechRestrictFirst (I →₀ Γ(T, ⊤)) i j ((e i).symm (x i)) =
        D.cechRestrictSecond (I →₀ Γ(T, ⊤)) i j ((e j).symm (x j)) := by
    intro i j
    apply (TensorProduct.finsuppScalarRight Γ(T, ⊤) Γ(T, ⊤)
      Γ(pullback (D.map i) (D.map j), ⊤) I).injective
    simp only [cechRestrictFirst, cechRestrictSecond,
      Algebra.Amitsur.finsuppScalarRight_naturality]
    ext k
    change (pullback.fst (D.map i) (D.map j)).appTop
        ((e i) ((e i).symm (x i)) k) =
      (pullback.snd (D.map i) (D.map j)).appTop
        ((e j) ((e j).symm (x j)) k)
    simpa only [LinearEquiv.apply_symm_apply] using hx i j k
  obtain ⟨m, hm, hu⟩ := D.existsUnique_freeCoefficients_of_cechRestrict_eq I hf hc
    (fun i ↦ (e i).symm (x i)) hmatch
  refine ⟨m, ?_, ?_⟩
  · intro i k
    have h := congrArg (fun z ↦ e i z k) (hm i)
    simp only [e, TensorProduct.finsuppScalarRight_apply_tmul_apply,
      LinearEquiv.apply_symm_apply] at h
    change (D.map i).appTop (m k) * 1 = x i k at h
    simpa only [mul_one] using h
  · intro m' hm'
    apply hu m'
    intro i
    apply (e i).injective
    ext k
    simp only [e, TensorProduct.finsuppScalarRight_apply_tmul_apply,
      LinearEquiv.apply_symm_apply]
    change (D.map i).appTop (m' k) * 1 = x i k
    simpa only [mul_one] using hm' i k

end AlgebraicGeometry.AffineFamilyOver

namespace AlgebraicGeometry.SmallStandardTopology.Affine

/-- Unique coefficient gluing for actual finite small affine étale covers.
Only joint surjectivity is an input: flatness comes from the site arrows. -/
theorem etaleFamily_existsUnique_of_cechRestrict_eq
    (S : Scheme.{u}) (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    (hc : (etaleFamily S U n family).Covers)
    (M : Type v) [AddCommGroup M] [Module Γ((toScheme .etale S).obj U, ⊤) M] :
    let D := etaleFamily S U n family
    letI (i : Fin n) : Algebra Γ((toScheme .etale S).obj U, ⊤) Γ(D.U i, ⊤) :=
      (D.map i).appTop.hom.toAlgebra
    ∀ (x : ∀ i, Γ(D.U i, ⊤) ⊗[Γ((toScheme .etale S).obj U, ⊤)] M),
      (∀ i j, D.cechRestrictFirst M i j (x i) = D.cechRestrictSecond M i j (x j)) →
      ∃! m : M, ∀ i, (1 : Γ(D.U i, ⊤)) ⊗ₜ[Γ((toScheme .etale S).obj U, ⊤)] m = x i := by
  letI : IsAffine ((toScheme .etale S).obj U) :=
    inferInstanceAs (IsAffine (Spec U.left.unop))
  intro x hx
  apply AffineFamilyOver.existsUnique_of_cechRestrict_eq
  · intro i
    letI := etaleFamily_map_etale S U n family i
    infer_instance
  · exact hc

/-- Constant-index pointwise free sections glue on actual finite affine étale
covers, including the empty family. The rank need not be finite. -/
theorem etaleFamily_existsUnique_finsupp_of_compatible
    (S : Scheme.{u}) (U : site .etale S) (n : ℕ) (family : Fin n → Over U)
    (hc : (etaleFamily S U n family).Covers) (I : Type v)
    (x : ∀ i, I →₀ Γ((toScheme .etale S).obj (family i).left, ⊤))
    (hx : ∀ i j k,
      (pullback.fst ((toScheme .etale S).map (family i).hom)
        ((toScheme .etale S).map (family j).hom)).appTop (x i k) =
      (pullback.snd ((toScheme .etale S).map (family i).hom)
        ((toScheme .etale S).map (family j).hom)).appTop (x j k)) :
    ∃! m : I →₀ Γ((toScheme .etale S).obj U, ⊤), ∀ i k,
      ((toScheme .etale S).map (family i).hom).appTop (m k) = x i k := by
  letI : IsAffine ((toScheme .etale S).obj U) :=
    inferInstanceAs (IsAffine (Spec U.left.unop))
  apply (etaleFamily S U n family).existsUnique_finsupp_of_compatible I ?_ hc x hx
  intro i
  letI := etaleFamily_map_etale S U n family i
  infer_instance

/-- The same concrete gluing statement for a finite family in an actual slice.
Forgetting its fixed map to `U` gives a family over `V.left`; no equivalence of
sites or quasi-coherence criterion enters the proof. -/
theorem etaleOverFamily_existsUnique_finsupp_of_compatible
    (S : Scheme.{u}) (U : site .etale S) (V : Over U)
    (n : ℕ) (family : Fin n → Over V)
    (hc : (etaleFamily S V.left n
      (fun i ↦ (Over.post (Over.forget U)).obj (family i))).Covers) (I : Type v)
    (x : ∀ i, I →₀ Γ((toScheme .etale S).obj (family i).left.left, ⊤))
    (hx : ∀ i j k,
      (pullback.fst ((toScheme .etale S).map (family i).hom.left)
        ((toScheme .etale S).map (family j).hom.left)).appTop (x i k) =
      (pullback.snd ((toScheme .etale S).map (family i).hom.left)
        ((toScheme .etale S).map (family j).hom.left)).appTop (x j k)) :
    ∃! m : I →₀ Γ((toScheme .etale S).obj V.left, ⊤), ∀ i k,
      ((toScheme .etale S).map (family i).hom.left).appTop (m k) = x i k :=
  etaleFamily_existsUnique_finsupp_of_compatible S V.left n
    (fun i ↦ (Over.post (Over.forget U)).obj (family i)) hc I x hx

end AlgebraicGeometry.SmallStandardTopology.Affine
