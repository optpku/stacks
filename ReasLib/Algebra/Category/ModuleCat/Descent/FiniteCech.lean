module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# Finite faithfully flat Čech data for modules

The extension ring below is the actual product of a finite family of commutative
algebras.  Its module structure is the canonical one induced by the product
algebra; no second, potentially inconsistent, extension module is stored.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

namespace ModuleCat
namespace FiniteCech

universe u

/-- The actual product algebra belonging to a finite family. -/
abbrev product (ι : Type u) (B : ι → Type u) : Type u := ∀ i, B i

/-- The canonical ring map from the base into the product of a family. -/
def productAlgebraMap (A : Type u) [CommRing A] (ι : Type u)
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] :
    A →+* product ι B :=
  RingHom.pi (fun i ↦ algebraMap A (B i))

@[simp]
theorem productAlgebraMap_apply (A : Type u) [CommRing A] (ι : Type u)
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (a : A) (i : ι) :
    productAlgebraMap A ι B a i = algebraMap A (B i) a := rfl

/-- The product algebra uses the component algebra maps, hence its module is
exactly `Algebra.toModule` for this same scalar action. -/
instance productAlgebra (A : Type u) [CommRing A] (ι : Type u)
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] :
    Algebra A (product ι B) :=
  (productAlgebraMap A ι B).toAlgebra

/-- The scalar action used below is explicitly the module underlying the
product algebra.  This takes precedence over the componentwise `Pi.module`.
-/
instance (priority := 1000) productModule (A : Type u) [CommRing A] (ι : Type u)
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] :
    Module A (product ι B) :=
  @Algebra.toModule A (product ι B) _ _ (productAlgebra A ι B)

/-- A finite family of commutative `A`-algebras and its explicit faithfully-flat
product-module witness. -/
structure Cover (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] where
  faithfullyFlat : Module.FaithfullyFlat A (product ι B)

section Family

/-- The tensor extension of an actual `A`-module by the product algebra. -/
abbrev tensorExtension (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (M : Type u) [AddCommGroup M] [Module A M] : Type u :=
  product ι B ⊗[A] M

/-- The degree-one tensor overlap. -/
abbrev tensorOverlap (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] : Type u :=
  product ι B ⊗[A] product ι B

/-- Coefficients on the degree-one overlap. -/
abbrev tensorOverlapWith (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (M : Type u) [AddCommGroup M] [Module A M] : Type u :=
  tensorOverlap A ι B ⊗[A] M

/-- The Čech augmentation `m ↦ 1 ⊗ m`. -/
def augmentation (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (M : Type u) [AddCommGroup M] [Module A M] :
    M →ₗ[A] tensorExtension A ι B M :=
  TensorProduct.mk A (product ι B) M 1

/-- The first Čech difference `b ⊗ m ↦ (b ⊗ 1 - 1 ⊗ b) ⊗ m`. -/
def difference (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (M : Type u) [AddCommGroup M] [Module A M] :
    tensorExtension A ι B M →ₗ[A] tensorOverlapWith A ι B M :=
  (Algebra.TensorProduct.includeLeftSubRight A (product ι B)).rTensor M

@[simp]
theorem augmentation_apply (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (M : Type u) [AddCommGroup M] [Module A M] (m : M) :
    augmentation A ι B M m = (1 : product ι B) ⊗ₜ[A] m := rfl

@[simp]
theorem difference_tmul (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (M : Type u) [AddCommGroup M] [Module A M]
    (b : product ι B) (m : M) :
    difference A ι B M (b ⊗ₜ[A] m) =
      (b ⊗ₜ[A] (1 : product ι B) - (1 : product ι B) ⊗ₜ[A] b) ⊗ₜ[A] m := by
  exact LinearMap.rTensor_tmul M
    (Algebra.TensorProduct.includeLeftSubRight A (product ι B)) m b

/-- The augmentation and difference form a complex. -/
theorem difference_comp_augmentation (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (M : Type u) [AddCommGroup M] [Module A M] :
    (difference A ι B M).comp (augmentation A ι B M) = 0 := by
  ext m
  simp [difference, augmentation, Algebra.TensorProduct.includeLeftSubRight_apply]

/-- The degree-zero Čech short complex for the actual product extension. -/
def cech (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (M : Type u) [AddCommGroup M] [Module A M] :
    ShortComplex (ModuleCat A) :=
  ShortComplex.moduleCatMk (augmentation A ι B M) (difference A ι B M)
    (difference_comp_augmentation A ι B M)

@[simp]
theorem cech_f (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (M : Type u) [AddCommGroup M] [Module A M] :
    (cech A ι B M).f.hom = augmentation A ι B M := rfl

@[simp]
theorem cech_g (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (M : Type u) [AddCommGroup M] [Module A M] :
    (cech A ι B M).g.hom = difference A ι B M := rfl

namespace Cover

/-- Scalar extension of a linear map by the actual product algebra. -/
def tensorMap (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (f : M →ₗ[A] N) :
    (product ι B ⊗[A] M) →ₗ[product ι B] (product ι B ⊗[A] N) :=
  f.baseChange (product ι B)

@[simp]
theorem tensorMap_tmul (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (f : M →ₗ[A] N) (b : product ι B) (m : M) :
    tensorMap A ι B f (b ⊗ₜ[A] m) = b ⊗ₜ[A] f m :=
  LinearMap.baseChange_tmul f _ _

/-- Apply the actual tensor extension `B ⊗[A] -` to a short complex. -/
def tensorShortComplex (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (S : ShortComplex (ModuleCat A)) :
    ShortComplex (ModuleCat (product ι B)) :=
  ShortComplex.moduleCatMk (tensorMap A ι B S.f.hom) (tensorMap A ι B S.g.hom) (by
    dsimp [tensorMap]
    have hzero : S.g.hom.comp S.f.hom = 0 := by
      ext x
      exact S.zero_apply x
    rw [← LinearMap.baseChange_comp, hzero, LinearMap.baseChange_zero])

@[simp]
theorem tensorShortComplex_f (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (S : ShortComplex (ModuleCat A)) :
    (tensorShortComplex A ι B S).f.hom = tensorMap A ι B S.f.hom := rfl

@[simp]
theorem tensorShortComplex_g (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (S : ShortComplex (ModuleCat A)) :
    (tensorShortComplex A ι B S).g.hom = tensorMap A ι B S.g.hom := rfl

/-- Exactness of the actual tensor-extended complex reflects exactness of the
original complex by `Module.FaithfullyFlat.lTensor_reflects_exact`. -/
theorem exact_of_tensor_exact (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (S : ShortComplex (ModuleCat A)) (C : Cover A ι B)
    (hS : (tensorShortComplex A ι B S).Exact) : S.Exact := by
  letI : Module.FaithfullyFlat A (product ι B) := C.faithfullyFlat
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
  have hS' : Function.Exact (tensorMap A ι B S.f.hom) (tensorMap A ι B S.g.hom) := hS
  apply Module.FaithfullyFlat.lTensor_reflects_exact A (product ι B)
      S.f.hom S.g.hom
  simpa only [tensorMap, LinearMap.baseChange_eq_ltensor] using hS'

/-- Epi-ness of the actual tensor-extended final arrow reflects surjectivity by
`Module.FaithfullyFlat.lTensor_surjective_iff_surjective`. -/
theorem epi_of_tensor_epi (A : Type u) [CommRing A] (ι : Type u) [Fintype ι]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (S : ShortComplex (ModuleCat A)) (C : Cover A ι B)
    [Epi (tensorShortComplex A ι B S).g] : Epi S.g := by
  letI : Module.FaithfullyFlat A (product ι B) := C.faithfullyFlat
  rw [ModuleCat.epi_iff_surjective]
  apply (Module.FaithfullyFlat.lTensor_surjective_iff_surjective A
    (product ι B) S.g.hom).mp
  have hsurj : Function.Surjective (tensorMap A ι B S.g.hom) :=
    (ModuleCat.epi_iff_surjective (tensorShortComplex A ι B S).g).mp inferInstance
  simpa only [tensorMap, LinearMap.baseChange_eq_ltensor] using hsurj

/-- Exactness and the final epimorphism both descend from the actual tensor
extension. -/
theorem exact_and_epi_of_tensor_exact_and_epi (A : Type u) [CommRing A]
    (ι : Type u) [Fintype ι] (B : ι → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (S : ShortComplex (ModuleCat A)) (C : Cover A ι B)
    (hS : (tensorShortComplex A ι B S).Exact)
    [Epi (tensorShortComplex A ι B S).g] : S.Exact ∧ Epi S.g :=
  ⟨exact_of_tensor_exact A ι B S C hS, epi_of_tensor_epi A ι B S C⟩

/-- The actual cokernel universal property on the base complex, obtained from
the reflected exactness and reflected epimorphism. -/
noncomputable def cokernel_of_tensor_exact_and_epi (A : Type u) [CommRing A]
    (ι : Type u) [Fintype ι] (B : ι → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (S : ShortComplex (ModuleCat A)) (C : Cover A ι B)
    (hS : (tensorShortComplex A ι B S).Exact)
    [Epi (tensorShortComplex A ι B S).g] :
    IsColimit (CokernelCofork.ofπ S.g S.zero) := by
  letI : Epi S.g := epi_of_tensor_epi A ι B S C
  exact (exact_of_tensor_exact A ι B S C hS).gIsCokernel

/-- The same universal property exposed as an existence proposition. -/
theorem exists_cokernel_of_tensor_exact_and_epi (A : Type u) [CommRing A]
    (ι : Type u) [Fintype ι] (B : ι → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (S : ShortComplex (ModuleCat A)) (C : Cover A ι B)
    (hS : (tensorShortComplex A ι B S).Exact)
    [Epi (tensorShortComplex A ι B S).g] :
    Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero)) :=
  ⟨cokernel_of_tensor_exact_and_epi A ι B S C hS⟩

end Cover

end Family

end FiniteCech
end ModuleCat
