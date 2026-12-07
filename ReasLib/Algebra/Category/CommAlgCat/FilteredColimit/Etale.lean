module

public import ReasLib.Algebra.Category.CommAlgCat.FilteredColimit
public import ReasLib.Algebra.Category.CommAlgCat.FilteredColimit.FinitePresentation
public import ReasLib.Algebra.Category.CommAlgCat.FilteredColimit.Tensor
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Étale maps after filtered-colimit base change

This categorical leaf owns the arbitrary filtered-diagram form of étale
descent; preorder-indexed direct-limit specializations live in sibling leaves.

@stack 07RI
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

universe u v

namespace CommAlgCat.FilteredColimit.Etale

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {A : Type u} [CommRing A]
variable {J : Type v} [SmallCategory J] [IsFiltered J]
variable (F : J ⥤ CommAlgCat.{u} A) [HasColimit F]
variable {B C : Type u} [CommRing B] [CommRing C]
variable [Algebra A B] [Algebra A C]

/-- Stacks tag `07RI`: étaleness of the base change of a finitely presented
algebra map to a filtered colimit is witnessed at one diagram object.
The forgetful functor must preserve this colimit, so that it is also the
filtered colimit of the underlying types. This holds, in particular, when
`UnivLE.{v, u}`. -/
@[stacks 07RI "etale filtered-colimit descent"]
theorem exists_stage
    [PreservesColimit F (forget (CommAlgCat.{u} A))]
    (φ : B →ₐ[A] C) (hfinitePresentation : φ.FinitePresentation)
    (hetale : (Algebra.TensorProduct.map φ (AlgHom.id A (colimit F : CommAlgCat.{u} A))).Etale) :
    ∃ j : J, (Algebra.TensorProduct.map φ (AlgHom.id A (F.obj j))).Etale := by
  classical
  letI : Algebra B C := φ.toRingHom.toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  letI : Algebra.FinitePresentation B C := hfinitePresentation
  obtain ⟨n, m, ⟨P⟩⟩ := Algebra.Presentation.exists_presentation_fin B C
  let q (T : Type u) [CommRing T] [Algebra A T] : Fin m → MvPolynomial (Fin n) (B ⊗[A] T) :=
    fun a ↦ MvPolynomial.map (algebraMap B (B ⊗[A] T)) (P.relation a)
  let Q (T : Type u) [CommRing T] [Algebra A T] :=
    MvPolynomial (Fin n) (B ⊗[A] T) ⧸ Ideal.span (Set.range (q T))
  let L : CommAlgCat.{u} A := colimit F
  let c := colimit.cocone F
  let D := Tensor.diagram F B
  let d := Tensor.cocone F c B
  let hd := Tensor.coconeIsColimit F c (colimit.isColimit F) B
  letI := Tensor.preservesCarrier F c (colimit.isColimit F) B
  let ρ (i : J) : B ⊗[A] F.obj i →+* B ⊗[A] L := (d.ι.app i).hom.toRingHom
  let τ {i j : J} (f : i ⟶ j) : B ⊗[A] F.obj i →+* B ⊗[A] F.obj j :=
    (D.map f).hom.toRingHom
  have hq (i : J) (a : Fin m) :
      MvPolynomial.map (ρ i) (q (F.obj i) a) = q L a := by
    ext z
    simp only [q, MvPolynomial.coeff_map]
    change Algebra.TensorProduct.map (AlgHom.id A B) (c.ι.app i).hom
        (MvPolynomial.coeff z (P.relation a) ⊗ₜ[A] (1 : F.obj i)) =
      MvPolynomial.coeff z (P.relation a) ⊗ₜ[A] (1 : L)
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  have hqt {i j : J} (f : i ⟶ j) (a : Fin m) :
      MvPolynomial.map (τ f) (q (F.obj i) a) = q (F.obj j) a := by
    ext z
    simp only [q, MvPolynomial.coeff_map]
    change Algebra.TensorProduct.map (AlgHom.id A B) (F.map f).hom
        (MvPolynomial.coeff z (P.relation a) ⊗ₜ[A] (1 : F.obj i)) =
      MvPolynomial.coeff z (P.relation a) ⊗ₜ[A] (1 : F.obj j)
    simp
  have hφ : IsScalarTower.toAlgHom A B C = φ := by
    ext b
    rfl
  have hQ : Algebra.Etale (B ⊗[A] L) (Q L) := by
    letI : Algebra (B ⊗[A] L) (C ⊗[A] L) :=
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C)
        (AlgHom.id A L)).toRingHom.toAlgebra
    letI : Algebra.Etale (B ⊗[A] L) (C ⊗[A] L) := by
      change (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A L)).Etale
      rw [hφ]
      exact hetale
    exact Algebra.Etale.of_equiv (P.tensorPolynomialQuotientEquivOver L).symm
  letI := hQ
  let Pinf : Algebra.Presentation (B ⊗[A] L) (Q L) (Fin n) (Fin m) :=
    Algebra.Presentation.naive
  obtain ⟨ξ, hξ⟩ := KaehlerDifferential.Conormal.exists_polynomialInverse Pinf
  change KaehlerDifferential.Conormal.PolynomialInverse (q L) ξ at hξ
  obtain ⟨i⟩ := (show Nonempty J from IsFiltered.nonempty)
  obtain ⟨j, f, ξj, hξj⟩ := FinitePresentation.exists_polynomialInverse D d hd
    (q (F.obj i)) ξ (by
      change KaehlerDifferential.Conormal.PolynomialInverse
        (fun a ↦ MvPolynomial.map (ρ i) (q (F.obj i) a)) ξ
      simpa only [hq] using hξ)
  have hξj' : KaehlerDifferential.Conormal.PolynomialInverse (q (F.obj j)) ξj := by
    change KaehlerDifferential.Conormal.PolynomialInverse
      (fun a ↦ MvPolynomial.map (τ f) (q (F.obj i) a)) ξj at hξj
    simpa only [hqt] using hξj
  let Pj : Algebra.Presentation (B ⊗[A] F.obj j) (Q (F.obj j)) (Fin n) (Fin m) :=
    Algebra.Presentation.naive
  letI : Algebra.FormallyEtale (B ⊗[A] F.obj j) (Q (F.obj j)) :=
    KaehlerDifferential.Conormal.formallyEtale_of_polynomialInverse Pj hξj'
  letI : Algebra.FinitePresentation (B ⊗[A] F.obj j) (Q (F.obj j)) :=
    Pj.finitePresentation_of_isFinite
  letI : Algebra.Etale (B ⊗[A] F.obj j) (Q (F.obj j)) := ⟨inferInstance, inferInstance⟩
  refine ⟨j, ?_⟩
  letI : Algebra (B ⊗[A] F.obj j) (C ⊗[A] F.obj j) :=
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C)
      (AlgHom.id A (F.obj j))).toRingHom.toAlgebra
  have hj : Algebra.Etale (B ⊗[A] F.obj j) (C ⊗[A] F.obj j) :=
    Algebra.Etale.of_equiv (P.tensorPolynomialQuotientEquivOver (F.obj j))
  change (Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C)
    (AlgHom.id A (F.obj j))).Etale at hj
  rwa [hφ] at hj

end CommAlgCat.FilteredColimit.Etale
