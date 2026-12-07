module

public import ReasLib.RingTheory.QuasiFinite.FiniteType
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import ReasLib.RingTheory.RingHom.Fiber.Local
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Quasi-finiteness under base change

This leaf records the pointwise and global base-change criteria behind the
standard stability theorem for quasi-finite ring maps.

@stack 00PP
@stack 00PN
-/

universe u v w x

open TensorProduct
open Algebra.TensorProduct

namespace Algebra.QuasiFiniteAt

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {A : Type w} [CommRing A] [Algebra R A]

/-- Over fields, the right tensor inclusion has an open map on spectra. Thus an isolated
point upstairs has an isolated image, which reflects quasi-finiteness for finite-type algebras. -/
private theorem of_field_baseChange
    {k K B : Type*} [Field k] [Field K] [CommRing B]
    [Algebra k K] [Algebra k B] [Algebra.FiniteType k B]
    (q : PrimeSpectrum (K ⊗[k] B)) [Algebra.QuasiFiniteAt K q.asIdeal] :
    Algebra.QuasiFiniteAt k
      (PrimeSpectrum.comap (includeRight : B →ₐ[k] K ⊗[k] B).toRingHom q).asIdeal := by
  have hcomm :
      PrimeSpectrum.comap (includeRight : B →ₐ[k] K ⊗[k] B).toRingHom =
        PrimeSpectrum.comap (algebraMap B (B ⊗[k] K)) ∘
          PrimeSpectrum.comap (Algebra.TensorProduct.comm k B K).toRingHom := by
    funext x
    rw [Function.comp_apply, ← PrimeSpectrum.comap_comp_apply]
    rfl
  have hopen : IsOpenMap
      (PrimeSpectrum.comap (includeRight : B →ₐ[k] K ⊗[k] B).toRingHom) := by
    rw [hcomm]
    exact (PrimeSpectrum.isOpenMap_comap_algebraMap_tensorProduct_of_field).comp
      (PrimeSpectrum.homeomorphOfRingEquiv
        (Algebra.TensorProduct.comm k B K).toRingEquiv).symm.isOpenMap
  apply Algebra.QuasiFiniteAt.of_isOpen_singleton
  simpa only [Set.image_singleton] using
    hopen {q} (Algebra.QuasiFiniteAt.isClopen_singleton (R := K) q).isOpen

/-- A point of a tensor-product base change is quasi-finite exactly when its
image in the original target is. -/
@[stacks 00PP "(1), pointwise base-change criterion"]
theorem baseChange_iff [Algebra.FiniteType R S]
    (q : PrimeSpectrum (A ⊗[R] S)) :
    Algebra.QuasiFiniteAt A q.asIdeal ↔
      Algebra.QuasiFiniteAt R
        (PrimeSpectrum.comap
          (Algebra.TensorProduct.includeRight : S →ₐ[R] (A ⊗[R] S)).toRingHom q).asIdeal := by
  change Algebra.QuasiFiniteAt A q.asIdeal ↔ Algebra.QuasiFiniteAt R
    (q.asIdeal.comap (includeRight : S →ₐ[R] A ⊗[R] S).toRingHom)
  constructor
  · intro h
    letI := h
    let P : Ideal A := q.asIdeal.under A
    let p : Ideal R := P.under R
    letI := Localization.AtPrime.algebraOfLiesOver p P
    let x := fiberPrimeAt A (A ⊗[R] S) q
    letI : Algebra.QuasiFiniteAt P.ResidueField x.asIdeal :=
      Algebra.QuasiFiniteAt.baseChange q.asIdeal x.asIdeal
        (PrimeSpectrum.fiberPrimeAt_comap_asIdeal A (A ⊗[R] S) q).symm
    let e := Algebra.TensorProduct.cancelBaseChange R A P.ResidueField P.ResidueField S
    let y := PrimeSpectrum.comap e.symm.toRingHom x
    letI : Algebra.QuasiFiniteAt P.ResidueField y.asIdeal :=
      Algebra.QuasiFiniteAt.comap_algEquiv x.asIdeal e.symm
    let e' := Algebra.TensorProduct.cancelBaseChange R p.ResidueField
      P.ResidueField P.ResidueField S
    let z := PrimeSpectrum.comap e'.toRingHom y
    letI : Algebra.QuasiFiniteAt P.ResidueField z.asIdeal :=
      Algebra.QuasiFiniteAt.comap_algEquiv y.asIdeal e'
    let r := PrimeSpectrum.comap
      (includeRight : p.Fiber S →ₐ[p.ResidueField]
        P.ResidueField ⊗[p.ResidueField] p.Fiber S).toRingHom z
    letI : Algebra.QuasiFiniteAt p.ResidueField r.asIdeal := of_field_baseChange z
    have hr : r.asIdeal.comap
        (includeRight : S →ₐ[R] p.Fiber S).toRingHom =
        q.asIdeal.comap (includeRight : S →ₐ[R] A ⊗[R] S).toRingHom := by
      change Ideal.comap _ (Ideal.comap _ (Ideal.comap _ (Ideal.comap _ x.asIdeal))) = _
      simp only [Ideal.comap_comap]
      have hmaps : e.symm.toRingHom.comp (e'.toRingHom.comp
          ((includeRight : p.Fiber S →ₐ[p.ResidueField]
            P.ResidueField ⊗[p.ResidueField] p.Fiber S).toRingHom.comp
            (includeRight : S →ₐ[R] p.Fiber S).toRingHom)) =
          (includeRight : A ⊗[R] S →ₐ[A] P.Fiber (A ⊗[R] S)).toRingHom.comp
            (includeRight : S →ₐ[R] A ⊗[R] S).toRingHom := by
        ext s
        simp [e, e']
      simp only [RingHom.comp_assoc]
      rw [hmaps, ← Ideal.comap_comap]
      rw [PrimeSpectrum.fiberPrimeAt_comap_asIdeal]
    have hpr : r.asIdeal.LiesOver p := inferInstance
    have hq : (q.asIdeal.comap
        (includeRight : S →ₐ[R] A ⊗[R] S).toRingHom).LiesOver p := by
      rw [← hr]
      exact Ideal.comap_liesOver r.asIdeal p (includeRight : S →ₐ[R] p.Fiber S)
    letI := hq
    exact Algebra.QuasiFiniteAt.of_quasiFiniteAt_residueField p _ r.asIdeal hr
  · intro h
    letI := h
    exact Algebra.QuasiFiniteAt.baseChange
      (q.asIdeal.comap (includeRight : S →ₐ[R] A ⊗[R] S).toRingHom) q.asIdeal rfl

/-- The quasi-finite locus after tensor-product base change is the inverse
image of the original quasi-finite locus. -/
@[stacks 00PP "(1), quasi-finite locus under base change"]
theorem locus_baseChange [Algebra.FiniteType R S] :
    {q : PrimeSpectrum (A ⊗[R] S) | Algebra.QuasiFiniteAt A q.asIdeal} =
      PrimeSpectrum.comap
          (Algebra.TensorProduct.includeRight : S →ₐ[R] (A ⊗[R] S)).toRingHom ⁻¹'
        {q : PrimeSpectrum S | Algebra.QuasiFiniteAt R q.asIdeal} := by
  ext q
  exact baseChange_iff q

end Algebra.QuasiFiniteAt

namespace Algebra.QuasiFinite

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {A : Type w} [CommRing A] [Algebra R A]

/-- Quasi-finiteness descends and ascends along a base change whose map on
prime spectra is surjective. -/
@[stacks 00PP "(2), descent along a spectrally surjective base change"]
theorem iff_baseChange_of_comap_surjective [Algebra.FiniteType R S]
    (h_comap : Function.Surjective (PrimeSpectrum.comap (algebraMap R A))) :
    Algebra.QuasiFinite R S ↔ Algebra.QuasiFinite A (A ⊗[R] S) := sorry

end Algebra.QuasiFinite

namespace Algebra.FiniteType.QuasiFinite

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {A : Type w} [CommRing A] [Algebra R A]

/-- Base change preserves the quasi-finite predicate, including both finite
type and finite fibers. -/
@[stacks 00PP "(3), stability under arbitrary base change"]
theorem baseChange (h : Algebra.FiniteType.QuasiFinite R S) :
    Algebra.FiniteType.QuasiFinite A (A ⊗[R] S) := sorry

end Algebra.FiniteType.QuasiFinite

namespace Algebra.FiniteType

variable {R : Type u} {S : Type v} {R' : Type w} {S' : Type x}
variable [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
variable [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S'] [Algebra R' S']
variable [IsScalarTower R S S'] [IsScalarTower R R' S']

/-- Quasi-finiteness at a prime passes through a tensor-product base change and
then through a surjective target map.  The conclusion retains the finite-type
component of the quasi-finite predicate. -/
@[stacks 00PN "surjective tensor-base-change criterion"]
theorem quasiFiniteAt_baseChange_of_surjective [Algebra.FiniteType R S]
    (h_surjective : Function.Surjective
      (productLeftAlgHom (Algebra.ofId R' S') (IsScalarTower.toAlgHom R S S') :
        R' ⊗[R] S →ₐ[R'] S'))
    (q' : Ideal S') [q'.IsPrime]
    [Algebra.QuasiFiniteAt R (q'.comap (algebraMap S S'))] :
    Algebra.FiniteType R' S' ∧ Algebra.QuasiFiniteAt R' q' := sorry

end Algebra.FiniteType
