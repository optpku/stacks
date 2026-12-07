module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Essentially Finitely Presented Algebras

This module owns the algebra and ring-homomorphism predicates for essential
finite presentation, together with their direct finite-presentation and
localization interfaces.
-/

@[expose] public section

universe u v w uP

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace Algebra

variable (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]

/-- An `R`-algebra `S` is essentially of finite presentation when it is the localization of a
finitely presented quotient of a finite-variable polynomial `R`-algebra. -/
@[stacks 00QM]
class EssFinitePresentation : Prop where
  cond :
    ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) (_ : I.FG)
      (_ : Algebra (MvPolynomial (Fin n) R ⧸ I) S)
      (_ : IsScalarTower R (MvPolynomial (Fin n) R ⧸ I) S)
      (M : Submonoid (MvPolynomial (Fin n) R ⧸ I)),
      IsLocalization M S

/-- Unfold `Algebra.EssFinitePresentation` into its finite polynomial quotient model. -/
theorem essFinitePresentation_iff :
    EssFinitePresentation R S ↔
      ∃ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) R)) (_ : I.FG)
        (_ : Algebra (MvPolynomial (Fin n) R ⧸ I) S)
        (_ : IsScalarTower R (MvPolynomial (Fin n) R ⧸ I) S)
        (M : Submonoid (MvPolynomial (Fin n) R ⧸ I)),
        IsLocalization M S :=
  ⟨fun h => h.cond, fun h => ⟨h⟩⟩

/-- A finitely presented `R`-algebra is essentially of finite presentation over `R`. -/
theorem EssFinitePresentation.of_finitePresentation [Algebra.FinitePresentation R S] :
    EssFinitePresentation R S := by
  obtain ⟨n, f, hf, hfg⟩ := Algebra.FinitePresentation.out (R := R) (A := S)
  let P := MvPolynomial (Fin n) R ⧸ RingHom.ker f.toRingHom
  let e : P ≃ₐ[R] S := Ideal.quotientKerAlgEquivOfSurjective hf
  letI : Algebra P S := e.toRingHom.toAlgebra
  letI : IsScalarTower R P S := .of_algebraMap_eq' (R := R) (S := P) (A := S) (by
    ext r
    exact (e.commutes r).symm)
  refine ⟨⟨n, RingHom.ker f.toRingHom, hfg, inferInstance, inferInstance,
    IsUnit.submonoid P, ?_⟩⟩
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (IsUnit.submonoid P) e.toRingEquiv).mp inferInstance

/-- Finite presentation canonically gives essential finite presentation. -/
instance of_finitePresentation [Algebra.FinitePresentation R S] :
    EssFinitePresentation R S := EssFinitePresentation.of_finitePresentation (R := R) (S := S)

/-- A localization of a finitely presented `R`-algebra is essentially of finite presentation. -/
theorem EssFinitePresentation.of_isLocalization
    (P : Type uP) [CommRing P] [Algebra R P] [Algebra P S] [IsScalarTower R P S]
    [Algebra.FinitePresentation R P] (M : Submonoid P) [IsLocalization M S] :
    EssFinitePresentation R S := by
  obtain ⟨n, f, hf, hfg⟩ := Algebra.FinitePresentation.out (R := R) (A := P)
  let Q := MvPolynomial (Fin n) R ⧸ RingHom.ker f.toRingHom
  let e : Q ≃ₐ[R] P := Ideal.quotientKerAlgEquivOfSurjective hf
  letI : Algebra Q S := ((algebraMap P S).comp e.toRingHom).toAlgebra
  letI : IsScalarTower R Q S := .of_algebraMap_eq' (by
    ext r
    simp [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply R P S])
  refine ⟨⟨n, RingHom.ker f.toRingHom, hfg, inferInstance, inferInstance,
    M.comap e.toMonoidHom, ?_⟩⟩
  exact IsLocalization.of_ringEquiv_left e.toRingEquiv
    (Submonoid.map_comap_eq_of_surjective e.surjective M) (fun _ => rfl)

/-- Characterize essential finite presentation by an arbitrary finitely presented localization
model, allowing the model to live in the maximum ambient universe. -/
theorem essFinitePresentation_iff_exists_finitePresentation :
    EssFinitePresentation R S ↔
      ∃ (P : Type (max u v)) (_ : CommRing P) (_ : Algebra R P) (_ : Algebra P S)
        (_ : IsScalarTower R P S) (_ : Algebra.FinitePresentation R P) (M : Submonoid P),
        IsLocalization M S := by
  constructor
  · intro h
    obtain ⟨n, I, hI, aAlg, tower, M, hM⟩ := h.cond
    let Q := MvPolynomial (Fin n) R ⧸ I
    let P := ULift.{v} Q
    let e : P ≃ₐ[R] Q := ULift.algEquiv
    letI : Algebra P S := ULift.algebra' Q S
    letI : IsScalarTower R P S := inferInstance
    letI : Algebra.FinitePresentation R P :=
      Algebra.FinitePresentation.iff.mpr ⟨n, I, e.symm, hI⟩
    exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      M.comap e.toMonoidHom, IsLocalization.of_ringEquiv_left e.toRingEquiv
        (Submonoid.map_comap_eq_of_surjective e.surjective M) (fun _ => rfl)⟩
  · rintro ⟨P, _, _, _, _, _, M, _⟩
    exact EssFinitePresentation.of_isLocalization R S P M

/-- The identity `R`-algebra is essentially of finite presentation over `R`. -/
instance instEssFinitePresentationSelf : EssFinitePresentation R R :=
  EssFinitePresentation.of_finitePresentation (R := R) (S := R)

/-- Essential finite presentation is invariant under equivalence of `R`-algebras. -/
theorem EssFinitePresentation.equiv (T : Type w) [CommRing T] [Algebra R T]
    [EssFinitePresentation R S] (e : S ≃ₐ[R] T) : EssFinitePresentation R T := by
  let hS : EssFinitePresentation R S := inferInstance
  obtain ⟨n, I, hI, aAlg, tower, M, hM⟩ := hS.cond
  letI : Algebra (MvPolynomial (Fin n) R ⧸ I) T :=
    (e.toRingHom.comp (algebraMap _ S)).toAlgebra
  letI : IsScalarTower R (MvPolynomial (Fin n) R ⧸ I) T := .of_algebraMap_eq' (by
    ext r
    simp [RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply R _ S])
  exact ⟨⟨n, I, hI, inferInstance, inferInstance, M,
    (IsLocalization.isLocalization_iff_of_ringEquiv M e.toRingEquiv).mp hM⟩⟩

/-- An essentially finitely presented algebra is essentially of finite type. -/
theorem EssFinitePresentation.toEssFiniteType (h : EssFinitePresentation R S) :
    EssFiniteType R S := by
  obtain ⟨n, I, hI, aAlg, tower, M, hM⟩ := h.cond
  letI : Algebra.FinitePresentation R (MvPolynomial (Fin n) R ⧸ I) :=
    Algebra.FinitePresentation.iff.mpr ⟨n, I, AlgEquiv.refl, hI⟩
  letI : EssFiniteType (MvPolynomial (Fin n) R ⧸ I) S :=
    EssFiniteType.of_isLocalization S M
  exact EssFiniteType.comp R (MvPolynomial (Fin n) R ⧸ I) S

/-- Essential finite presentation canonically gives essential finite type. -/
instance instEssFiniteTypeOfEssFinitePresentation [EssFinitePresentation R S] :
    EssFiniteType R S := EssFinitePresentation.toEssFiniteType (R := R) (S := S) inferInstance

end Algebra

namespace RingHom

/-- A ring homomorphism whose target is a localization of a quotient of its source. -/
def IsLocalizationOfQuotient (f : R →+* S) : Prop :=
  ∃ (I : Ideal R) (_ : Algebra (R ⧸ I) S) (M : Submonoid (R ⧸ I))
    (_ : IsLocalization M S),
      f = (algebraMap (R ⧸ I) S).comp (Ideal.Quotient.mk I)

/-- A surjective ring homomorphism is a localization of its kernel quotient.
This is the canonical quotient presentation of a surjection, with the
localization submonoid chosen to be the units of the quotient. -/
@[stacks 00QM "surjective localization of quotient"]
theorem isLocalizationOfQuotient_of_surjective (f : R →+* S)
    (hf : Function.Surjective f) : f.IsLocalizationOfQuotient := by
  let e : R ⧸ RingHom.ker f ≃+* S := RingHom.quotientKerEquivOfSurjective hf
  letI : Algebra (R ⧸ RingHom.ker f) S := e.toRingHom.toAlgebra
  refine ⟨RingHom.ker f, inferInstance, IsUnit.submonoid _, ?_, ?_⟩
  · exact (IsLocalization.isLocalization_iff_of_ringEquiv
      (IsUnit.submonoid (R ⧸ RingHom.ker f)) e).mp inferInstance
  · ext x
    change e (Ideal.Quotient.mk (RingHom.ker f) x) = f x
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hf x

/-- A ring map is essentially of finite presentation when its induced source algebra has that
property. -/
@[stacks 00QM, algebraize Algebra.EssFinitePresentation]
def EssFinitePresentation (f : R →+* S) : Prop :=
  -- Local instance justification (noncanonical choice): The explicit ring map f selects the R-algebra structure on S used by this predicate.
  letI := f.toAlgebra
  Algebra.EssFinitePresentation R S

/-- Characterize an essentially finitely presented ring map using an algebra localization model. -/
theorem essFinitePresentation_iff (f : R →+* S) :
    f.EssFinitePresentation ↔
      -- Local instance justification (noncanonical choice): The localization model and its scalar tower must use the R-algebra structure on S induced by f.
      letI := f.toAlgebra
      ∃ (P : Type (max u v)) (_ : CommRing P) (_ : Algebra R P) (_ : Algebra P S)
        (_ : IsScalarTower R P S) (_ : Algebra.FinitePresentation R P) (M : Submonoid P),
        IsLocalization M S := by
  letI := f.toAlgebra
  exact Algebra.essFinitePresentation_iff_exists_finitePresentation R S

/-- Characterize an essentially finitely presented ring map as a finitely presented map followed
by a localization. -/
theorem essFinitePresentation_iff_exists_finitePresentation (f : R →+* S) :
    f.EssFinitePresentation ↔
      ∃ (P : Type (max u v)) (_ : CommRing P) (g : R →+* P) (_ : g.FinitePresentation)
        (M : Submonoid P) (_ : Algebra P S) (_ : IsLocalization M S),
        f = (algebraMap P S).comp g := by
  letI := f.toAlgebra
  rw [essFinitePresentation_iff]
  constructor
  · rintro ⟨P, _, _, _, _, hP, M, hM⟩
    exact ⟨P, inferInstance, algebraMap R P,
      (finitePresentation_algebraMap).mpr hP, M, inferInstance, hM,
      IsScalarTower.algebraMap_eq R P S⟩
  · rintro ⟨P, _, g, hg, M, aAlg, hM, h⟩
    letI := g.toAlgebra
    letI : IsScalarTower R P S := .of_algebraMap_eq' h
    exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, hg, M, hM⟩

/-- Relate the ring-homomorphism and algebra forms of essential finite presentation. -/
@[simp]
theorem essFinitePresentation_algebraMap [Algebra R S] :
    (algebraMap R S).EssFinitePresentation ↔ Algebra.EssFinitePresentation R S := by
  rw [RingHom.EssFinitePresentation, toAlgebra_algebraMap]

namespace EssFinitePresentation

/-- The identity ring map is essentially of finite presentation. -/
theorem id (R : Type u) [CommRing R] : (RingHom.id R).EssFinitePresentation := by
  change Algebra.EssFinitePresentation R R
  infer_instance

end EssFinitePresentation

end RingHom
