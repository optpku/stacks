module

public import ReasLib.RingTheory.Algebra.FlatLift.Basic
public import ReasLib.RingTheory.RingHom.QuotientLift.Syntomic
public import ReasLib.RingTheory.RingHom.Syntomic.Complement
public import ReasLib.Algebra.Category.ModuleCat.FlatLift.BaseChange
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Local module lifts on the syntomic complement

The last paragraph of Stacks, Tag 0DZ3. Existential syntomic lifts are
eliminated only inside proofs of propositions. In particular this file does
not select a public upstairs algebra or an arbitrary presentation action.
Formal smoothness supplies the presentation map inside a proposition proof.
The remaining scalar-extension comparison is kept as a named proposition.
-/

@[expose] public section

universe u

namespace Algebra.NilpotentLift.SyntomicLocalLift

open CategoryTheory

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {Ap A B : Type u} [CommRing Ap] [CommRing A] [CommRing B]
  [Algebra Ap A] [Algebra A B]

variable (n : ℕ) (f : MvPolynomial (Fin n) A →ₐ[A] B)
  (g : MvPolynomial (Fin n) Ap)

local notation "Pp" => MvPolynomial (Fin n) Ap
local notation "P" => MvPolynomial (Fin n) A
local notation "q" => algebraMap Pp P
local notation "r" => q g
local notation "Bg" => Localization.Away (f r)

/-- Lift the localized presentation through the specified reduction equivalence.
Only formal smoothness is needed here. The equation fixes the downstairs map;
the upstairs map itself need not be canonical. -/
theorem exists_presentationMap
    (hsurj : Function.Surjective (algebraMap Ap A))
    (hker : IsNilpotent (RingHom.ker (algebraMap Ap A)))
    [Algebra.FormallySmooth Ap (Localization.Away g)]
    (L : RingHom.QuotientLift.Syntomic.{u, u, u, u} (algebraMap Ap A) Bg) :
    ∃ φ : Localization.Away g →ₐ[Ap] L.upstairs,
      L.equiv.toRingHom.comp
          ((Ideal.Quotient.mk ((RingHom.ker (algebraMap Ap A)).map
            (algebraMap Ap L.upstairs))).comp φ.toRingHom) =
        Localization.awayMap (f.toRingHom.comp q) g := by
  let I := (RingHom.ker (algebraMap Ap A)).map (algebraMap Ap L.upstairs)
  have hI : IsNilpotent I := by
    obtain ⟨k, hk⟩ := hker
    refine ⟨k, ?_⟩
    change ((RingHom.ker (algebraMap Ap A)).map (algebraMap Ap L.upstairs)) ^ k = ⊥
    rw [← Ideal.map_pow, hk, Ideal.zero_eq_bot, Ideal.map_bot]
  let d : Localization.Away g →ₐ[Ap] L.upstairs ⧸ I :=
    { toRingHom := L.equiv.symm.toRingHom.comp
        (Localization.awayMap (f.toRingHom.comp q) g)
      commutes' := by
        intro a
        apply L.equiv.injective
        change L.equiv (L.equiv.symm
          (Localization.awayMap (f.toRingHom.comp q) g
            (algebraMap Ap (Localization.Away g) a))) =
          L.equiv ((Ideal.Quotient.mk I) (algebraMap Ap L.upstairs a))
        rw [L.equiv.apply_symm_apply]
        have hc := DFunLike.congr_fun L.commutes a
        change L.equiv ((Ideal.Quotient.mk I) (algebraMap Ap L.upstairs a)) =
          algebraMap A Bg (algebraMap Ap A a) at hc
        rw [hc]
        rw [IsScalarTower.algebraMap_apply Ap Pp (Localization.Away g),
          IsScalarTower.algebraMap_apply A B Bg]
        simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
          RingHom.comp_apply]
        apply congrArg (algebraMap B Bg)
        change f (q (algebraMap Ap Pp a)) = algebraMap A B (algebraMap Ap A a)
        rw [← IsScalarTower.algebraMap_apply Ap Pp P, IsScalarTower.algebraMap_apply Ap A P,
          f.commutes] }
  obtain ⟨φ, hφ⟩ := Algebra.FormallySmooth.exists_lift I hI d
  refine ⟨φ, ?_⟩
  ext x
  have hx := AlgHom.congr_fun hφ x
  exact (congrArg L.equiv hx).trans (L.equiv.apply_symm_apply _)

/-- Reduction of the explicit local action agrees with localization of the
presentation module. This is a comparison of the specified scalar extensions,
not an assumption of an arbitrary module isomorphism. -/
theorem presentationMap_reduction_iso
    (hf : Function.Surjective f)
    (hsurj : Function.Surjective (algebraMap Ap A))
    (L : RingHom.QuotientLift.Syntomic.{u, u, u, u} (algebraMap Ap A) Bg)
    (φ : Localization.Away g →ₐ[Ap] L.upstairs)
    (hφ : L.equiv.toRingHom.comp
        ((Ideal.Quotient.mk ((RingHom.ker (algebraMap Ap A)).map
          (algebraMap Ap L.upstairs))).comp φ.toRingHom) =
      Localization.awayMap (f.toRingHom.comp q) g) :
    letI : Algebra P B := f.toRingHom.toAlgebra
    letI : Algebra (Localization.Away g) (Localization.Away r) :=
      Localization.Away.Relative.algebraMapAlgebra g
    letI : Algebra (Localization.Away g) L.upstairs := φ.toRingHom.toAlgebra
    IsIsomorphic
      ((ModuleCat.extendScalars
        (algebraMap (Localization.Away g) (Localization.Away r))).obj
          (ModuleCat.of (Localization.Away g) L.upstairs))
      ((ModuleCat.extendScalars (algebraMap P (Localization.Away r))).obj
        (ModuleCat.of P B)) := by
  sorry

/-- A syntomic localization has an `Ap`-flat module lift with the local
`Pp`-action induced by a lifted presentation map. No Noetherian or global
flatness hypothesis is needed for this local step. -/
theorem existsFlatLift_away_of_syntomic
    (hf : Function.Surjective f)
    (hsurj : Function.Surjective (algebraMap Ap A))
    (hker : IsNilpotent (RingHom.ker (algebraMap Ap A)))
    (hsyn : (algebraMap A Bg).Syntomic) :
    letI : Algebra P B := f.toRingHom.toAlgebra
    CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_away Ap Pp g
      (ModuleCat.of P B) := by
  obtain ⟨L⟩ := Algebra.Syntomic.exists_lift_of_surjective (algebraMap Ap A) hsurj hsyn
  letI : Algebra.FormallySmooth Ap (Localization.Away g) := inferInstance
  obtain ⟨φ, hφ⟩ := exists_presentationMap n f g hsurj hker L
  letI : Algebra P B := f.toRingHom.toAlgebra
  letI : Algebra (Localization.Away g) (Localization.Away r) :=
    Localization.Away.Relative.algebraMapAlgebra g
  letI : Algebra (Localization.Away g) L.upstairs := φ.toRingHom.toAlgebra
  refine ⟨ModuleCat.of (Localization.Away g) L.upstairs, ?_,
    presentationMap_reduction_iso n f g hf hsurj L φ hφ⟩
  letI hflat : Module.Flat Ap L.upstairs :=
    RingHom.flat_algebraMap_iff.mp L.syntomic.flat
  change Module.Flat Ap ((ModuleCat.restrictScalars
    (algebraMap Ap (Localization.Away g))).obj
      (ModuleCat.of (Localization.Away g) L.upstairs))
  let e : ((ModuleCat.restrictScalars (algebraMap Ap (Localization.Away g))).obj
      (ModuleCat.of (Localization.Away g) L.upstairs)) ≃ₗ[Ap] L.upstairs :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change (algebraMap Ap (Localization.Away g) a) •
          (show L.upstairs from x) = a • (show L.upstairs from x)
        simp only [Algebra.smul_def]
        exact congrArg (fun z : L.upstairs => z * (show L.upstairs from x)) (φ.commutes a) }
  exact Module.Flat.of_linearEquiv e

/-- The local hypothesis required by the module lifting theorem, for every
element of the inverse image of the exceptional ideal. -/
theorem existsFlatLift_away_on_complement
    (hf : Function.Surjective f)
    (hsurj : Function.Surjective (algebraMap Ap A))
    (hker : IsNilpotent (RingHom.ker (algebraMap Ap A)))
    (b : Ideal B) (hsyn : (algebraMap A B).SyntomicOnComplement b)
    (hg : g ∈ (b.comap f.toRingHom).comap q) :
    letI : Algebra P B := f.toRingHom.toAlgebra
    CategoryTheory.ModuleCat.NilpotentLift.existsFlatLift_away Ap Pp g
      (ModuleCat.of P B) := by
  apply existsFlatLift_away_of_syntomic n f g hf hsurj hker
  have h := (RingHom.SyntomicOnComplement.iff_forall_away
    (algebraMap A B) b).mp hsyn (f r) hg
  simpa only [IsScalarTower.algebraMap_eq A B Bg] using h

end Algebra.NilpotentLift.SyntomicLocalLift

end
