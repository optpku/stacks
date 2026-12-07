module

public import Mathlib.RingTheory.FinitePresentation
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AlgHom.FlatFiniteType.Factorisation
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic

/-!
# Factorizations between discrete valuation rings

The source and target DVRs are parameters because they stay fixed under later
blowup constructions. A value of `Algebra.DVR.Factorization R L` owns only the
changing intermediate algebra and its map to `L`; properties of the composite
map `R → L`, such as weak ramification, belong on results that use them.
-/

@[expose] public section

open Ideal IsLocalRing

universe u v w

namespace Algebra

/-- Situation 16.4.1 (tag 0BJ2): the reusable factorization datum underlying a
diagram `R → A → L`, with `R → A` flat and of finite type. The invariant DVRs
`R` and `L` are parameters; hypotheses on the composite map `R → L` are kept
separate from this datum. -/
@[stacks 0BJ2]
abbrev DVR.Factorization
    (R : Type u) (L : Type v)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
    [Algebra R L] :=
  AlgHom.Factorisation.FlatFiniteType.{u, u, v, w} (Algebra.ofId R L)

namespace DVR.Factorization

variable {R : Type u} {L : Type v}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
variable [Algebra R L]

/-- Build a DVR factorization from a flat finite-type intermediate algebra and
its map to the target DVR. -/
@[stacks 0BJ2 "DVR factorization constructor"]
def of {B : Type w} [CommRing B] [Algebra R B] [Module.Flat R B]
    [Algebra.FiniteType R B] (toTarget : B →ₐ[R] L) :
    Algebra.DVR.Factorization R L :=
  AlgHom.Factorisation.FlatFiniteType.ofId toTarget

/-- The midpoint supplied to `DVR.Factorization.of` is recovered by
projection. -/
@[simp]
theorem mid_of {B : Type w} [CommRing B] [Algebra R B] [Module.Flat R B]
    [Algebra.FiniteType R B] (toTarget : B →ₐ[R] L) :
    (of toTarget).mid = B := rfl

/-- The target map supplied to `DVR.Factorization.of` is recovered by
projection. -/
@[simp]
theorem toTarget_of {B : Type w} [CommRing B] [Algebra R B]
    [Module.Flat R B] [Algebra.FiniteType R B] (toTarget : B →ₐ[R] L) :
    (of toTarget).toTarget = toTarget := rfl

/-- The flatness, finite-type property, and structural-map compatibility
carried by a DVR factorization. -/
@[stacks 0BJ2 "DVR factorization specification"]
theorem spec (S : Algebra.DVR.Factorization R L) :
    Module.Flat R S.mid ∧ Algebra.FiniteType R S.mid ∧
      S.toTarget.toRingHom.comp (algebraMap R S.mid) = algebraMap R L := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [← AlgHom.Factorisation.FlatFiniteType.fromSource_toRingHom_ofId S]
  ext r
  exact DFunLike.congr_fun S.factor r

/-- The factorization map induces the canonical `A`-algebra structure on `L`. -/
noncomputable instance (S : Algebra.DVR.Factorization R L) : Algebra S.mid L :=
  S.toTarget.toAlgebra

/-- The generic-center ideal, namely the kernel of the target map. -/
@[stacks 0BJ2 "generic center"]
def genericIdeal (S : Algebra.DVR.Factorization R L) : Ideal S.mid :=
  RingHom.ker S.toTarget.toRingHom

/-- The closed-center ideal, namely the inverse image of the target maximal
ideal. -/
@[stacks 0BJ2 "closed center"]
def closedIdeal (S : Algebra.DVR.Factorization R L) : Ideal S.mid :=
  Ideal.comap S.toTarget.toRingHom (maximalIdeal L)

namespace genericIdeal

/-- The generic-center ideal is prime. -/
instance isPrime (S : Algebra.DVR.Factorization R L) :
    S.genericIdeal.IsPrime := by
  change (RingHom.ker S.toTarget.toRingHom).IsPrime
  exact RingHom.ker_isPrime _

end genericIdeal

namespace closedIdeal

/-- The closed-center ideal is prime. -/
instance isPrime (S : Algebra.DVR.Factorization R L) :
    S.closedIdeal.IsPrime := by
  change (Ideal.comap S.toTarget.toRingHom (maximalIdeal L)).IsPrime
  exact Ideal.comap_isPrime _ _

end closedIdeal

/-- The prime-spectrum point defined by the generic center. -/
@[stacks 0BJ2 "generic center point"]
abbrev genericPoint (S : Algebra.DVR.Factorization R L) : PrimeSpectrum S.mid :=
  ⟨S.genericIdeal, inferInstance⟩

/-- The prime-spectrum point defined by the closed center. -/
@[stacks 0BJ2 "closed center point"]
abbrev closedPoint (S : Algebra.DVR.Factorization R L) : PrimeSpectrum S.mid :=
  ⟨S.closedIdeal, inferInstance⟩

/-- A flat finite-type algebra over the source DVR is finitely presented. -/
instance (S : Algebra.DVR.Factorization R L) :
    Algebra.FinitePresentation R S.mid :=
  Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-- Membership in the generic center means vanishing under the factorization map. -/
@[stacks 0BJ2 "generic center membership", simp]
theorem mem_genericIdeal_iff (S : Algebra.DVR.Factorization R L) {x : S.mid} :
    x ∈ S.genericIdeal ↔ S.toTarget x = 0 := by
  simp [genericIdeal]

/-- Membership in the closed center is detected by the target maximal ideal. -/
@[stacks 0BJ2 "closed center membership", simp]
theorem mem_closedIdeal_iff (S : Algebra.DVR.Factorization R L) {x : S.mid} :
    x ∈ S.closedIdeal ↔ S.toTarget x ∈ maximalIdeal L := by
  simp [closedIdeal]

/-- The image of the source maximal ideal is contained in the closed center. -/
theorem map_maximalIdeal_le_closedIdeal [IsExtensionOfDiscreteValuationRings R L]
    (S : Algebra.DVR.Factorization R L) :
    Ideal.map (algebraMap R S.mid) (maximalIdeal R) ≤ S.closedIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  intro r hr
  change S.toTarget (algebraMap R S.mid r) ∈ maximalIdeal L
  rw [S.toTarget.commutes]
  exact map_nonunit (algebraMap R L) r hr

/-- The generic center lies over the generic point of the source DVR. -/
@[simp]
theorem genericIdeal_under [IsExtensionOfDiscreteValuationRings R L]
    (S : Algebra.DVR.Factorization R L) :
    S.genericIdeal.under R = (⊥ : Ideal R) := by
  ext r
  change S.toTarget (algebraMap R S.mid r) = 0 ↔ r = 0
  rw [S.toTarget.commutes]
  constructor
  · intro hr
    apply IsExtensionOfDiscreteValuationRings.algebraMap_injective
        (A := R) (B := L)
    exact hr.trans (map_zero (algebraMap R L)).symm
  · intro hr
    rw [hr, map_zero]

/-- The closed center lies over the closed point of the source DVR. -/
@[simp]
theorem closedIdeal_under [IsExtensionOfDiscreteValuationRings R L]
    (S : Algebra.DVR.Factorization R L) :
    S.closedIdeal.under R = maximalIdeal R := by
  ext r
  change S.toTarget (algebraMap R S.mid r) ∈ maximalIdeal L ↔ r ∈ maximalIdeal R
  rw [S.toTarget.commutes]
  change r ∈ (maximalIdeal L).comap (algebraMap R L) ↔ r ∈ maximalIdeal R
  rw [IsLocalRing.maximalIdeal_comap]

/-- The generic center specializes to the closed center. -/
theorem genericIdeal_le_closedIdeal (S : Algebra.DVR.Factorization R L) :
    S.genericIdeal ≤ S.closedIdeal := by
  intro x hx
  apply (mem_closedIdeal_iff S).2
  rw [(mem_genericIdeal_iff S).1 hx]
  exact Ideal.zero_mem _

/-- The generic and closed centers are distinct. -/
theorem genericIdeal_lt_closedIdeal [IsExtensionOfDiscreteValuationRings R L]
    (S : Algebra.DVR.Factorization R L) :
    S.genericIdeal < S.closedIdeal := by
  apply lt_of_le_of_ne (genericIdeal_le_closedIdeal S)
  intro h
  have h' := congrArg (fun I : Ideal S.mid => I.under R) h
  rw [genericIdeal_under S, closedIdeal_under S] at h'
  exact IsDiscreteValuationRing.not_a_field R h'.symm

end DVR.Factorization

end Algebra
