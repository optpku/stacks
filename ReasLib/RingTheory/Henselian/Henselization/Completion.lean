module

public import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
public import ReasLib.RingTheory.Etale.Neighborhood
import ReasLib.RingTheory.Approximation.Artin.Etale.AtClosedPoint.Existence
import ReasLib.RingTheory.RingHom.IndEtale.Fiber
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.Henselian
public import ReasLib.RingTheory.AdicCompletion.LocalMap
import ReasLib.RingTheory.AdicCompletion.LocalMap.Flat
import ReasLib.RingTheory.Henselian.Flat
public import ReasLib.RingTheory.Henselian.Henselization
import ReasLib.RingTheory.Henselian.Henselization.Comparison
public import ReasLib.RingTheory.Regular.GRing
public import ReasLib.RingTheory.Regular.RingMap
public import ReasLib.RingTheory.RingHom.IndEtale.Henselian

@[expose] public section

/-!
# Henselizations inside adic completions

@stack 06LJ
@stack 0A1W

For a Noetherian local ring, the structural map to a henselization induces a
bijective map on maximal-ideal completions.  A comparison map from the
henselization to the base completion is characterized by becoming the
structural map after passage to the henselization completion.  This
characterization avoids choosing computational data from a bijectivity proof.
Domain and regularity hypotheses enter only when identifying its range.
-/

open IsLocalRing

universe u v

namespace IsHenselizationOf.Completion

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {Rh : Type v} [CommRing Rh] [Algebra R Rh] [IsHenselizationOf R Rh]

/-- The map on maximal-ideal completions induced by the structural map to a
henselization. -/
@[stacks 06LJ "henselization map on completions"]
noncomputable def map :
    AdicCompletion (maximalIdeal R) R →+*
      AdicCompletion (maximalIdeal Rh) Rh :=
  AdicCompletion.mapLocal (algebraMap R Rh)

/-- For a Noetherian local ring, henselization induces a bijection on maximal-ideal
completions. -/
@[stacks 06LJ "(b) henselization completion isomorphism"]
theorem map_bijective [IsNoetherianRing R] :
    Function.Bijective (map (R := R) (Rh := Rh)) := by
  letI := IsHenselizationOf.isNoetherianRing (R := R) (S := Rh)
  letI := IsHenselizationOf.moduleFlat (R := R) (S := Rh)
  exact AdicCompletion.mapLocal_bijective_of_flat
    (IsHenselizationOf.map_maximalIdeal (R := R) (S := Rh))
    (IsHenselizationOf.residueField_bijective (R := R) (S := Rh))

/-- A henselization-to-completion algebra map is the canonical comparison
when completing it recovers the structural map of the henselization
completion. -/
@[stacks 0A1W "henselization-to-completion comparison property"]
def IsComparison
    (iota : Rh →ₐ[R] AdicCompletion (maximalIdeal R) R) : Prop :=
  (map (R := R) (Rh := Rh)).comp iota.toRingHom =
    algebraMap Rh (AdicCompletion (maximalIdeal Rh) Rh)

/-- A henselization comparison bundles an explicit algebra map to the base
completion with its canonical completion compatibility. -/
@[stacks 0A1W "bundled henselization comparison"]
structure Comparison where
  /-- The comparison algebra map. -/
  toAlgHom : Rh →ₐ[R] AdicCompletion (maximalIdeal R) R
  /-- Completing the comparison recovers the structural completion map. -/
  isComparison : IsComparison (R := R) (Rh := Rh) toAlgHom

namespace Comparison

/-- Bundle an explicit comparison map and its compatibility proof. -/
@[stacks 0A1W "henselization comparison constructor"]
def of (iota : Rh →ₐ[R] AdicCompletion (maximalIdeal R) R)
    (hiota : IsComparison (R := R) (Rh := Rh) iota) :
    Comparison (R := R) (Rh := Rh) where
  toAlgHom := iota
  isComparison := hiota

/-- The comparison map underlying `Comparison.of`. -/
@[simp, stacks 0A1W "henselization comparison constructor projection"]
theorem toAlgHom_of
    (iota : Rh →ₐ[R] AdicCompletion (maximalIdeal R) R)
    (hiota : IsComparison (R := R) (Rh := Rh) iota) :
    (of iota hiota).toAlgHom = iota := rfl

end Comparison

/-- A Noetherian local ring admits a unique comparison map from any chosen
henselization to its maximal-ideal completion. -/
@[stacks 0A1W "canonical henselization-to-completion comparison"]
theorem existsUnique_comparison [IsNoetherianRing R] :
    ∃! iota : Rh →ₐ[R] AdicCompletion (maximalIdeal R) R,
      IsComparison (R := R) (Rh := Rh) iota := by
  letI := IsHenselizationOf.isNoetherianRing (R := R) (S := Rh)
  let Rhat := AdicCompletion (maximalIdeal R) R
  let Rhhat := AdicCompletion (maximalIdeal Rh) Rh
  letI : HenselianRing Rhat (maximalIdeal Rhat) :=
    IsAdicComplete.henselianRing Rhat (maximalIdeal Rhat)
  letI : HenselianLocalRing Rhat :=
    { is_henselian := fun f hf a ha hd =>
        HenselianRing.is_henselian f hf a ha
          ((Ideal.Quotient.mk (maximalIdeal Rhat)).isUnit_map hd) }
  letI : HenselianRing Rhhat (maximalIdeal Rhhat) :=
    IsAdicComplete.henselianRing Rhhat (maximalIdeal Rhhat)
  letI : HenselianLocalRing Rhhat :=
    { is_henselian := fun f hf a ha hd =>
        HenselianRing.is_henselian f hf a ha
          ((Ideal.Quotient.mk (maximalIdeal Rhhat)).isUnit_map hd) }
  letI : IsLocalHom (algebraMap R Rhhat) := by
    rw [IsScalarTower.algebraMap_eq R Rh Rhhat]
    infer_instance
  let phi : Rhat →ₐ[R] Rhhat :=
    { map (R := R) (Rh := Rh) with
      commutes' := fun r =>
        AdicCompletion.mapLocal_apply_algebraMap (algebraMap R Rh) r }
  letI : IsLocalHom phi.toRingHom :=
    IsLocalHom.of_surjective _ (map_bijective (R := R) (Rh := Rh)).surjective
  let iota := IsHenselizationOf.lift (R := R) (Rh := Rh) (T := Rhat)
  letI : IsLocalHom iota.hom.toRingHom := iota.isLocal
  have hcomp : IsComparison (R := R) (Rh := Rh) iota.hom := by
    exact congrArg (fun f : AlgHom.Local (R := R) (A := Rh) (B := Rhhat) =>
        f.hom.toRingHom)
      (IsHenselizationOf.local_eq
        ⟨phi.comp iota.hom, by
          change IsLocalHom (phi.toRingHom.comp iota.hom.toRingHom)
          infer_instance⟩
        ⟨IsScalarTower.toAlgHom R Rh Rhhat, by
          change IsLocalHom (algebraMap Rh Rhhat)
          infer_instance⟩)
  refine ⟨iota.hom, hcomp, ?_⟩
  intro jota hjota
  apply AlgHom.ext
  intro x
  apply (map_bijective (R := R) (Rh := Rh)).injective
  exact (DFunLike.congr_fun hjota x).trans (DFunLike.congr_fun hcomp x).symm

namespace IsComparison

variable {iota jota : Rh →ₐ[R] AdicCompletion (maximalIdeal R) R}

/-- A comparison map becomes the structural map after passing to the
completion of the henselization. -/
theorem map_comp (hiota : IsComparison (R := R) (Rh := Rh) iota) :
    (map (R := R) (Rh := Rh)).comp iota.toRingHom =
      algebraMap Rh (AdicCompletion (maximalIdeal Rh) Rh) := hiota

/-- Two comparison maps from a henselization to the base completion are
equal. -/
@[stacks 0A1W "uniqueness of the henselization comparison"]
theorem eq [IsNoetherianRing R]
    (hiota : IsComparison (R := R) (Rh := Rh) iota)
    (hjota : IsComparison (R := R) (Rh := Rh) jota) :
    iota = jota := by
  apply AlgHom.ext
  intro x
  apply (map_bijective (R := R) (Rh := Rh)).injective
  exact (DFunLike.congr_fun hiota x).trans (DFunLike.congr_fun hjota x).symm

end IsComparison

namespace Comparison

/-- A Noetherian local ring admits a bundled comparison from any chosen
henselization to its maximal-ideal completion. -/
@[stacks 0A1W "existence of a bundled henselization comparison"]
theorem nonempty [IsNoetherianRing R] :
    Nonempty (Comparison (R := R) (Rh := Rh)) := by
  obtain ⟨iota, hiota, _⟩ := existsUnique_comparison (R := R) (Rh := Rh)
  exact ⟨of iota hiota⟩

/-- Two bundled comparisons are equal when their underlying algebra maps are
equal. -/
@[ext]
theorem ext {iota jota : Comparison (R := R) (Rh := Rh)}
    (h : iota.toAlgHom = jota.toAlgHom) : iota = jota := by
  cases iota
  cases jota
  cases h
  rfl

/-- For a Noetherian base, the bundled comparison is unique. -/
@[stacks 0A1W "uniqueness of bundled henselization comparisons"]
theorem subsingleton [IsNoetherianRing R] :
    Subsingleton (Comparison (R := R) (Rh := Rh)) :=
  ⟨fun iota jota => ext (IsComparison.eq iota.isComparison jota.isComparison)⟩

/-- Completing a bundled comparison recovers the structural map to the
completion of the henselization. -/
@[stacks 0A1W "bundled comparison compatibility", simp]
theorem map_comp (iota : Comparison (R := R) (Rh := Rh)) :
    (map (R := R) (Rh := Rh)).comp iota.toAlgHom.toRingHom =
      algebraMap Rh (AdicCompletion (maximalIdeal Rh) Rh) := iota.isComparison

/-- The map underlying a bundled comparison is injective. -/
@[stacks 0A1W "bundled henselization comparison is injective"]
theorem injective [IsNoetherianRing R]
    (iota : Comparison (R := R) (Rh := Rh)) :
    Function.Injective iota.toAlgHom := by
  letI := IsHenselizationOf.isNoetherianRing (R := R) (S := Rh)
  intro x y h
  apply AdicCompletion.of_injective (maximalIdeal Rh) Rh
  exact (DFunLike.congr_fun iota.map_comp x).symm.trans
    ((congrArg (map (R := R) (Rh := Rh)) h).trans
      (DFunLike.congr_fun iota.map_comp y))

/-- The map underlying a bundled comparison is local. -/
@[stacks 0A1W "bundled henselization comparison is local"]
theorem isLocal [IsNoetherianRing R]
    (iota : Comparison (R := R) (Rh := Rh)) :
    IsLocalHom iota.toAlgHom.toRingHom := by
  letI := IsHenselizationOf.isNoetherianRing (R := R) (S := Rh)
  haveI : IsLocalHom ((map (R := R) (Rh := Rh)).comp iota.toAlgHom.toRingHom) := by
    rw [iota.map_comp]
    infer_instance
  exact isLocalHom_of_comp iota.toAlgHom.toRingHom (map (R := R) (Rh := Rh))

/-- The algebra, completion, locality, and injectivity properties of a
bundled comparison. -/
@[stacks 0A1W "bundled henselization comparison specification"]
theorem spec [IsNoetherianRing R]
    (iota : Comparison (R := R) (Rh := Rh)) :
    (∀ r : R, iota.toAlgHom (algebraMap R Rh r) =
      algebraMap R (AdicCompletion (maximalIdeal R) R) r) ∧
      (map (R := R) (Rh := Rh)).comp iota.toAlgHom.toRingHom =
        algebraMap Rh (AdicCompletion (maximalIdeal Rh) Rh) ∧
      IsLocalHom iota.toAlgHom.toRingHom ∧
      Function.Injective iota.toAlgHom :=
  ⟨iota.toAlgHom.commutes, iota.map_comp, iota.isLocal, iota.injective⟩

namespace RangeProof

open Polynomial

variable [IsDomain R]

/-- The canonical maps to the generic branch residue fields jointly separate elements. -/
theorem genericResidueMap_injective [IsNoetherianRing R] :
    Function.Injective (AlgHom.pi fun q : (⊥ : Ideal R).primesOver Rh =>
      IsScalarTower.toAlgHom R Rh q.1.ResidueField) := by
  letI := IsHenselizationOf.isNoetherianRing (R := R) (S := Rh)
  letI := IsHenselizationOf.moduleFlat (R := R) (S := Rh)
  have h := RingHom.IndEtale.fiberToPiResidueField_bijective
    (IsHenselizationOf.isFilteredColimitOfEtale (R := R) (S := Rh))
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)
  have h' := Algebra.TensorProduct.includeRight_injective (R := R)
    (A := (⊥ : Ideal R).ResidueField) (B := Rh)
    (IsFractionRing.injective R (⊥ : Ideal R).ResidueField)
  have he : ((⊥ : Ideal R).fiberToPiResidueField Rh).comp
      (Algebra.TensorProduct.includeRight (R := R)
        (A := (⊥ : Ideal R).ResidueField) (B := Rh)).toRingHom =
      (AlgHom.pi fun q : (⊥ : Ideal R).primesOver Rh =>
      IsScalarTower.toAlgHom R Rh q.1.ResidueField).toRingHom := by
    ext x q
    simp [Ideal.fiberToPiResidueField]
  change Function.Injective (AlgHom.pi fun q : (⊥ : Ideal R).primesOver Rh =>
      IsScalarTower.toAlgHom R Rh q.1.ResidueField).toRingHom
  rw [← he]
  exact h.injective.comp h'

/-- Each generic branch residue field is algebraic over the domain base. -/
theorem genericResidue_isAlgebraic
    (q : (⊥ : Ideal R).primesOver Rh) (x : q.1.ResidueField) :
    IsAlgebraic R x := by
  letI : Algebra (⊥ : Ideal R).ResidueField q.1.ResidueField :=
    Ideal.ResidueField.algebraOfLiesOver (⊥ : Ideal R) q.1
  letI : IsScalarTower R (⊥ : Ideal R).ResidueField q.1.ResidueField :=
    Ideal.ResidueField.isScalarTower_of_liesOver (⊥ : Ideal R) q.1
  letI : Algebra.IsAlgebraic (⊥ : Ideal R).ResidueField q.1.ResidueField :=
    (RingHom.IndEtale.residueField_isAlgebraic_and_separable
      (IsHenselizationOf.isFilteredColimitOfEtale (R := R) (S := Rh))
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) q).1
  letI : Algebra.IsAlgebraic R (⊥ : Ideal R).ResidueField :=
    IsLocalization.isAlgebraic (⊥ : Ideal R).ResidueField (nonZeroDivisors R)
  letI : Algebra.IsAlgebraic R q.1.ResidueField :=
    Algebra.IsAlgebraic.trans R (⊥ : Ideal R).ResidueField q.1.ResidueField
  exact Algebra.IsAlgebraic.isAlgebraic x

omit [IsLocalRing R] [IsHenselizationOf R Rh] [IsDomain R] in
/-- A prime over zero gives an injective map from the base to its residue field. -/
theorem baseToGenericResidue_injective (q : (⊥ : Ideal R).primesOver Rh) :
    Function.Injective (algebraMap R q.1.ResidueField) := by
  rw [RingHom.injective_iff_ker_eq_bot,
    IsScalarTower.algebraMap_eq R Rh q.1.ResidueField, ← RingHom.comap_ker,
    Ideal.ker_algebraMap_residueField]
  exact (q.1.over_def (⊥ : Ideal R)).symm

/-- Every henselization element is algebraic over a Noetherian local domain. -/
theorem element_isAlgebraic [IsNoetherianRing R] (x : Rh) : IsAlgebraic R x := by
  classical
  letI := IsHenselizationOf.isNoetherianRing (R := R) (S := Rh)
  letI : Finite ((⊥ : Ideal R).primesOver Rh) :=
    RingHom.IndEtale.primesOver_finite
      (IsHenselizationOf.isFilteredColimitOfEtale (R := R) (S := Rh))
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)
  letI := Fintype.ofFinite ((⊥ : Ideal R).primesOver Rh)
  let g := (AlgHom.pi fun q : (⊥ : Ideal R).primesOver Rh =>
      IsScalarTower.toAlgHom R Rh q.1.ResidueField)
  have hx (q : (⊥ : Ideal R).primesOver Rh) : IsAlgebraic R (g x q) :=
    genericResidue_isAlgebraic q _
  choose p hp hpx using hx
  refine ⟨∏ q, p q, Finset.prod_ne_zero_iff.mpr (fun q _ => hp q), ?_⟩
  apply genericResidueMap_injective (R := R) (Rh := Rh)
  rw [map_zero]
  ext q
  have he := Polynomial.aeval_algHom_apply
    ((Pi.evalAlgHom R (fun q : (⊥ : Ideal R).primesOver Rh => q.1.ResidueField) q).comp g)
    x (∏ q, p q)
  change g (Polynomial.aeval x (∏ q, p q)) q = 0
  change Polynomial.aeval (g x q) (∏ q, p q) = g (Polynomial.aeval x (∏ q, p q)) q at he
  rw [← he, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ q) (hpx q)

/-- A nonzero polynomial over the base has only finitely many roots in the henselization. -/
theorem finite_roots [IsNoetherianRing R] (p : R[X]) (hp : p ≠ 0) :
    Set.Finite {x : Rh | Polynomial.aeval x p = 0} := by
  classical
  letI := IsHenselizationOf.isNoetherianRing (R := R) (S := Rh)
  letI : Finite ((⊥ : Ideal R).primesOver Rh) :=
    RingHom.IndEtale.primesOver_finite
      (IsHenselizationOf.isFilteredColimitOfEtale (R := R) (S := Rh))
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)
  let K := fun q : (⊥ : Ideal R).primesOver Rh => q.1.ResidueField
  let g := (AlgHom.pi fun q : (⊥ : Ideal R).primesOver Rh =>
      IsScalarTower.toAlgHom R Rh q.1.ResidueField)
  have hf (q : (⊥ : Ideal R).primesOver Rh) :
      Set.Finite {y : K q | Polynomial.aeval y p = 0} := by
    have hn : p.map (algebraMap R (K q)) ≠ 0 :=
      fun h => hp (Polynomial.map_injective (algebraMap R (K q)) (baseToGenericResidue_injective q) (h.trans (Polynomial.map_zero _).symm))
    simpa only [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] using
      (Polynomial.finite_setOf_isRoot hn)
  letI : ∀ q, Finite {y : K q // Polynomial.aeval y p = 0} :=
    fun q => (hf q).to_subtype
  let f : {x : Rh // Polynomial.aeval x p = 0} →
      ∀ q, {y : K q // Polynomial.aeval y p = 0} := fun x q =>
    ⟨g x q, by
      have h := Polynomial.aeval_algHom_apply
        ((Pi.evalAlgHom R K q).comp g) x.val p
      change Polynomial.aeval (g x.val q) p =
        ((Pi.evalAlgHom R K q).comp g) (Polynomial.aeval x.val p) at h
      rw [x.property, map_zero] at h
      exact h⟩
  have hfin : Finite {x : Rh // Polynomial.aeval x p = 0} :=
    Finite.of_injective f (by
      intro x y h
      apply Subtype.ext
      apply genericResidueMap_injective (R := R) (Rh := Rh)
      funext q
      exact congrArg Subtype.val (congrFun h q))
  exact @Set.toFinite Rh {x | Polynomial.aeval x p = 0} hfin

omit [IsDomain R] in
/-- A pointed etale comparison to the completion factors through the chosen henselization. -/
theorem factors_etale [IsNoetherianRing R]
    (iota : Comparison (R := R) (Rh := Rh))
    (U : PrimeSpectrum.EtaleNeighborhood (IsLocalRing.closedPoint R))
    (c : U.carrier →ₐ[R] AdicCompletion (maximalIdeal R) R)
    (hc : PrimeSpectrum.comap c.toRingHom
      (IsLocalRing.closedPoint (AdicCompletion (maximalIdeal R) R)) = U.point) :
    ∃ f : U.carrier →ₐ[R] Rh, iota.toAlgHom.comp f = c := by
  letI : IsLocalHom iota.toAlgHom.toRingHom := iota.isLocal
  let ρ : R →ₐ[R] ResidueField Rh := Algebra.ofId R _
  have hρ : maximalIdeal R ≤ RingHom.ker ρ := by
    intro r hr
    change residue Rh (algebraMap R Rh r) = 0
    apply (residue_eq_zero_iff _).mpr
    rw [← IsHenselizationOf.map_maximalIdeal (R := R) (S := Rh)]
    exact Ideal.mem_map_of_mem _ hr
  have hρ' : (maximalIdeal R).primeCompl ≤ (IsUnit.submonoid (ResidueField Rh)).comap ρ := by
    intro r hr
    exact (notMem_maximalIdeal.mp hr).map ρ.toRingHom
  let σ : (maximalIdeal R).ResidueField →ₐ[R] ResidueField Rh :=
    Ideal.ResidueField.liftₐ (maximalIdeal R) ρ hρ hρ'
  let τ : U.carrier →ₐ[R] ResidueField Rh :=
    (σ.comp U.residueFieldAlgEquiv.symm.toAlgHom).comp
      (IsScalarTower.toAlgHom R U.carrier U.point.asIdeal.ResidueField)
  let f : U.carrier →ₐ[R] Rh := IsHenselizationOf.LiftConstruction.etaleLift τ
  refine ⟨f, ?_⟩
  apply IsHenselizationOf.LiftConstruction.etale_hom_ext
  intro b
  obtain ⟨a, ha⟩ := U.residueFieldAlgEquiv.surjective
    (algebraMap U.carrier U.point.asIdeal.ResidueField b)
  obtain ⟨r, rfl⟩ := (maximalIdeal R).algebraMap_residueField_surjective a
  have hr : algebraMap R U.point.asIdeal.ResidueField r =
      algebraMap U.carrier U.point.asIdeal.ResidueField b := by
    exact (U.residueFieldAlgEquiv.commutes r).symm.trans ha
  have hτ : τ b = residue Rh (algebraMap R Rh r) := by
    change (σ.comp U.residueFieldAlgEquiv.symm.toAlgHom)
      (algebraMap U.carrier U.point.asIdeal.ResidueField b) = _
    rw [← hr, AlgHom.commutes]
    simpa only [ResidueField.algebraMap_eq] using
      (IsScalarTower.algebraMap_apply R Rh (ResidueField Rh) r)
  have hf : residue Rh (f b) = residue Rh (algebraMap R Rh r) :=
    (IsHenselizationOf.LiftConstruction.etaleLift_residue τ b).trans hτ
  have hi := congrArg (ResidueField.map iota.toAlgHom.toRingHom) hf
  have hi' : residue (AdicCompletion (maximalIdeal R) R) (iota.toAlgHom (f b)) =
      residue (AdicCompletion (maximalIdeal R) R)
        (algebraMap R (AdicCompletion (maximalIdeal R) R) r) := by
    simp only [ResidueField.map_residue] at hi
    change residue (AdicCompletion (maximalIdeal R) R) (iota.toAlgHom (f b)) =
      residue (AdicCompletion (maximalIdeal R) R)
        (iota.toAlgHom (algebraMap R Rh r)) at hi
    rw [iota.toAlgHom.commutes] at hi
    exact hi
  have hb : b - algebraMap R U.carrier r ∈ U.point.asIdeal := by
    apply Ideal.algebraMap_residueField_eq_zero.mp
    rw [map_sub, ← IsScalarTower.algebraMap_apply R U.carrier U.point.asIdeal.ResidueField, hr,
      sub_self]
  have hb' : c (b - algebraMap R U.carrier r) ∈
      maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
    change b - algebraMap R U.carrier r ∈
      (PrimeSpectrum.comap c.toRingHom
        (IsLocalRing.closedPoint (AdicCompletion (maximalIdeal R) R))).asIdeal
    rwa [hc]
  have hc' : residue (AdicCompletion (maximalIdeal R) R) (c b) =
      residue (AdicCompletion (maximalIdeal R) R)
        (algebraMap R (AdicCompletion (maximalIdeal R) R) r) := by
    apply sub_eq_zero.mp
    simpa only [map_sub, AlgHom.commutes] using (residue_eq_zero_iff _).mpr hb'
  exact hi'.trans hc'.symm
omit [IsDomain R] in
/-- Every formal root admits exact roots in the henselization to arbitrary adic order. -/
theorem approximating_root [IsNoetherianRing R]
    [hreg : (algebraMap R (AdicCompletion (maximalIdeal R) R)).Regular]
    (iota : Comparison (R := R) (Rh := Rh)) (p : R[X])
    (x : AdicCompletion (maximalIdeal R) R) (hx : Polynomial.aeval x p = 0)
    (N : ℕ) :
    ∃ y : Rh, Polynomial.aeval y p = 0 ∧
      x - iota.toAlgHom y ∈ (maximalIdeal (AdicCompletion (maximalIdeal R) R)) ^ N := by
  let fs : Unit → MvPolynomial Unit R := fun _ => p.toMvPolynomial ()
  have hs : MvPolynomial.IsSolution fs (fun _ => x) := by
    intro j
    simpa only [fs, MvPolynomial.aeval_toMvPolynomial] using hx
  obtain ⟨A⟩ := PrimeSpectrum.ArtinApproximation.AtClosedPoint.nonempty
    fs (fun _ => x) hs N
  obtain ⟨g, hg⟩ := factors_etale iota A.neighborhood A.comparison A.branch
  let y := g (A.approximation.solution ())
  refine ⟨y, ?_, ?_⟩
  · have h := (A.approximation.isSolution.map g) ()
    simpa only [fs, MvPolynomial.aeval_toMvPolynomial] using h
  · have h := (SModEq.sub_mem).mp (A.approximation.modEq ())
    have hle : Ideal.map A.comparison.toRingHom A.neighborhood.point.asIdeal ≤
        maximalIdeal (AdicCompletion (maximalIdeal R) R) := by
      apply Ideal.map_le_iff_le_comap.mpr
      have hb := congrArg PrimeSpectrum.asIdeal A.branch
      exact le_of_eq hb.symm
    have hle' := Ideal.pow_right_mono hle N
    have h' : x - A.comparison (A.approximation.solution ()) ∈
        Ideal.map A.comparison.toRingHom A.neighborhood.point.asIdeal ^ N := by
      simpa only [Ideal.map_pow] using h
    have he : iota.toAlgHom y = A.comparison (A.approximation.solution ()) :=
      AlgHom.congr_fun hg _
    rw [he]
    exact hle' h'

end RangeProof

/-- For a Noetherian local domain with regular completion map, a bundled
comparison has image equal to the algebraic closure of the base. -/
@[stacks 0A1W "bundled comparison image equality"]
theorem range_eq [IsDomain R] [IsNoetherianRing R]
    [hreg : (algebraMap R
      (AdicCompletion (maximalIdeal R) R)).Regular]
    (iota : Comparison (R := R) (Rh := Rh)) :
    iota.toAlgHom.range =
      Subalgebra.algebraicClosure R
        (AdicCompletion (maximalIdeal R) R) := by
  classical
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := hx
    exact (Subalgebra.mem_algebraicClosure R _).mpr
      (IsAlgebraic.algHom iota.toAlgHom (RangeProof.element_isAlgebraic y))
  · intro x hx
    obtain ⟨p, hp, hpx⟩ := (Subalgebra.mem_algebraicClosure R _).mp hx
    by_contra hxrange
    let T := {y : Rh // Polynomial.aeval y p = 0}
    letI : Finite T := (RangeProof.finite_roots (Rh := Rh) p hp).to_subtype
    letI : Fintype T := Fintype.ofFinite T
    have hsep (y : T) : ∃ n : ℕ, x - iota.toAlgHom y.val ∉
        (maximalIdeal (AdicCompletion (maximalIdeal R) R)) ^ n := by
      apply Classical.byContradiction
      intro h
      have hall (n : ℕ) : x - iota.toAlgHom y.val ∈
          (maximalIdeal (AdicCompletion (maximalIdeal R) R)) ^ n :=
        Classical.not_not.mp fun hn => h ⟨n, hn⟩
      have he : x = iota.toAlgHom y.val :=
        (IsHausdorff.eq_iff_smodEq (I := maximalIdeal R)).mpr (fun n => by
          rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
          change x - iota.toAlgHom y.val ∈
            Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R))
              (maximalIdeal R ^ n)
          simpa only [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow] using hall n)
      exact hxrange ⟨y.val, he.symm⟩
    choose n hn using hsep
    obtain ⟨y, hy, hclose⟩ := RangeProof.approximating_root iota p x hpx (∑ z : T, n z)
    have hle : n ⟨y, hy⟩ ≤ ∑ z : T, n z :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    exact hn ⟨y, hy⟩ (Ideal.pow_le_pow_right hle hclose)


/-- For a local domain which is a G-ring, a bundled comparison has image
equal to the algebraic closure of the base. -/
@[stacks 0A1W "bundled G-ring comparison image"]
theorem range_eq_of_isGRing [IsDomain R] [IsGRing R]
    (iota : Comparison (R := R) (Rh := Rh)) :
    iota.toAlgHom.range =
      Subalgebra.algebraicClosure R
        (AdicCompletion (maximalIdeal R) R) := range_eq iota

/-- Membership in the image of a bundled comparison is equivalent to
algebraicity when the completion map is regular. -/
@[stacks 0A1W "bundled comparison image membership"]
theorem mem_iff [IsDomain R] [IsNoetherianRing R]
    [hreg : (algebraMap R
      (AdicCompletion (maximalIdeal R) R)).Regular]
    (iota : Comparison (R := R) (Rh := Rh))
    (x : AdicCompletion (maximalIdeal R) R) :
    x ∈ iota.toAlgHom.range ↔ IsAlgebraic R x := by
  rw [range_eq iota]
  exact Subalgebra.mem_algebraicClosure R _

/-- For a local domain which is a G-ring, membership in the image of a
bundled comparison is equivalent to algebraicity. -/
@[stacks 0A1W "bundled G-ring comparison membership"]
theorem mem_iff_of_isGRing [IsDomain R] [IsGRing R]
    (iota : Comparison (R := R) (Rh := Rh))
    (x : AdicCompletion (maximalIdeal R) R) :
    x ∈ iota.toAlgHom.range ↔ IsAlgebraic R x := mem_iff iota x

end Comparison

end IsHenselizationOf.Completion
