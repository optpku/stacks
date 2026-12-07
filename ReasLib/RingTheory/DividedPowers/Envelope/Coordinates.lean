module

public import ReasLib.RingTheory.DividedPowers.Envelope.Differential
public import ReasLib.RingTheory.DividedPowers.Envelope.Completion
public import ReasLib.RingTheory.AdicCompletion.PrincipalMaps
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

@[expose] public section

set_option backward.privateInPublic true

noncomputable section

open scoped TensorProduct
open KaehlerDifferential.DeRham
open CategoryTheory

universe u

namespace DividedPowerEnvelope.Coordinates

variable {A ι : Type u} [CommRing A] {I : Ideal A} {γ : DividedPowers I}
variable {J : Ideal (MvPolynomial ι A)}
variable {hIJ : Ideal.map (algebraMap A (MvPolynomial ι A)) I ≤ J}
variable (E : DividedPowerEnvelope I γ (algebraMap A (MvPolynomial ι A)) J hIJ)
variable (hE : IsUniversal γ (algebraMap A (MvPolynomial ι A)) hIJ E)

/-- The polynomial algebra action selected by an explicit envelope. -/
@[implicit_reducible] def polynomialAlgebra : Algebra (MvPolynomial ι A) E.D := E.toD.toAlgebra

/-- The coefficient algebra action on an explicit polynomial envelope. -/
@[implicit_reducible] def baseAlgebra : Algebra A E.D :=
  (E.toD.comp (algebraMap A (MvPolynomial ι A))).toAlgebra

/-- The coefficient action factors through the polynomial algebra. -/
@[implicit_reducible] def baseTower :
    -- Local instance justification (noncanonical choice): E.toD selects the polynomial action in this tower.
    letI := polynomialAlgebra E
    -- Local instance justification (noncanonical choice): the composite E.toD selects the coefficient action in this tower.
    letI := baseAlgebra E
    IsScalarTower A (MvPolynomial ι A) E.D :=
  -- Local instance justification (noncanonical choice): E.toD selects the polynomial action in this tower.
  letI := polynomialAlgebra E
  -- Local instance justification (noncanonical choice): the composite E.toD selects the coefficient action in this tower.
  letI := baseAlgebra E
  IsScalarTower.of_algebraMap_eq' rfl

/-- Relative divided-power one-forms of a polynomial envelope. -/
abbrev forms :=
  dividedPowerDifferential (E.toD.comp (algebraMap A (MvPolynomial ι A))) E.D.dividedPowers

/-- Polynomial differential coordinates for the algebra selected by its canonical ring map. -/
private def polynomialBasis :
    -- Local instance justification (defeq pin): use the ring-map-selected polynomial algebra appearing in the envelope differential comparison.
    letI : Algebra A (MvPolynomial ι A) := (algebraMap A (MvPolynomial ι A)).toAlgebra
    Module.Basis ι (MvPolynomial ι A) (KaehlerDifferential A (MvPolynomial ι A)) :=
  Eq.ndrec (motive := fun alg : Algebra A (MvPolynomial ι A) ↦
      -- Local instance justification (defeq pin): transport the basis along the equality of the polynomial algebra records inside the dependent motive.
      letI := alg
      Module.Basis ι (MvPolynomial ι A) (KaehlerDifferential A (MvPolynomial ι A)))
    (KaehlerDifferential.mvPolynomialBasis A ι) toAlgebra_algebraMap.symm

set_option backward.privateInPublic true in
/-- The polynomial differentials form a basis before completion. -/
def basis : Module.Basis ι E.D (forms E) :=
  -- Local instance justification (defeq pin): differentialComparison uses the algebra selected by the canonical polynomial ring homomorphism, rather than the original algebra record.
  letI : Algebra A (MvPolynomial ι A) := (algebraMap A (MvPolynomial ι A)).toAlgebra
  -- Local instance justification (noncanonical choice): base change of polynomial differentials uses the action selected by E.toD.
  letI := polynomialAlgebra E
  -- Local instance justification (noncanonical choice): differentialComparison uses the composite coefficient action selected by E.toD.
  letI := baseAlgebra E
  -- Local instance justification (defeq pin): the basis base change and differentialComparison use the same composite scalar tower.
  letI := baseTower E
  ((polynomialBasis (A := A) (ι := ι)).baseChange E.D).map
    (LinearEquiv.ofBijective (differentialComparison E)
      (differentialComparison_bijective γ (algebraMap A (MvPolynomial ι A)) hIJ E hE))

/-- The polynomial-envelope basis vector is the differential of its variable. -/
theorem basis_apply (i : ι) :
    basis E hE i =
      dividedPowerDifferentialDerivation
        (E.toD.comp (algebraMap A (MvPolynomial ι A))) E.D.dividedPowers
        (E.toD (MvPolynomial.X i)) := sorry

/-- The principal-adic completion of the envelope ring. -/
abbrev completedRing (p : ℕ) := AdicCompletion (AdicCompletion.principalIdeal E.D p) E.D

/-- Completed relative forms of the uncompleted envelope. -/
abbrev completedForms (p : ℕ) :=
  AdicCompletion (AdicCompletion.principalIdeal E.D p) (forms E)

/-- The formal coordinate module is the completion of the algebraic direct sum.
Its elements may have infinite support, but have finite support at every adic level. -/
abbrev completedCoordinates (p : ℕ) :=
  AdicCompletion (AdicCompletion.principalIdeal E.D p) (ι →₀ E.D)

/-- The completed polynomial basis, expressed as an equivalence with the completed
direct sum rather than an ordinary basis over the completed ring. -/
def completedBasis (p : ℕ) :
    completedForms E p ≃ₗ[completedRing E p] completedCoordinates E p :=
  AdicCompletion.congr (AdicCompletion.principalIdeal E.D p) (basis E hE).repr

/-- A completed coordinate is evaluation on the formal completed coordinate module. -/
def completedCoord (p : ℕ) (i : ι) : completedForms E p →ₗ[completedRing E p] completedRing E p :=
  (AdicCompletion.map (AdicCompletion.principalIdeal E.D p) (Finsupp.lapply i)).comp
    (completedBasis E hE p).toLinearMap

/-- The owner-based coordinate is the continuous extension of the algebraic coordinate. -/
theorem completedCoord_eq_map (p : ℕ) (i : ι) :
    completedCoord E hE p i =
      AdicCompletion.map (AdicCompletion.principalIdeal E.D p) ((basis E hE).coord i) := by
  exact AdicCompletion.map_comp (AdicCompletion.principalIdeal E.D p)
    (basis E hE).repr.toLinearMap (Finsupp.lapply i)

/-- Coordinate reduction kills the defining power submodule of the direct sum. -/
theorem coordinateReduction_pow_le_ker (p n : ℕ) :
    (AdicCompletion.principalIdeal E.D p) ^ n • (⊤ : Submodule E.D (ι →₀ E.D)) ≤
      LinearMap.ker (Finsupp.mapRange.linearMap
        ((AdicCompletion.principalIdeal E.D p ^ n • (⊤ : Submodule E.D E.D)).mkQ)) := by
  intro x hx
  apply Finsupp.ext
  intro i
  change Submodule.Quotient.mk (x i) = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  have hmap : Submodule.map (Finsupp.lapply i : (ι →₀ E.D) →ₗ[E.D] E.D)
      (AdicCompletion.principalIdeal E.D p ^ n • ⊤) ≤
      AdicCompletion.principalIdeal E.D p ^ n • ⊤ := by
    rw [Submodule.map_smul'']
    exact smul_mono_right _ le_top
  exact hmap ⟨x, hx, rfl⟩

/-- Reduction of direct-sum coordinates at a fixed power of `p`. This is an
explicit quotient map; no representative is selected to produce its data. -/
def coordinateReduction (p n : ℕ) :
    ((ι →₀ E.D) ⧸ (AdicCompletion.principalIdeal E.D p ^ n •
      (⊤ : Submodule E.D (ι →₀ E.D)))) →ₗ[E.D]
      (ι →₀ (E.D ⧸ (AdicCompletion.principalIdeal E.D p ^ n •
        (⊤ : Submodule E.D E.D)))) :=
  (AdicCompletion.principalIdeal E.D p ^ n • (⊤ : Submodule E.D (ι →₀ E.D))).liftQ
    (Finsupp.mapRange.linearMap
      ((AdicCompletion.principalIdeal E.D p ^ n • (⊤ : Submodule E.D E.D)).mkQ))
    (coordinateReduction_pow_le_ker E p n)

/-- Every completed form has an actual finitely supported vector of residues
at each `p`-power level, without a finiteness assumption on the variables. -/
def completedResidues (p n : ℕ) (ω : completedForms E p) :
    ι →₀ (E.D ⧸ (AdicCompletion.principalIdeal E.D p ^ n •
      (⊤ : Submodule E.D E.D))) :=
  coordinateReduction E p n
    (AdicCompletion.eval (AdicCompletion.principalIdeal E.D p) (ι →₀ E.D) n
      (completedBasis E hE p ω))

/-- The residue vector consists of the reductions of the formal completed coordinates. -/
theorem completedResidues_apply (p n : ℕ) (ω : completedForms E p) (i : ι) :
    completedResidues E hE p n ω i =
      AdicCompletion.eval (AdicCompletion.principalIdeal E.D p) E.D n
        (completedCoord E hE p i ω) := by
  change coordinateReduction E p n ((completedBasis E hE p ω).val n) i =
    (Finsupp.lapply i : (ι →₀ E.D) →ₗ[E.D] E.D).reduceModIdeal
      (AdicCompletion.principalIdeal E.D p ^ n) ((completedBasis E hE p ω).val n)
  induction (completedBasis E hE p ω).val n using Quotient.inductionOn' with
  | h x => rfl

/-- Only finitely many completed coordinates survive at any fixed `p`-power level. -/
theorem completedCoord_finiteSupport (p n : ℕ) (ω : completedForms E p) :
    Set.Finite {i | AdicCompletion.eval (AdicCompletion.principalIdeal E.D p) E.D n
      (completedCoord E hE p i ω) ≠ 0} := by
  apply (completedResidues E hE p n ω).support.finite_toSet.subset
  intro i hi
  change i ∈ (completedResidues E hE p n ω).support
  apply Finsupp.mem_support_iff.mpr
  rwa [completedResidues_apply]

/-- The differential of a polynomial variable in the completed envelope forms. -/
def dX (p : ℕ) (i : ι) : completedForms E p :=
  AdicCompletion.of (AdicCompletion.principalIdeal E.D p) (forms E)
    (dividedPowerDifferentialDerivation
      (E.toD.comp (algebraMap A (MvPolynomial ι A))) E.D.dividedPowers
      (E.toD (MvPolynomial.X i)))

/-- A variable differential has its expected single coordinate in the completed direct sum. -/
theorem completedBasis_dX (p : ℕ) (i : ι) :
    completedBasis E hE p (dX E p i) =
      AdicCompletion.of (AdicCompletion.principalIdeal E.D p) (ι →₀ E.D)
        (Finsupp.single i 1) := by
  change AdicCompletion.map (AdicCompletion.principalIdeal E.D p)
    (basis E hE).repr.toLinearMap (dX E p i) = _
  rw [dX, AdicCompletion.map_of, ← basis_apply E hE i]
  exact congrArg (AdicCompletion.of (AdicCompletion.principalIdeal E.D p) (ι →₀ E.D))
    ((basis E hE).repr_self i)

/-- Completed coordinates evaluate variable differentials as Kronecker deltas. -/
theorem completedCoord_dX (p : ℕ) (i : ι) :
    completedCoord E hE p i (dX E p i) = 1 ∧
      ∀ j, i ≠ j → completedCoord E hE p i (dX E p j) = 0 := sorry

/-- All completed coordinates together distinguish completed envelope forms. -/
theorem completedCoord_jointlyInjective (p : ℕ) (ω η : completedForms E p)
    (h : ∀ i, completedCoord E hE p i ω = completedCoord E hE p i η) : ω = η := sorry

variable (p : ℕ) [Fact p.Prime]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable (N : ℕ) (hN : Ideal.span {(p : E.D)} ^ N ≤ E.D.ideal)

/-- The divided powers on the distinguished ideal of the completed envelope. -/
abbrev completedDividedPowers := DividedPowers.PAdic.envelopeCompletionDividedPowers E N hN

/-- The base map to the completed envelope. -/
def completedBaseMap : A →+* completedRing E p :=
  (algebraMap E.D (completedRing E p)).comp
    (E.toD.comp (algebraMap A (MvPolynomial ι A)))

/-- The coefficient algebra action on the completed envelope. -/
@[implicit_reducible] def completedBaseAlgebra : Algebra A (completedRing E p) :=
  (completedBaseMap E p).toAlgebra

/-- Algebraic divided-power forms on the completed envelope, with their actual coefficient ring. -/
abbrev completedEnvelopeForms : ModuleCat (completedRing E p) :=
  ModuleCat.of (completedRing E p)
    (dividedPowerDifferential (completedBaseMap E p) (completedDividedPowers E p N hN))

/-- The polynomial-coordinate map to algebraic divided-power forms of the completed envelope. -/
private def formsComparison : forms E →ₗ[E.D]
    (ModuleCat.restrictScalars (algebraMap E.D (completedRing E p))).obj
      (completedEnvelopeForms E p N hN) :=
  (basis E hE).constr E.D (fun i ↦
    dividedPowerDifferentialDerivation (completedBaseMap E p)
      (completedDividedPowers E p N hN)
      (algebraMap E.D (completedRing E p) (E.toD (MvPolynomial.X i))))

set_option backward.privateInPublic true in
/-- The additive comparison between completed forms before and after completing the envelope. -/
def completedFormsComparison : completedForms E p →+
    AdicCompletion (AdicCompletion.principalIdeal (completedRing E p) p)
      (completedEnvelopeForms E p N hN) :=
  AdicCompletion.completeAddMap E.D (completedRing E p) p
    (formsComparison E hE p N hN).toAddMonoidHom

/-- The completed forms comparison respects every scalar in the completed envelope. -/
theorem completedFormsComparison_smul (r : completedRing E p) (ω : completedForms E p) :
    completedFormsComparison E hE p N hN (r • ω) =
      r • completedFormsComparison E hE p N hN ω := sorry

/-- The completed forms comparison bundled over the completed envelope. -/
def completedFormsComparisonLinear : completedForms E p →ₗ[completedRing E p]
    AdicCompletion (AdicCompletion.principalIdeal (completedRing E p) p)
      (completedEnvelopeForms E p N hN) where
  __ := completedFormsComparison E hE p N hN
  map_smul' := completedFormsComparison_smul E hE p N hN

/-- Completing the envelope does not change its completed divided-power forms. -/
theorem completedFormsComparison_bijective :
    Function.Bijective (completedFormsComparison E hE p N hN) := sorry

/-- The canonical morphism in `ModuleCat` associated to the completed comparison.

This is the same map as `completedFormsComparisonLinear`; the categorical wrapper
is used so that its inverse is obtained from a named `IsIso` fact rather than by
constructing an unrelated equivalence. -/
def completedFormsComparisonHom :
    ModuleCat.of (completedRing E p) (completedForms E p) ⟶
      ModuleCat.of (completedRing E p)
        (AdicCompletion (AdicCompletion.principalIdeal (completedRing E p) p)
          (completedEnvelopeForms E p N hN)) :=
  ModuleCat.ofHom (completedFormsComparisonLinear E hE p N hN)

/-- The canonical completed comparison is an isomorphism in `ModuleCat`.

The underlying bijectivity theorem is the named compatibility debt for the
completion construction; no new inverse data is introduced here. -/
theorem completedFormsComparisonHom_isIso :
    IsIso (completedFormsComparisonHom E hE p N hN) := by
  apply (ConcreteCategory.isIso_iff_bijective
    (completedFormsComparisonHom E hE p N hN)).2
  exact completedFormsComparison_bijective E hE p N hN

/-- The canonical linear equivalence of the two completed differential models. -/
def completedFormsEquiv : completedForms E p ≃ₗ[completedRing E p]
    AdicCompletion (AdicCompletion.principalIdeal (completedRing E p) p)
      (completedEnvelopeForms E p N hN) :=
  letI := completedFormsComparisonHom_isIso E hE p N hN
  (CategoryTheory.asIso (completedFormsComparisonHom E hE p N hN)).toLinearEquiv

@[simp]
theorem completedFormsEquiv_apply (ω : completedForms E p) :
    completedFormsEquiv E hE p N hN ω =
      completedFormsComparisonLinear E hE p N hN ω := rfl

/-- The inverse completed comparison, obtained from the named categorical
isomorphism of the canonical comparison map. -/
def completedFormsComparisonInverse :
    AdicCompletion (AdicCompletion.principalIdeal (completedRing E p) p)
        (completedEnvelopeForms E p N hN) →ₗ[completedRing E p] completedForms E p :=
  letI := completedFormsComparisonHom_isIso E hE p N hN
  (CategoryTheory.inv (completedFormsComparisonHom E hE p N hN)).hom

/-- The completed comparison takes the continuous universal derivative to the completed
divided-power derivative of the completed ring. -/
theorem completedFormsComparison_derivation (r : completedRing E p) :
    -- Local instance justification (noncanonical choice): the derivative is linear over the coefficient action selected by the explicit envelope.
    letI := baseAlgebra E
    completedFormsComparison E hE p N hN
        (AdicCompletion.completeAddMap E.D E.D p
          (dividedPowerDifferentialDerivation
            (E.toD.comp (algebraMap A (MvPolynomial ι A)))
            E.D.dividedPowers).toLinearMap.toAddMonoidHom r) =
      AdicCompletion.of (AdicCompletion.principalIdeal (completedRing E p) p)
        (completedEnvelopeForms E p N hN)
        (dividedPowerDifferentialDerivation (completedBaseMap E p)
          (completedDividedPowers E p N hN) r) := sorry

/-- The derivation calculation in the completed model, stated for the canonical
linear comparison used for transport. -/
theorem completedFormsComparisonLinear_derivation (r : completedRing E p) :
    letI := baseAlgebra E
    completedFormsComparisonLinear E hE p N hN
        (AdicCompletion.completeAddMap E.D E.D p
          (dividedPowerDifferentialDerivation
            (E.toD.comp (algebraMap A (MvPolynomial ι A)))
            E.D.dividedPowers).toLinearMap.toAddMonoidHom r) =
      AdicCompletion.of (AdicCompletion.principalIdeal (completedRing E p) p)
        (completedEnvelopeForms E p N hN)
        (dividedPowerDifferentialDerivation (completedBaseMap E p)
          (completedDividedPowers E p N hN) r) := by
  exact completedFormsComparison_derivation E hE p N hN r

end DividedPowerEnvelope.Coordinates
