module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.TensorProduct.BaseRing

/-!
# Conormal cokernels after base change

Surjective presentations are owned by `Algebra.Extension`.  We base change its
cotangent complex, retaining its source and target rather than constructing a
second conormal complex.  Maps to a further algebra are explicit parameters;
no algebra structure depending on such a map is registered globally.
-/

@[expose] public section
noncomputable section
open Ideal IsLocalRing
open scoped TensorProduct
universe u v w x

namespace AlgHom

/-- Compatibility name for mathlib's owner of a surjective presentation.
The map to a further target is not part of the presentation data. -/
@[stacks 0BJ5]
abbrev SurjectivePresentation
    {R : Type u} {A : Type v} {L : Type w}
    [CommRing R] [CommRing A] [CommRing L] [Algebra R A] [Algebra R L]
    (_φ : A →ₐ[R] L) := Algebra.Extension.{x} R A

end AlgHom

namespace Algebra.Extension

variable {R : Type u} {A : Type v} {L : Type w}
variable [CommRing R] [CommRing A] [CommRing L] [Algebra R A] [Algebra R L]
variable (P : Algebra.Extension.{x} R A)

/-- The map to the target is the given map composed with the canonical surjection. -/
def toTarget (φ : A →ₐ[R] L) : P.Ring →ₐ[R] L :=
  φ.comp (IsScalarTower.toAlgHom R P.Ring A)

@[simp]
theorem toTarget_apply (φ : A →ₐ[R] L) (b : P.Ring) :
    P.toTarget φ b = φ (algebraMap P.Ring A b) := rfl

/-- The closed center obtained by contracting the maximal ideal of the target. -/
def closedCenter [IsLocalRing L] (φ : A →ₐ[R] L) : Ideal P.Ring :=
  Ideal.comap (P.toTarget φ).toRingHom (maximalIdeal L)

instance closedCenter_isPrime [IsLocalRing L] (φ : A →ₐ[R] L) :
    (P.closedCenter φ).IsPrime := inferInstanceAs
      (Ideal.comap (P.toTarget φ).toRingHom (maximalIdeal L)).IsPrime

/-- The prime of the presenting algebra above the closed center. -/
abbrev closedCenterPoint [IsLocalRing L] (φ : A →ₐ[R] L) : PrimeSpectrum P.Ring :=
  ⟨P.closedCenter φ, inferInstance⟩

/-- The quotient scalar ring of the conormal module. -/
abbrev quotient := P.Ring ⧸ P.ker

/-- The canonical identification of the quotient scalar ring with the presented algebra. -/
noncomputable def quotientEquiv : P.quotient ≃ₐ[R] A :=
  Ideal.quotientKerAlgEquivOfSurjective (f := IsScalarTower.toAlgHom R P.Ring A)
    P.algebraMap_surjective

@[simp]
theorem quotientEquiv_mk (b : P.Ring) :
    P.quotientEquiv (Ideal.Quotient.mk P.ker b) = algebraMap P.Ring A b := rfl

/-- Restrict the existing cotangent module to the quotient scalar ring.
This is explicit data, not a global instance competing with its `A`-action. -/
noncomputable def cotangentQuotientModule : Module P.quotient P.Cotangent :=
  Module.compHom P.Cotangent P.quotientEquiv.toRingHom

/-- The quotient scalar action is the existing action through the first-isomorphism map. -/
theorem cotangentQuotientModule_smul (q : P.quotient) (z : P.Cotangent) :
    letI := P.cotangentQuotientModule
    q • z = P.quotientEquiv q • z := rfl

variable (L) [Algebra A L]

/-- Base change of the differentials using the quotient scalar ring. -/
abbrev KaehlerBaseChange :=
  letI : Algebra P.quotient L :=
    ((algebraMap A L).comp P.quotientEquiv.toRingHom).toAlgebra
  letI : Module P.quotient Ω[A⁄R] := Module.compHom Ω[A⁄R] P.quotientEquiv.toRingHom
  L ⊗[P.quotient] Ω[A⁄R]

/-- Changing from quotient scalars to `A` preserves the base-changed Kähler module. -/
noncomputable def kaehlerBaseChangeEquiv :
    P.KaehlerBaseChange L ≃ₗ[L] L ⊗[A] Ω[A⁄R] := by
  letI : Algebra P.quotient L :=
    ((algebraMap A L).comp P.quotientEquiv.toRingHom).toAlgebra
  letI : Module P.quotient Ω[A⁄R] := Module.compHom Ω[A⁄R] P.quotientEquiv.toRingHom
  exact TensorProduct.baseRingEquiv P.quotientEquiv.toRingEquiv
    (fun q l => by simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]; rfl)
    (fun _ _ => rfl)

/-- The standard conormal source after base change. -/
abbrev ConormalSource := L ⊗[A] P.Cotangent

/-- The standard cotangent-space target after base change.
Tensor cancellation identifies it with `L ⊗[P.Ring] Ω[P.Ring/R]`. -/
abbrev ConormalTarget := L ⊗[A] P.CotangentSpace

/-- Base change of mathlib's conormal differential. -/
@[stacks 0BJ5]
noncomputable def conormalBaseChangeMap :
    P.ConormalSource L →ₗ[L] P.ConormalTarget L := P.cotangentComplex.baseChange L

/-- The cokernel of the standard base-changed conormal differential. -/
@[stacks 0BJ5]
abbrev ConormalCokernel :=
  P.ConormalTarget L ⧸ LinearMap.range (P.conormalBaseChangeMap L)

/-- Cancellation gives the target displayed in the Stacks conormal sequence. -/
noncomputable def conormalTargetEquiv
    [Algebra P.Ring L] [IsScalarTower P.Ring A L] :
    P.ConormalTarget L ≃ₗ[L] L ⊗[P.Ring] Ω[P.Ring⁄R] :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange P.Ring A L L Ω[P.Ring⁄R]

/-- Right exactness identifies the conormal cokernel with base-changed differentials.
No smoothness, flatness or finiteness assumption is required. -/
noncomputable def conormalCokernelEquiv :
    P.ConormalCokernel L ≃ₗ[L] L ⊗[A] Ω[A⁄R] := by
  let e := _root_.lTensor.equiv L
    (Algebra.Extension.exact_cotangentComplex_toKaehler (P := P))
    (Algebra.Extension.toKaehler_surjective (P := P))
  exact
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := by
        intro l z
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
        change (P.toKaehler.baseChange L) (l • z) =
          l • (P.toKaehler.baseChange L) z
        exact (P.toKaehler.baseChange L).map_smul l z }

@[simp]
theorem conormalCokernelEquiv_mk_tmul_D (l : L) (b : P.Ring) :
    P.conormalCokernelEquiv L
        (Submodule.Quotient.mk (l ⊗ₜ (1 ⊗ₜ KaehlerDifferential.D R P.Ring b))) =
      l ⊗ₜ KaehlerDifferential.D R A (algebraMap P.Ring A b) := by
  change l ⊗ₜ P.toKaehler (1 ⊗ₜ KaehlerDifferential.D R P.Ring b) = _
  simp [Algebra.Extension.toKaehler]

/-- Freeness of the conormal cokernel is freeness of the base-changed Kähler module. -/
@[stacks 0BJ5]
theorem conormalCokernel_free_iff :
    Module.Free L (P.ConormalCokernel L) ↔ Module.Free L (L ⊗[A] Ω[A⁄R]) := by
  constructor
  · intro h
    letI := h
    exact Module.Free.of_equiv (P.conormalCokernelEquiv L)
  · intro h
    letI := h
    exact Module.Free.of_equiv (P.conormalCokernelEquiv L).symm

end Algebra.Extension

namespace AlgHom.SurjectivePresentation

/- Compatibility names for the source-facing chapter's API checks.  These are
aliases to the extension API, not a second representation or conormal complex. -/

abbrev conormalBaseChangeMap := @Algebra.Extension.conormalBaseChangeMap
abbrev ConormalCokernel := @Algebra.Extension.ConormalCokernel
abbrev conormalCokernel_free_iff := @Algebra.Extension.conormalCokernel_free_iff

abbrev kaehlerBaseChangeEquiv := @Algebra.Extension.kaehlerBaseChangeEquiv

end AlgHom.SurjectivePresentation
