module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommResidualInvariants

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
noncomputable section
universe u

namespace NoncommResidualCharacterComparison
variable (R G Γ Q : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
variable (φ : G →ₜ* Γ) (ψ : Γ →ₜ* Q)
variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)
variable (hsurj : Function.Surjective ψ)
variable (M : DiscreteModuleCat R Γ)

abbrev inv := (NoncommResidualInvariants.functor R G Γ Q φ ψ hexact hsurj).obj M
abbrev dual := NoncommRepresentationDuality.dual R Γ M
abbrev coinv := (NoncommResidualCoinvariants.functor Rᵐᵒᵖ G Γ Q φ ψ hexact hsurj).obj (dual R Γ M)

/-- Restrict an actual additive character to the invariant vectors. -/
def restriction : (dual R Γ M).obj.V ⟶
    (NoncommRepresentationDuality.dual R Q (inv R G Γ Q φ ψ hexact hsurj M)).obj.V :=
  NoncommCompactCharacters.map R (inv R G Γ Q φ ψ hexact hsurj M).obj.V
    (ModuleCat.ofHom (NoncommResidualInvariants.invariants R G Γ φ M).subtype)

/-- Restriction kills the CLOSED geometric character relations: continuity
extends vanishing on generators to their closure. -/
theorem relations_le_kernel :
    NoncommCompactTensor.relations Rᵐᵒᵖ G
      (NoncommResidualCoinvariants.restrict Rᵐᵒᵖ G Γ φ (dual R Γ M)) ≤
    LinearMap.ker (show _ →L[Rᵐᵒᵖ] _ from restriction R G Γ Q φ ψ hexact hsurj M).toLinearMap := by sorry

/-- The quotient map has exactly the restricted-character function. -/
def descend : (coinv R G Γ Q φ ψ hexact hsurj M).obj.V.toModule →ₗ[Rᵐᵒᵖ]
    (NoncommRepresentationDuality.dual R Q (inv R G Γ Q φ ψ hexact hsurj M)).obj.V.toModule :=
  (NoncommCompactTensor.relations Rᵐᵒᵖ G
    (NoncommResidualCoinvariants.restrict Rᵐᵒᵖ G Γ φ (dual R Γ M))).liftQ
      (show _ →L[Rᵐᵒᵖ] _ from restriction R G Γ Q φ ψ hexact hsurj M).toLinearMap
      (relations_le_kernel R G Γ Q φ ψ hexact hsurj M)

/-- The quotient comparison is character restriction on every representative. -/
@[simp] theorem descend_mkQ (χ : (dual R Γ M).obj.V.toModule) :
    descend R G Γ Q φ ψ hexact hsurj M
      ((NoncommCompactTensor.relations Rᵐᵒᵖ G
        (NoncommResidualCoinvariants.restrict Rᵐᵒᵖ G Γ φ (dual R Γ M))).mkQ χ) =
    (show _ →L[Rᵐᵒᵖ] _ from restriction R G Γ Q φ ψ hexact hsurj M) χ := rfl

theorem descend_continuous : Continuous (descend R G Γ Q φ ψ hexact hsurj M) := by sorry

/-- The specified quotient/restriction comparison as a compact-module morphism. -/
def descendHom : (coinv R G Γ Q φ ψ hexact hsurj M).obj.V ⟶
    (NoncommRepresentationDuality.dual R Q (inv R G Γ Q φ ψ hexact hsurj M)).obj.V :=
  { toLinearMap := descend R G Γ Q φ ψ hexact hsurj M
    cont := descend_continuous R G Γ Q φ ψ hexact hsurj M }

/-- Pontryagin duality for this closed quotient and character restriction.
D1 proof debt: only the unique inverse of this specified morphism is extracted. -/
theorem descend_isIso : IsIso (descendHom R G Γ Q φ ψ hexact hsurj M) := by sorry

/-- The actual compact quotient/restriction comparison and its continuous inverse. -/
def moduleIso : (coinv R G Γ Q φ ψ hexact hsurj M).obj.V ≅
    (NoncommRepresentationDuality.dual R Q (inv R G Γ Q φ ψ hexact hsurj M)).obj.V := by
  letI := descend_isIso R G Γ Q φ ψ hexact hsurj M
  exact asIso (descendHom R G Γ Q φ ψ hexact hsurj M)

@[simp] theorem moduleIso_hom :
    (moduleIso R G Γ Q φ ψ hexact hsurj M).hom =
      descendHom R G Γ Q φ ψ hexact hsurj M := rfl

/-- Forgetting topology keeps the same restriction-induced comparison. -/
def linearEquiv : (coinv R G Γ Q φ ψ hexact hsurj M).obj.V.toModule ≃ₗ[Rᵐᵒᵖ]
    (NoncommRepresentationDuality.dual R Q (inv R G Γ Q φ ψ hexact hsurj M)).obj.V.toModule :=
  ((NoncommCompactModule.forget Rᵐᵒᵖ).mapIso
    (moduleIso R G Γ Q φ ψ hexact hsurj M)).toLinearEquiv

/-- The closed quotient comparison is bijective, using continuous characters. -/
theorem descend_bijective : Function.Bijective (descend R G Γ Q φ ψ hexact hsurj M) :=
  (linearEquiv R G Γ Q φ ψ hexact hsurj M).bijective

theorem inverse_continuous : Continuous (linearEquiv R G Γ Q φ ψ hexact hsurj M).symm :=
  (show _ →L[Rᵐᵒᵖ] _ from (moduleIso R G Γ Q φ ψ hexact hsurj M).inv).continuous

/-- Residual action is retained through the original arithmetic translations. -/
def iso : coinv R G Γ Q φ ψ hexact hsurj M ≅
    NoncommRepresentationDuality.dual R Q (inv R G Γ Q φ ψ hexact hsurj M) :=
  ObjectProperty.isoMk _ (Action.mkIso (moduleIso R G Γ Q φ ψ hexact hsurj M) (fun _ ↦ by sorry))

variable {M}

/-- Naturality is restriction of the same character precompositions on both sides. -/
theorem naturality {N : DiscreteModuleCat R Γ} (f : M ⟶ N) :
    (NoncommResidualCoinvariants.functor Rᵐᵒᵖ G Γ Q φ ψ hexact hsurj).map
      (NoncommRepresentationDuality.dualMap R Γ f) ≫ (iso R G Γ Q φ ψ hexact hsurj M).hom =
    (iso R G Γ Q φ ψ hexact hsurj N).hom ≫ NoncommRepresentationDuality.dualMap R Q
      ((NoncommResidualInvariants.functor R G Γ Q φ ψ hexact hsurj).map f) := by sorry

end NoncommResidualCharacterComparison
