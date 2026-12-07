module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.EffectiveCartier
public import ReasLib.AlgebraicGeometry.Scheme.StrictTransform
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Complement

/-!
# Strict transforms and effective Cartier divisors

For a module without nonzero local sections supported on an effective Cartier divisor,
multiplying a blowup center by that divisor does not change the strict transform.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

/-- The specified blowup morphism is an isomorphism on the specified boundary complement. -/
theorem isIso_restrict_boundary
    {S S' : Scheme.{u}} (I : S.IdealSheafData) (U : S.Opens)
    (hboundary : I.openComplement = U)
    (b : S' ⟶ S) [IsBlowup b I] : IsIso (b ∣_ U) := by
  subst U
  exact IsBlowup.isIso_restrict_compl_support

/-- The canonical restriction isomorphism over a boundary complement. Its forward map is
the restriction of the given blowup morphism; only its unique inverse is recovered by `asIso`. -/
def boundaryRestrictIso
    {S S' : Scheme.{u}} (I : S.IdealSheafData) (U : S.Opens)
    (hboundary : I.openComplement = U)
    (b : S' ⟶ S) [IsBlowup b I] : (b ⁻¹ᵁ U).toScheme ≅ U.toScheme := by
  letI := isIso_restrict_boundary I U hboundary b
  exact asIso (b ∣_ U)

/-- The forward map of the boundary restriction isomorphism is the original restriction. -/
@[simp]
theorem boundaryRestrictIso_hom
    {S S' : Scheme.{u}} (I : S.IdealSheafData) (U : S.Opens)
    (hboundary : I.openComplement = U)
    (b : S' ⟶ S) [IsBlowup b I] :
    (boundaryRestrictIso I U hboundary b).hom = b ∣_ U := rfl

/-- A specified blowup of a boundary ideal has the canonical effective-Cartier boundary
`I.comap b`; its complementary open is exactly the inverse image of the original open.
All geometric data are the existing ideal pullback and its canonical closed immersion.
No quasi-compactness is needed once the ideal and blowup morphism have been specified. -/
theorem effectiveCartierBoundary_comap
    {S S' : Scheme.{u}} (I : S.IdealSheafData) (U : S.Opens)
    (hboundary : I.openComplement = U)
    (b : S' ⟶ S) [IsBlowup b I] :
    IsEffectiveCartierDivisor (I.comap b).subschemeι ∧
      IsLocallyPrincipalClosedSubscheme (I.comap b).subschemeι ∧
      (I.comap b).openComplement = b ⁻¹ᵁ U ∧
      IsAffineHom (b ⁻¹ᵁ U).ι ∧
      schemeTheoreticallyDense (b ⁻¹ᵁ U) := by
  have hopen : (I.comap b).openComplement = b ⁻¹ᵁ U := by
    rw [Scheme.IdealSheafData.openComplement_comap, hboundary]
  refine ⟨inferInstance, inferInstance, hopen, ?_, ?_⟩
  · rw [← hopen]
    exact (I.comap b).isAffineHom_openComplement
  · rw [← hopen]
    exact (I.comap b).schemeTheoreticallyDense_openComplement

end AlgebraicGeometry.IsBlowup

namespace AlgebraicGeometry.Scheme.Modules

/-- If a quasicoherent module has no nonzero local sections supported on the inverse image of
an effective Cartier divisor, multiplying a blowup center by that divisor does not change the
module's strict transform. -/
theorem strictTransformModule_mul_eq_of_noSectionsSupportedOn
    {S S' X : Scheme.{u}} (I D : S.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι]
    (b : S' ⟶ S) [IsBlowup b I]
    (f : X ⟶ S) (ℱ : X.Modules) [ℱ.IsQuasicoherent]
    (hsections : ∀ (U : X.Opens) (s : ℱ.val.obj (op U)),
      SheafOfModules.localSectionSupport s ⊆
        {x : U | (x : X) ∈ ((D.comap f).support : Set X)} → s = 0) :
    strictTransformModule b (I.comap b) f ℱ =
      strictTransformModule b ((I * D).comap b) f ℱ := sorry

end AlgebraicGeometry.Scheme.Modules
