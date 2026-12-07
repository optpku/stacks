module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Crystalline.Differentials.Affine

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Crystalline
open KaehlerDifferential.DeRham
open scoped AlgebraicGeometry RelativeDerivation

universe u

/- Lemma 60.12.4: affine sections of the universal crystalline differential sheaf
are identified with the ring-level divided-power differentials. -/
@[stacks 07J0]
#check (CrystallineDifferentials.canonical_existsUnique_affineSectionsLinearEquiv :
    ∀ {p : ℕ} [Fact (Nat.Prime p)]
    {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {h_I_quasiCoherent : I.toModule.IsQuasicoherent}
    {s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p)))}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    {h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U))}
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    [IsAffine T.obj.1.thickening]
    (V : S.affineOpens)
    (hTV : (⊤ : T.obj.1.thickening.Opens) ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V.1),
    let W : T.obj.1.thickening.affineOpens := ⟨⊤, isAffineOpen_top T.obj.1.thickening⟩
    ∃! eΩ : Γ((CrystallineDifferentials.canonical S I γ h_compatible X x₀).module.obj T.obj.1, ⊤) ≃ₗ[Γ(T.obj.1.thickening, ⊤)]
      dividedPowerDifferential
        (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom (T.obj.1.gamma W),
      ∀ a : Γ(T.obj.1.thickening, ⊤),
        eΩ ((((CrystallineDifferentials.canonical S I γ h_compatible X x₀).derivation.component T.obj.1).app (op ⊤)).d a) =
          dividedPowerDifferentialDerivation
            (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom (T.obj.1.gamma W) a)

end

/- The affine formula is also available through the actual small-site owner. -/
@[stacks 07J0]
#check @CrystallineDifferentials.existsUnique_smallAffineSectionsLinearEquiv
#check @CrystallineDifferentials.canonical_existsUnique_smallAffineSectionsLinearEquiv
