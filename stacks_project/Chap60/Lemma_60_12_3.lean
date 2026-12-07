module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Crystalline.Differentials

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline CrystallineModuleSheaf
open scoped AlgebraicGeometry RelativeDerivation

universe u v w

/- Lemma 60.12.3 (1) -/
@[stacks 07IZ]
#check (CrystallineDifferentials.canonical_comparison_isIso : ∀ (p : ℕ) [Fact (Nat.Prime p)]
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (h_I_quasiCoherent : I.toModule.IsQuasicoherent)
    (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (h_T_quasiCoherent : T.obj.1.ideal.toModule.IsQuasicoherent)
    (D_T : DividedPowerScheme.RelativeDifferentials
      (CrystallineObject.toDividedPowerScheme T.obj.1 h_T_quasiCoherent)
      S T.obj.1.thickeningToBase),
    IsIso ((CrystallineDifferentials.canonical S I γ h_compatible X x₀).comparison T.obj.1 h_T_quasiCoherent D_T))

/- Lemma 60.12.3 (2) -/
@[stacks 07IZ]
#check (CrystallineDifferentials.canonical_comparison_spec : ∀ (p : ℕ) [Fact (Nat.Prime p)]
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (h_I_quasiCoherent : I.toModule.IsQuasicoherent)
    (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    (h_T_quasiCoherent : T.obj.1.ideal.toModule.IsQuasicoherent)
    (D_T : DividedPowerScheme.RelativeDifferentials
      (CrystallineObject.toDividedPowerScheme T.obj.1 h_T_quasiCoherent)
      S T.obj.1.thickeningToBase),
    ((CrystallineDifferentials.canonical S I γ h_compatible X x₀).derivation.component T.obj.1).postcomp
        ((CrystallineDifferentials.canonical S I γ h_compatible X x₀).comparison T.obj.1 h_T_quasiCoherent D_T).val =
      (d[T.obj.1.thickeningToBase.toShHom]).postcomp D_T.quotient.val)


/- The small coefficient and transported d are exposed together by 07IZ. -/
@[stacks 07IZ]
#check @CrystallineDifferentials.small_restriction
#check @CrystallineDifferentials.smallModule_obj
#check @CrystallineDifferentials.smallModule_smul
#check @CrystallineDifferentials.smallDerivation_component
