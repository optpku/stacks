module

public import ReasLib.AlgebraicGeometry.Crystalline.Differentials

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline CrystallineModuleSheaf
open scoped AlgebraicGeometry RelativeDerivation

universe u v w

#check (CrystallineDifferentials.of : ∀
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (module : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (derivation : CrystallineModuleSheaf.SDerivation S I γ h_compatible X x₀ module)
    (comparison : ∀ (T : CRIS S I γ h_compatible X x₀)
      (h_quasiCoherent : T.ideal.toModule.IsQuasicoherent)
      (D : DividedPowerScheme.RelativeDifferentials
        (CrystallineObject.toDividedPowerScheme T h_quasiCoherent)
        S T.thickeningToBase),
      module.obj T ⟶ D.module)
    (comparison_derivation : ∀ (T : CRIS S I γ h_compatible X x₀)
    (h_quasiCoherent : T.ideal.toModule.IsQuasicoherent)
    (D : DividedPowerScheme.RelativeDifferentials
      (CrystallineObject.toDividedPowerScheme T h_quasiCoherent) S T.thickeningToBase),
    (derivation.component T).postcomp (comparison T h_quasiCoherent D).val =
      (d[T.thickeningToBase.toShHom]).postcomp D.quotient.val)
    (universal : ∀ (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
      (D : CrystallineModuleSheaf.SDerivation S I γ h_compatible X x₀ F),
      ∃! q : CrystallineModuleMap S I γ h_compatible X x₀ module F,
        ∀ (T : CRIS S I γ h_compatible X x₀),
          (derivation.component T).postcomp (q.component T).val = D.component T),
    CrystallineDifferentials S I γ h_compatible X x₀)


#check @CrystallineDifferentials.restrict_isCrisSheaf
#check @CrystallineDifferentials.smallModule
#check @CrystallineDifferentials.smallDerivation
