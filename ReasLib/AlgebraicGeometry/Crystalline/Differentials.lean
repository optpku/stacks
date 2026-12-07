module

public import ReasLib.AlgebraicGeometry.Crystalline.Derivation
public import ReasLib.AlgebraicGeometry.Crystalline.SheafDerivation
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DividedPower
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DividedPower.Canonical

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Crystalline
open scoped AlgebraicGeometry RelativeDerivation

@[expose] public section

universe u

/-- The divided-power scheme carried by a crystalline thickening with a chosen
quasi-coherence proof for its ideal sheaf. -/
def CrystallineObject.toDividedPowerScheme
    {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
    (T : CRIS S I γ h_compatible X x₀)
    (h_quasiCoherent : T.ideal.toModule.IsQuasicoherent) :
    DividedPowerScheme :=
  { scheme := T.thickening
    ideal := T.ideal
    quasiCoherent := h_quasiCoherent
    dividedPowers := T.gamma
    compatible := T.thickening_compatible }

/-- The universal crystalline differential sheaf, its `S`-derivation, and the
explicit comparison morphisms to divided-power relative differentials. -/
structure CrystallineDifferentials.{u_1}
    (S : Scheme.{u_1}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u_1}) (x₀ : X ⟶ I.subscheme) where
  /-- The crystalline module sheaf underlying `Ω_X/S`. -/
  module : CrystallineModuleSheaf S I γ h_compatible X x₀
  /-- The universal divided-power `S`-derivation into the module sheaf. -/
  derivation : CrystallineModuleSheaf.SDerivation S I γ h_compatible X x₀ module
  /-- The canonical comparison morphism for every crystalline thickening and
  divided-power relative differential owner. -/
  comparison : ∀ (T : CRIS S I γ h_compatible X x₀)
      (h_quasiCoherent : T.ideal.toModule.IsQuasicoherent)
      (D : DividedPowerScheme.RelativeDifferentials
        (CrystallineObject.toDividedPowerScheme T h_quasiCoherent)
        S T.thickeningToBase),
      module.obj T ⟶ D.module
  /-- The comparison carries the universal derivation to the local divided-power derivation. -/
  comparison_derivation : ∀ (T : CRIS S I γ h_compatible X x₀)
    (h_quasiCoherent : T.ideal.toModule.IsQuasicoherent)
    (D : DividedPowerScheme.RelativeDifferentials
      (CrystallineObject.toDividedPowerScheme T h_quasiCoherent) S T.thickeningToBase),
    (derivation.component T).postcomp (comparison T h_quasiCoherent D).val =
      (d[T.thickeningToBase.toShHom]).postcomp D.quotient.val
  /-- Universal factorization through the crystalline derivation. -/
  universal : ∀ (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
      (D : CrystallineModuleSheaf.SDerivation S I γ h_compatible X x₀ F),
      ∃! q : CrystallineModuleMap S I γ h_compatible X x₀ module F,
        ∀ (T : CRIS S I γ h_compatible X x₀),
          (derivation.component T).postcomp (q.component T).val = D.component T

/-- Construct a universal crystalline differential owner from its sheaf,
derivation, comparison morphisms, and universal factorization property. -/
def CrystallineDifferentials.of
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
          (derivation.component T).postcomp (q.component T).val = D.component T) :
    CrystallineDifferentials S I γ h_compatible X x₀ :=
  { module, derivation, comparison, comparison_derivation, universal }

/-- Universal crystalline differentials carry the local divided-power derivations
and represent divided-power derivations into every crystalline coefficient. -/
theorem CrystallineDifferentials.spec
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (Ω : CrystallineDifferentials S I γ h_compatible X x₀) :
    (∀ (T : CRIS S I γ h_compatible X x₀)
      (h_quasiCoherent : T.ideal.toModule.IsQuasicoherent)
      (D : DividedPowerScheme.RelativeDifferentials
        (CrystallineObject.toDividedPowerScheme T h_quasiCoherent) S T.thickeningToBase),
      (Ω.derivation.component T).postcomp (Ω.comparison T h_quasiCoherent D).val =
        (d[T.thickeningToBase.toShHom]).postcomp D.quotient.val) ∧
    (∀ (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
      (D : CrystallineModuleSheaf.SDerivation S I γ h_compatible X x₀ F),
      ∃! q : CrystallineModuleMap S I γ h_compatible X x₀ Ω.module F,
        ∀ T : CRIS S I γ h_compatible X x₀,
          (Ω.derivation.component T).postcomp (q.component T).val = D.component T) :=
  ⟨Ω.comparison_derivation, Ω.universal⟩

/-- For a small crystalline object
`(U, T, δ)`, the universal crystalline differential sheaf restricts to the
canonical divided-power relative differential sheaf on `T`. -/
theorem CrystallineDifferentials.comparison_isIso
    (p : ℕ) [Fact (Nat.Prime p)]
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
    (Ω_XS : CrystallineDifferentials S I γ h_compatible X x₀)
    (D_T : DividedPowerScheme.RelativeDifferentials
      (CrystallineObject.toDividedPowerScheme T.obj.1 h_T_quasiCoherent)
      S T.obj.1.thickeningToBase) :
    IsIso (Ω_XS.comparison T.obj.1 h_T_quasiCoherent D_T) := sorry

/-- The comparison identifying the
restriction of `d_{X/S}` with `d_{T/S,δ}` carries the universal sectionwise
derivation to the canonical divided-power derivation on every affine open. -/
theorem CrystallineDifferentials.comparison_spec
    (p : ℕ) [Fact (Nat.Prime p)]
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
    (Ω_XS : CrystallineDifferentials S I γ h_compatible X x₀)
    (D_T : DividedPowerScheme.RelativeDifferentials
      (CrystallineObject.toDividedPowerScheme T.obj.1 h_T_quasiCoherent)
      S T.obj.1.thickeningToBase) :
    (Ω_XS.derivation.component T.obj.1).postcomp
        (Ω_XS.comparison T.obj.1 h_T_quasiCoherent D_T).val =
      (d[T.obj.1.thickeningToBase.toShHom]).postcomp D_T.quotient.val :=
  Ω_XS.comparison_derivation T.obj.1 h_T_quasiCoherent D_T

/-- The universal crystalline sheaf of
differentials `Ω_{X/S}` is locally quasi-coherent. -/
theorem CrystallineDifferentials.isLocallyQuasiCoherent
    (p : ℕ) [Fact (Nat.Prime p)]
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
    (Ω_XS : CrystallineDifferentials S I γ h_compatible X x₀) :
    CrystallineModuleSheaf.IsLocallyQuasiCoherent Ω_XS.module := sorry

/-- For a morphism of `Cris(X/S)` whose
thickening map `T ⟶ T'` is a closed immersion, the comparison
`c_φ : φ^*(Ω_{X/S})_{T'} ⟶ (Ω_{X/S})_T` is an epimorphism. -/
theorem CrystallineDifferentials.comparison_epi_of_closedImmersion
    (p : ℕ) [Fact (Nat.Prime p)]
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
    (Ω_XS : CrystallineDifferentials S I γ h_compatible X x₀)
    (T T' : smallCrystallineSite S I γ h_compatible X x₀)
    (φ : T ⟶ T')
    (h_closed : IsClosedImmersion φ.hom.thickening) :
    Epi (Ω_XS.module.comparison φ.hom) := sorry

/-- The universal crystalline differential coefficient has its intrinsic restriction and descent laws. -/
theorem CrystallineDifferentials.isCrisSheaf
    (p : ℕ) [Fact (Nat.Prime p)]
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
    (Ω_XS : CrystallineDifferentials S I γ h_compatible X x₀) :
    CrystallineModuleSheaf.IsCrisSheaf p s h_p
      (CrystallineModuleSheaf.restrictCrystallineModule Ω_XS.module) := sorry


namespace CrystallineDifferentials

noncomputable section

open CategoryTheory.Limits

section Construction

variable {S : Scheme.{u}} {I : S.IdealSheafData}
    {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
    {h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
      (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
        (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
    {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

/-- The canonical relation quotient on a crystalline thickening. -/
abbrev localDifferentials (T : CRIS S I γ h_compatible X x₀) :=
  DividedPowerScheme.RelativeDifferentials.canonical
    (CrystallineObject.toDividedPowerScheme T T.ideal.toModule_isQuasicoherent)
    S T.thickeningToBase

/-- The ordinary differential comparison, adjoint to pullback, followed by the
relation quotient on the source thickening. -/
def localComparisonAdjoint {A B : CRIS S I γ h_compatible X x₀}
    (φ : CrystallineObject.Hom A B) :
    Ω[B.thickeningToBase.toShHom] ⟶
      (Scheme.Modules.pushforward φ.thickening).obj (localDifferentials A).module :=
  RingedSpace.Hom.Differentials.comparisonAdjoint
    (⟨by simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom,
        Category.comp_id] using
        congrArg (fun f : A.thickening ⟶ S => f.toLRSHom.toShHom) φ.base_comm⟩ :
      CommSq φ.thickening.toShHom A.thickeningToBase.toShHom
        B.thickeningToBase.toShHom (𝟙 S.toRingedSpace)) ≫
    (Scheme.Modules.pushforward φ.thickening).map (localDifferentials A).quotient

/-- A crystalline morphism sends divided-power differential relations to zero
in the source relation quotient. -/
theorem localComparisonAdjoint_relations {A B : CRIS S I γ h_compatible X x₀}
    (φ : CrystallineObject.Hom A B) :
    DividedPowerScheme.RelativeDifferentials.relationInclusion
        (CrystallineObject.toDividedPowerScheme B B.ideal.toModule_isQuasicoherent)
        S B.thickeningToBase ≫ localComparisonAdjoint φ = 0 := sorry

/-- The comparison on relation quotients, constructed by cokernel descent and adjunction. -/
def localComparison {A B : CRIS S I γ h_compatible X x₀}
    (φ : CrystallineObject.Hom A B) :
    (Scheme.Modules.pullback φ.thickening).obj (localDifferentials B).module ⟶
      (localDifferentials A).module :=
  ((Scheme.Modules.pullbackPushforwardAdjunction φ.thickening).homEquiv _ _).symm
    (cokernel.desc
      (DividedPowerScheme.RelativeDifferentials.relationInclusion
        (CrystallineObject.toDividedPowerScheme B B.ideal.toModule_isQuasicoherent)
        S B.thickeningToBase)
      (localComparisonAdjoint φ) (localComparisonAdjoint_relations φ))

/-- The canonical comparisons respect identity morphisms. -/
theorem localComparison_id (A : CRIS S I γ h_compatible X x₀) :
    localComparison (CrystallineObject.Hom.id A) =
      (Scheme.Modules.pullbackId A.thickening).hom.app (localDifferentials A).module := sorry

/-- The canonical comparisons respect composition. -/
theorem localComparison_comp {A B C : CRIS S I γ h_compatible X x₀}
    (φ : CrystallineObject.Hom A B) (ψ : CrystallineObject.Hom B C) :
    localComparison (CrystallineObject.Hom.comp φ ψ) =
      (Scheme.Modules.pullbackComp φ.thickening ψ.thickening).inv.app
          (localDifferentials C).module ≫
        (Scheme.Modules.pullback φ.thickening).map (localComparison ψ) ≫
          localComparison φ := sorry

/-- The crystalline differential coefficient, assembled from the canonical local relation quotients. -/
def canonicalModuleSheaf : CrystallineModuleSheaf S I γ h_compatible X x₀ where
  obj T := (localDifferentials T).module
  comparison := localComparison
  comparison_id := localComparison_id
  comparison_comp := localComparison_comp

/-- The quotient derivations commute with the canonical crystalline comparisons. -/
theorem canonicalDerivation_natural {A B : CRIS S I γ h_compatible X x₀}
    (φ : CrystallineObject.Hom A B) :
    (Scheme.Modules.pullback φ.thickening).map
        (RingedSpace.Hom.differentialDesc B.thickeningToBase.toShHom
          ((d[B.thickeningToBase.toShHom]).postcomp (localDifferentials B).quotient.val)) ≫
      localComparison φ =
    RingedSpace.Hom.Differentials.comparison
      (⟨by simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom,
          Category.comp_id] using
          congrArg (fun f : A.thickening ⟶ S => f.toLRSHom.toShHom) φ.base_comm⟩ :
        CommSq φ.thickening.toShHom A.thickeningToBase.toShHom
          B.thickeningToBase.toShHom (𝟙 S.toRingedSpace)) ≫
      RingedSpace.Hom.differentialDesc A.thickeningToBase.toShHom
        ((d[A.thickeningToBase.toShHom]).postcomp (localDifferentials A).quotient.val) := sorry

/-- The universal derivation into the explicitly constructed crystalline coefficient. -/
def canonicalDerivation :
    CrystallineModuleSheaf.SDerivation S I γ h_compatible X x₀ canonicalModuleSheaf where
  component T := (d[T.thickeningToBase.toShHom]).postcomp (localDifferentials T).quotient.val
  natural := canonicalDerivation_natural
  dividedPower T := (localDifferentials T).quotient_isDividedPower

/-- The local relation quotients represent crystalline divided-power derivations. -/
theorem canonical_universal (F : CrystallineModuleSheaf S I γ h_compatible X x₀)
    (D : CrystallineModuleSheaf.SDerivation S I γ h_compatible X x₀ F) :
    ∃! q : CrystallineModuleMap S I γ h_compatible X x₀ canonicalModuleSheaf F,
      ∀ T : CRIS S I γ h_compatible X x₀,
        (canonicalDerivation.component T).postcomp (q.component T).val =
          D.component T := sorry

end Construction

/-- Construct the universal crystalline differentials from the geometric setup alone.
Its modules are the canonical local relation cokernels and all comparison maps
are explicit cokernel descents; the universal property supplies no data. -/
def canonical
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme) :
    CrystallineDifferentials S I γ h_compatible X x₀ where
  module := canonicalModuleSheaf
  derivation := canonicalDerivation
  comparison T hT D := DividedPowerScheme.RelativeDifferentials.desc
    (CrystallineObject.toDividedPowerScheme T hT) S T.thickeningToBase D.module
    ⟨(d[T.thickeningToBase.toShHom]).postcomp D.quotient.val, D.quotient_isDividedPower⟩
  comparison_derivation T hT D := DividedPowerScheme.RelativeDifferentials.desc_fac
    (CrystallineObject.toDividedPowerScheme T hT) S T.thickeningToBase D.module
    ⟨(d[T.thickeningToBase.toShHom]).postcomp D.quotient.val, D.quotient_isDividedPower⟩
  universal := canonical_universal

/-- On every thickening the canonical owner is definitionally the local relation quotient. -/
theorem canonical_obj
    (p : ℕ) [Fact (Nat.Prime p)]
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
      (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
        (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (h_I_quasiCoherent : I.toModule.IsQuasicoherent)
    (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
    (T : CRIS S I γ h_compatible X x₀) :
    (canonical S I γ h_compatible X x₀).module.obj T =
      (localDifferentials T).module := rfl

/-- The local comparison for the constructed universal owner needs no supplied Ω. -/
theorem canonical_comparison_isIso
    (p : ℕ) [Fact (Nat.Prime p)]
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
      S T.obj.1.thickeningToBase) :
    IsIso ((canonical S I γ h_compatible X x₀).comparison T.obj.1 h_T_quasiCoherent D_T) :=
  comparison_isIso p S I γ h_compatible h_I_quasiCoherent s X x₀ h_p T
    h_T_quasiCoherent (canonical S I γ h_compatible X x₀) D_T


/-- The constructed owner carries the canonical local derivation. -/
theorem canonical_comparison_spec
    (p : ℕ) [Fact (Nat.Prime p)]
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
      S T.obj.1.thickeningToBase) :
    ((canonical S I γ h_compatible X x₀).derivation.component T.obj.1).postcomp
        ((canonical S I γ h_compatible X x₀).comparison T.obj.1 h_T_quasiCoherent D_T).val =
      (d[T.obj.1.thickeningToBase.toShHom]).postcomp D_T.quotient.val :=
  comparison_spec p S I γ h_compatible h_I_quasiCoherent s X x₀ h_p T
    h_T_quasiCoherent (canonical S I γ h_compatible X x₀) D_T

end

end CrystallineDifferentials

end


@[expose] public section

namespace CrystallineDifferentials

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)
  (Ω : CrystallineDifferentials B.scheme B.ideal B.dividedPowers B.compatible
    B.source B.sourceToClosed)

/-- The universal crystalline differential family restricts to a genuine sheaf
on the small site. The quasi-coherent base ideal and prime-local hypotheses
are supplied by `B`; they are distinct from the ideals of the thickenings. -/
theorem restrict_isCrisSheaf :
    CrystallineModuleSheaf.IsCrisSheaf p B.toSpec B.prime_nilpotent
      (CrystallineModuleSheaf.restrictCrystallineModule Ω.module) :=
  isCrisSheaf p B.scheme B.ideal B.dividedPowers B.compatible B.quasiCoherent
    B.toSpec B.source B.sourceToClosed B.prime_nilpotent Ω

/-- The actual small-site coefficient sheaf of universal differentials, obtained
from the given family by the canonical section construction. -/
noncomputable abbrev smallModule : SheafOfModules.{u}
    (smallStructureSheaf (S := B.scheme) (I := B.ideal) (γ := B.dividedPowers)
      (h_compatible := B.compatible) (X := B.source) (x₀ := B.sourceToClosed)) :=
  CrystallineModuleSheaf.smallCoefficients p B.toSpec B.prime_nilpotent Ω.module
    (Ω.restrict_isCrisSheaf B)

/-- The universal family derivation, restricted and transported to the actual
small crystalline coefficient sheaf appearing in Definition 07IX. -/
def smallDerivation : AlgebraicGeometry.Scheme.Crystalline.SDerivation B (Ω.smallModule B) :=
  Ω.derivation.toSmall B Ω.module (Ω.restrict_isCrisSheaf B)

/-- The small differential coefficient is exactly the original module's sections
on every small thickening, with no supplied coefficient isomorphism. -/
theorem smallModule_obj
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) :
    (Ω.smallModule B).val.obj (Opposite.op T) =
      (Ω.module.obj T.obj.1).val.obj (Opposite.op ⊤) := rfl

/-- The scalar action on the small coefficient is the original action on sections. -/
theorem smallModule_smul
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed)
    (r : (smallStructureSheaf (S := B.scheme) (I := B.ideal)
      (γ := B.dividedPowers) (h_compatible := B.compatible)
      (X := B.source) (x₀ := B.sourceToClosed)).obj.obj (Opposite.op T))
    (m : (Ω.smallModule B).val.obj (Opposite.op T)) :
    r • m = (r • m : (Ω.module.obj T.obj.1).val.obj (Opposite.op ⊤)) := rfl

/-- The transported universal derivation has the original section formula. -/
theorem smallDerivation_component
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) (a : Γ(T.obj.1.thickening, ⊤)) :
    (Ω.smallDerivation B).component T a = (Ω.derivation.component T.obj.1).d a := rfl

/-- Under the canonical local comparison, the actual small-site derivation
is the divided-power differential on the thickening. -/
theorem smallDerivation_comparison
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed)
    (hT : T.obj.1.ideal.toModule.IsQuasicoherent)
    (D : DividedPowerScheme.RelativeDifferentials
      (CrystallineObject.toDividedPowerScheme T.obj.1 hT)
      B.scheme T.obj.1.thickeningToBase)
    (a : Γ(T.obj.1.thickening, ⊤)) :
    (Ω.comparison T.obj.1 hT D).val.app (Opposite.op ⊤)
        ((Ω.smallDerivation B).component T a) =
      ((d[T.obj.1.thickeningToBase.toShHom]).postcomp D.quotient.val).d a := by
  exact congrArg (fun E : RingedSpace.Hom.derivations
      T.obj.1.thickeningToBase.toShHom D.module => E.d (X := Opposite.op ⊤) a)
    (Ω.comparison_derivation T.obj.1 hT D)

/-- 07IZ simultaneously identifies the differential coefficient and its
universal derivation. The source of the displayed section map is the actual
small-site sheaf `smallModule`, as recorded by `smallModule_obj`. -/
theorem small_restriction
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed)
    (hT : T.obj.1.ideal.toModule.IsQuasicoherent)
    (D : DividedPowerScheme.RelativeDifferentials
      (CrystallineObject.toDividedPowerScheme T.obj.1 hT)
      B.scheme T.obj.1.thickeningToBase) :
    IsIso (Ω.comparison T.obj.1 hT D) ∧
      ∀ a : Γ(T.obj.1.thickening, ⊤),
        (Ω.comparison T.obj.1 hT D).val.app (Opposite.op ⊤)
            ((Ω.smallDerivation B).component T a) =
          ((d[T.obj.1.thickeningToBase.toShHom]).postcomp D.quotient.val).d a :=
  ⟨comparison_isIso p B.scheme B.ideal B.dividedPowers B.compatible
      B.quasiCoherent B.toSpec B.source B.sourceToClosed B.prime_nilpotent T hT Ω D,
    Ω.smallDerivation_comparison B T hT D⟩

end CrystallineDifferentials

end
