module

public import ReasLib.AlgebraicGeometry.Crystalline.Differentials

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Crystalline
open KaehlerDifferential.DeRham
open scoped AlgebraicGeometry RelativeDerivation

universe u

/-- On an affine small crystalline object mapping into an affine base open, sections of
the universal crystalline differential sheaf are uniquely linearly equivalent to the
ring-level divided-power differential module, compatibly with the universal derivations. -/
theorem CrystallineDifferentials.existsUnique_affineSectionsLinearEquiv
    {p : ℕ} [Fact (Nat.Prime p)]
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
    (Ω : CrystallineDifferentials S I γ h_compatible X x₀)
    (T : smallCrystallineSite S I γ h_compatible X x₀)
    [IsAffine T.obj.1.thickening]
    (V : S.affineOpens)
    (hTV : (⊤ : T.obj.1.thickening.Opens) ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V.1) :
    let W : T.obj.1.thickening.affineOpens := ⟨⊤, isAffineOpen_top T.obj.1.thickening⟩
    ∃! eΩ : Γ(Ω.module.obj T.obj.1, ⊤) ≃ₗ[Γ(T.obj.1.thickening, ⊤)]
      dividedPowerDifferential
        (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom (T.obj.1.gamma W),
      ∀ a : Γ(T.obj.1.thickening, ⊤),
        eΩ (((Ω.derivation.component T.obj.1).app (op ⊤)).d a) =
          dividedPowerDifferentialDerivation
            (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom (T.obj.1.gamma W) a := sorry

/-- Affine sections of the constructed universal owner, without an extra differential object. -/
theorem CrystallineDifferentials.canonical_existsUnique_affineSectionsLinearEquiv
    {p : ℕ} [Fact (Nat.Prime p)]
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
    (hTV : (⊤ : T.obj.1.thickening.Opens) ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V.1) :
    let W : T.obj.1.thickening.affineOpens := ⟨⊤, isAffineOpen_top T.obj.1.thickening⟩
    ∃! eΩ : Γ((CrystallineDifferentials.canonical S I γ h_compatible X x₀).module.obj T.obj.1, ⊤) ≃ₗ[Γ(T.obj.1.thickening, ⊤)]
      dividedPowerDifferential
        (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom (T.obj.1.gamma W),
      ∀ a : Γ(T.obj.1.thickening, ⊤),
        eΩ ((((CrystallineDifferentials.canonical S I γ h_compatible X x₀).derivation.component T.obj.1).app (op ⊤)).d a) =
          dividedPowerDifferentialDerivation
            (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom (T.obj.1.gamma W) a :=
  CrystallineDifferentials.existsUnique_affineSectionsLinearEquiv
    (p := p) (s := s) (h_p := h_p) (h_I_quasiCoherent := h_I_quasiCoherent)
    (CrystallineDifferentials.canonical S I γ h_compatible X x₀)
    T V hTV

/-- The affine formula on the actual small-site coefficient sheaf identifies
both its sections and the transported universal differential. All hypotheses of
the crystalline situation remain visible through the explicit base `B`. -/
theorem CrystallineDifferentials.existsUnique_smallAffineSectionsLinearEquiv
    {p : ℕ} [Fact p.Prime] (B : Base.{u} p)
    (Ω : CrystallineDifferentials B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed)
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed)
    [IsAffine T.obj.1.thickening]
    (V : B.scheme.affineOpens)
    (hTV : (⊤ : T.obj.1.thickening.Opens) ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V.1) :
    let W : T.obj.1.thickening.affineOpens := ⟨⊤, isAffineOpen_top T.obj.1.thickening⟩
    letI : Module Γ(T.obj.1.thickening, ⊤) ((Ω.smallModule B).val.obj (op T)) :=
      ((Ω.module.obj T.obj.1).val.obj (op ⊤)).isModule
    ∃! eΩ : (Ω.smallModule B).val.obj (op T) ≃ₗ[Γ(T.obj.1.thickening, ⊤)]
      dividedPowerDifferential
        (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom (T.obj.1.gamma W),
      ∀ a : Γ(T.obj.1.thickening, ⊤),
        eΩ ((Ω.smallDerivation B).component T a) =
          dividedPowerDifferentialDerivation
            (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom (T.obj.1.gamma W) a := by
  letI : Module Γ(T.obj.1.thickening, ⊤) ((Ω.smallModule B).val.obj (op T)) :=
    ((Ω.module.obj T.obj.1).val.obj (op ⊤)).isModule
  let e : (Ω.smallModule B).val.obj (op T) ≃ₗ[Γ(T.obj.1.thickening, ⊤)]
      Γ(Ω.module.obj T.obj.1, ⊤) := by
    refine { toFun := fun x ↦ x, invFun := fun x ↦ x, map_add' := ?_, map_smul' := ?_, left_inv := ?_, right_inv := ?_ }
    · intro x y; rfl
    · intro r x; rfl
    · intro x; rfl
    · intro x; rfl
  obtain ⟨e₀, h₀, hu₀⟩ :=
    (CrystallineDifferentials.existsUnique_affineSectionsLinearEquiv
      (p := p) (s := B.toSpec) (h_p := B.prime_nilpotent)
      (h_I_quasiCoherent := B.quasiCoherent) Ω T V hTV)
  refine ⟨e.trans e₀, ?_, ?_⟩
  · intro a
    exact h₀ a
  · intro q hq
    have hq' : ∀ a : Γ(T.obj.1.thickening, ⊤),
        (e.symm.trans q) ((Ω.derivation.component T.obj.1).d a) =
          dividedPowerDifferentialDerivation
            (T.obj.1.thickeningToBase.appLE V.1 ⊤ hTV).hom
              (T.obj.1.gamma ⟨⊤, isAffineOpen_top T.obj.1.thickening⟩) a := by
      intro a
      exact hq a
    have heq := hu₀ (e.symm.trans q) hq'
    apply LinearEquiv.ext
    intro x
    have hx := congrArg (fun f => f (e x)) heq
    simpa using hx

/-- The affine small-site formula for the canonically constructed differential
owner requires no supplied differential object or coefficient isomorphism. -/
theorem CrystallineDifferentials.canonical_existsUnique_smallAffineSectionsLinearEquiv
    {p : ℕ} [Fact p.Prime] (B : Base.{u} p)
    (T : smallCrystallineSite B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed)
    [IsAffine T.obj.1.thickening]
    (V : B.scheme.affineOpens)
    (hTV : (⊤ : T.obj.1.thickening.Opens) ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V.1) :
    let Ω := CrystallineDifferentials.canonical B.scheme B.ideal B.dividedPowers
      B.compatible B.source B.sourceToClosed
    let W : T.obj.1.thickening.affineOpens := ⟨⊤, isAffineOpen_top T.obj.1.thickening⟩
    letI : Module Γ(T.obj.1.thickening, ⊤) ((Ω.smallModule B).val.obj (op T)) :=
      ((Ω.module.obj T.obj.1).val.obj (op ⊤)).isModule
    ∃! eΩ : (Ω.smallModule B).val.obj (op T) ≃ₗ[Γ(T.obj.1.thickening, ⊤)]
      dividedPowerDifferential
        (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom (T.obj.1.gamma W),
      ∀ a : Γ(T.obj.1.thickening, ⊤),
        eΩ ((Ω.smallDerivation B).component T a) =
          dividedPowerDifferentialDerivation
            (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom (T.obj.1.gamma W) a :=
  CrystallineDifferentials.existsUnique_smallAffineSectionsLinearEquiv B
    (CrystallineDifferentials.canonical B.scheme B.ideal B.dividedPowers B.compatible
      B.source B.sourceToClosed) T V hTV

end
