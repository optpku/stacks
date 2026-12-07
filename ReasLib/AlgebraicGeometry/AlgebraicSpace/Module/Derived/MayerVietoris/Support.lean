module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.LowerShriek.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ElementaryDistinguishedSquare

/-! # Derived adjunction isomorphisms with support

On an elementary distinguished square, support on the closed complement makes the
canonical derived adjunction maps and the lower-shriek-to-pushforward comparison invertible.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived
open AlgebraicGeometry.AlgebraicSpace.IsElementaryDistinguishedSquare

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {U V X : AlgebraicSpace S}

/-- The derived restriction–pushforward unit is invertible on a module supported on the
complement of the open subspace in an elementary distinguished square. -/
theorem isIso_restrictPushforwardDerived_unit (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] (E : ModuleDerived X)
    (hE : IsSupportedOn E (toOpenSubspace j f).pointsSetᶜ) :
    IsIso ((restrictPushforwardDerivedAdjunction f).unit.app E) :=
  sorry

/-- The derived lower-shriek counit is invertible on a module supported on the
complement of the open subspace in an elementary distinguished square. -/
theorem isIso_lowerShriekDerived_counit (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] (E : ModuleDerived X)
    (hE : IsSupportedOn E (toOpenSubspace j f).pointsSetᶜ) :
    IsIso ((lowerShriekDerivedAdjunction f).counit.app E) :=
  sorry

/-- The derived lower-shriek unit is invertible on a module supported above the
complement of the open subspace in an elementary distinguished square. -/
theorem isIso_lowerShriekDerived_unit (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] (F : ModuleDerived V)
    (hF : IsSupportedOn F (Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ)) :
    IsIso ((lowerShriekDerivedAdjunction f).unit.app F) :=
  sorry

/-- The derived restriction–pushforward counit is invertible on a module supported above
the complement of the open subspace in an elementary distinguished square. -/
theorem isIso_restrictPushforwardDerived_counit (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] (F : ModuleDerived V)
    (hF : IsSupportedOn F (Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ)) :
    IsIso ((restrictPushforwardDerivedAdjunction f).counit.app F) :=
  sorry

/-- For a module supported above the closed complement in an elementary distinguished
square, there is a unique lower-shriek-to-pushforward morphism whose adjunction transpose
is the two-sided inverse of the lower-shriek unit, and this morphism is invertible. -/
theorem existsUnique_lowerShriekDerived_pushforwardDerived_comparison
    (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] (F : ModuleDerived V)
    (hF : IsSupportedOn F (Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ)) :
    ∃! c : (lowerShriekDerived f).obj F ⟶ (moduleDerivedPushforward f).obj F,
      let a := ((restrictPushforwardDerivedAdjunction f).homEquiv
        ((lowerShriekDerived f).obj F) F).symm c
      ((lowerShriekDerivedAdjunction f).unit.app F ≫ a = 𝟙 F) ∧
        (a ≫ (lowerShriekDerivedAdjunction f).unit.app F =
          𝟙 ((restrictFunctorDerived f).obj ((lowerShriekDerived f).obj F))) ∧
        IsIso c :=
  sorry

/-- The specified comparison is the transpose of the inverse of the lower-shriek unit.
No choice of a morphism from an existence theorem is involved. -/
def supportedLowerShriekPushforwardComparison
    (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] (F : ModuleDerived V)
    (hF : IsSupportedOn F (Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ)) :
    (lowerShriekDerived f).obj F ⟶ (moduleDerivedPushforward f).obj F := by
  let e := @asIso _ _ _ _ ((lowerShriekDerivedAdjunction f).unit.app F)
    (isIso_lowerShriekDerived_unit j f F hF)
  exact ((restrictPushforwardDerivedAdjunction f).homEquiv _ _) e.inv

/-- The specified comparison has the required transpose and is invertible. -/
theorem supportedLowerShriekPushforwardComparison_spec
    (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] (F : ModuleDerived V)
    (hF : IsSupportedOn F (Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ)) :
    let c := supportedLowerShriekPushforwardComparison j f F hF
    let a := ((restrictPushforwardDerivedAdjunction f).homEquiv
      ((lowerShriekDerived f).obj F) F).symm c
    ((lowerShriekDerivedAdjunction f).unit.app F ≫ a = 𝟙 F) ∧
      (a ≫ (lowerShriekDerivedAdjunction f).unit.app F =
        𝟙 ((restrictFunctorDerived f).obj ((lowerShriekDerived f).obj F))) ∧
      IsIso c := by
  let e := @asIso _ _ _ _ ((lowerShriekDerivedAdjunction f).unit.app F)
    (isIso_lowerShriekDerived_unit j f F hF)
  obtain ⟨c, hc, _⟩ := existsUnique_lowerShriekDerived_pushforwardDerived_comparison j f F hF
  have ha : ((restrictPushforwardDerivedAdjunction f).homEquiv
      ((lowerShriekDerived f).obj F) F).symm c =
      e.inv := by
    apply (cancel_mono e.hom).mp
    exact hc.2.1.trans e.inv_hom_id.symm
  have heq : c = supportedLowerShriekPushforwardComparison j f F hF := by
    apply ((restrictPushforwardDerivedAdjunction f).homEquiv _ _).symm.injective
    simpa [supportedLowerShriekPushforwardComparison, e] using ha
  simpa only [heq] using hc

/-- The supported restriction isomorphism has the adjunction counit as its forward map. -/
def supportedPushforwardRestrictionIso
    (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] (F : ModuleDerived V)
    (hF : IsSupportedOn F (Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ)) :
    (restrictFunctorDerived f).obj ((moduleDerivedPushforward f).obj F) ≅ F := by
  exact @asIso _ _ _ _ ((restrictPushforwardDerivedAdjunction f).counit.app F)
    (isIso_restrictPushforwardDerived_counit j f F hF)

/-- The supported lower-shriek/pushforward isomorphism with its specified forward map. -/
def supportedLowerShriekPushforwardIso
    (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]
    [IsElementaryDistinguishedSquare j f] (F : ModuleDerived V)
    (hF : IsSupportedOn F (Points.map f ⁻¹' (toOpenSubspace j f).pointsSetᶜ)) :
    (lowerShriekDerived f).obj F ≅ (moduleDerivedPushforward f).obj F := by
  exact @asIso _ _ _ _ (supportedLowerShriekPushforwardComparison j f F hF)
    (supportedLowerShriekPushforwardComparison_spec j f F hF).2.2

end AlgebraicGeometry.AlgebraicSpace.Modules
