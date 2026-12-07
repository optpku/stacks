module

public import ReasLib.AlgebraicGeometry.Scheme.Module.GlobalSections.BasicOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Localization

/-!
# Localized twisted sections on quasi-compact schemes
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.GradedSections

variable {X : Scheme.{u}}

/-- On a quasi-compact scheme, the canonical comparison from localized twisted global sections
to sections on the nonvanishing open is injective. -/
theorem localizedTwistedComparison_injective
    [CompactSpace X] (L : X.Modules) [Invertible L]
    (F : X.Modules) [F.IsQuasicoherent] (s : Γ(L, ⊤)) :
    Function.Injective (localizedTwistedComparison L F s) := sorry

/-- On a quasi-compact and quasi-separated scheme, the canonical comparison from localized
twisted global sections to sections on the nonvanishing open is bijective. -/
theorem localizedTwistedComparison_bijective
    [CompactSpace X] [QuasiSeparatedSpace X]
    (L : X.Modules) [Invertible L]
    (F : X.Modules) [F.IsQuasicoherent] (s : Γ(L, ⊤)) :
    Function.Bijective (localizedTwistedComparison L F s) := sorry

/-- For the tensor-unit module on a quasi-compact and quasi-separated scheme, the canonical
comparison from localized twisted global sections to sections on the nonvanishing open is
bijective. -/
theorem localizedTwistedComparison_unit_bijective
    [CompactSpace X] [QuasiSeparatedSpace X]
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    Function.Bijective (localizedTwistedComparison L (𝟙_ X.Modules) s) := sorry

/-- For qcqs schemes the canonical ring comparison is bijective, via the canonical unit
localization equivalence and the tensor-unit case of the module comparison. -/
theorem localizedSectionRingComparison_bijective
    [CompactSpace X] [QuasiSeparatedSpace X]
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    Function.Bijective (localizedSectionRingComparison L s) :=
  (nonvanishingUnitSectionsEquiv L s).bijective.comp
    ((localizedTwistedComparison_unit_bijective L s).comp
      (unitLocalizationEquiv L s).bijective)

/-- The specified canonical ring morphism is an isomorphism on a qcqs scheme. -/
theorem localizedSectionRingComparison_isIso
    [CompactSpace X] [QuasiSeparatedSpace X]
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    IsIso (CommRingCat.ofHom (localizedSectionRingComparison L s)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact localizedSectionRingComparison_bijective L s

/-- The canonical qcqs ring isomorphism of Stacks 01PW. Its inverse is the unique inverse of
the specified ring map, rather than an arbitrarily chosen ring isomorphism. -/
noncomputable def localizedSectionRingIso
    [CompactSpace X] [QuasiSeparatedSpace X]
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    CommRingCat.of (localizedSectionRing L s) ≅
      X.presheaf.obj (Opposite.op (RingedSpace.sectionNonvanishingOpen X.toRingedSpace L
        (RingedSpace.sectionFromTop L s))) :=
  letI := localizedSectionRingComparison_isIso L s
  asIso (CommRingCat.ofHom (localizedSectionRingComparison L s))

/-- The canonical isomorphism has the specified comparison as its forward ring map. -/
@[simp] theorem localizedSectionRingIso_hom
    [CompactSpace X] [QuasiSeparatedSpace X]
    (L : X.Modules) [Invertible L] (s : Γ(L, ⊤)) :
    (localizedSectionRingIso L s).hom =
      CommRingCat.ofHom (localizedSectionRingComparison L s) := rfl

end AlgebraicGeometry.Scheme.Modules.GradedSections
