module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Segre
public import Mathlib.CategoryTheory.MorphismProperty.Composition
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Comparison
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective.Composition

/-!
# Composition of projective scheme morphisms

This file collects the composition APIs for projective and H-projective morphisms.

Locally projective morphisms are not stable under composition, even over an affine,
Noetherian final target. In the Hironaka example of Stacks, Tags 08J0 and 08J1,
`V → ℙ³_ℂ` is locally projective and `ℙ³_ℂ → Spec ℂ` is projective, but `V → Spec ℂ`
is not projective. Since `Spec ℂ` has only one nonempty open, the composite is not
locally projective either.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The composite of two projective morphisms is projective when the final target is
quasi-compact and quasi-separated (Stacks, Tag 0C4P). -/
theorem Projective.comp
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    [CompactSpace Z] [QuasiSeparatedSpace Z]
    (hf : Projective f) (hg : Projective g) :
    Projective (f ≫ g) := by
  letI : IsProper f := hf.isProper
  letI : IsProper g := hg.isProper
  exact (projective_iff_quasiProjective_and_isProper (f ≫ g)).2
    ⟨QuasiProjective.comp hf.toQuasiProjective hg.toQuasiProjective, inferInstance⟩

/-- Typeclass form of projective composition over a quasi-compact, quasi-separated target. -/
instance projective_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [CompactSpace Z] [QuasiSeparatedSpace Z]
    [Projective f] [Projective g] :
    Projective (f ≫ g) :=
  Projective.comp inferInstance inferInstance

/-- H-projective morphisms are stable under composition. -/
instance hProjective_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition @HProjective := sorry

/-- The composite of two H-projective morphisms is H-projective. -/
theorem HProjective.comp
    {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : HProjective f) (hg : HProjective g) :
    HProjective (f ≫ g) :=
  MorphismProperty.comp_mem (@HProjective) f g hf hg

/-- Typeclass form of closure of H-projective morphisms under composition. -/
@[stacks 01WE, instance]
theorem hProjective_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [HProjective f] [HProjective g] :
    HProjective (f ≫ g) :=
  HProjective.comp inferInstance inferInstance

namespace Projective

/-- A closed immersion followed by a projective morphism is projective. -/
theorem comp_of_isClosedImmersion
    {X Y S : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ S}
    (hf : IsClosedImmersion f) [Projective g] :
    Projective (f ≫ g) := by
  obtain ⟨P, π, ℰ, hfinite, hqc, hrep, i, hi⟩ :=
    (inferInstance : Projective g).exists_presentation
  letI : IsClosedImmersion f := hf
  letI : IsClosedImmersion i := hi.isClosedImmersion
  refine ⟨⟨P, π, ℰ, hfinite, hqc, hrep, f ≫ i, ?_⟩⟩
  exact ⟨inferInstance, by rw [Category.assoc, hi.comp_eq]⟩

end Projective

end AlgebraicGeometry
