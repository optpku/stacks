module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Pullback

/-!
# Proper closed subsets over a base scheme

This leaf defines properness over a base for a closed subset through its
canonical reduced induced closed subscheme. The definition is a transparent
view of Mathlib's `IsProper` predicate. The source terminology requires local finite
type; `ReducedIsProperOver` records the general reduced-subscheme property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

namespace ClosedSubset

/-- The reduced induced closed subscheme on `Z` is proper over the base.
This property makes sense for an arbitrary ambient morphism. -/
abbrev ReducedIsProperOver
    {X S : Scheme.{u}} (f : X ⟶ S) (Z : TopologicalSpace.Closeds X) : Prop :=
  IsProper ((Scheme.ClosedSubschemeStructure.reduced Z).ι ≫ f)

/-- A closed subset of a scheme locally of finite type over `S` is proper over `S`
when its reduced induced closed subscheme is proper over `S`. -/
@[stacks 0CYM]
abbrev IsProperOver
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (Z : TopologicalSpace.Closeds X) : Prop :=
  ReducedIsProperOver f Z

/-- Properness over a base is inherited by closed subsets. -/
theorem IsProperOver.mono
    {X S : Scheme.{u}} {f : X ⟶ S} [LocallyOfFiniteType f]
    {Y Z : TopologicalSpace.Closeds X} (hYZ : Y ≤ Z) [hZ : IsProperOver f Z] :
    IsProperOver f Y := by
  change IsProper ((Scheme.IdealSheafData.vanishingIdeal Y).subschemeι ≫ f)
  rw [← Scheme.IdealSheafData.inclusion_subschemeι
    (Scheme.IdealSheafData.vanishingIdeal_antimono hYZ), Category.assoc]
  exact MorphismProperty.comp_mem (@IsProper)
    (Scheme.IdealSheafData.inclusion
      (Scheme.IdealSheafData.vanishingIdeal_antimono hYZ))
    ((Scheme.IdealSheafData.vanishingIdeal Z).subschemeι ≫ f)
    inferInstance hZ

/-- Properness of a closed subset over a base is equivalent to properness for some, equivalently
every, closed-subscheme structure with the same underlying closed subset. -/
@[stacks 0CYL]
theorem isProperOver_tfae
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f]
    (Z : TopologicalSpace.Closeds X) :
    List.TFAE [
      IsProperOver f Z,
      ∃ T : Scheme.ClosedSubschemeStructure Z, IsProper (T.ι ≫ f),
      ∀ T : Scheme.ClosedSubschemeStructure Z, IsProper (T.ι ≫ f)
    ] := sorry

/-- Properness of a closed subset over a base is preserved by inverse image in a cartesian
square. -/
theorem IsProperOver.preimage
    {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback g' f' f g)
    [hf : LocallyOfFiniteType f] (Z : TopologicalSpace.Closeds X)
    [IsProperOver f Z] :
    @IsProperOver _ _ f'
      (MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq hf)
      (Z.preimage g'.continuous) := by
  let T := Scheme.ClosedSubschemeStructure.reduced Z
  letI : LocallyOfFiniteType f' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq hf
  have hpb := (IsPullback.of_hasPullback g' T.ι).flip.paste_vert sq
  haveI : IsProper (pullback.fst g' T.ι ≫ f') :=
    MorphismProperty.of_isPullback (P := @IsProper) hpb inferInstance
  haveI : IsProper ((T.comap g').ι ≫ f') := by
    rw [← T.comapIso_hom_fst g', Category.assoc]
    infer_instance
  have h : ∃ T' : Scheme.ClosedSubschemeStructure (Z.preimage g'.continuous),
      IsProper (T'.ι ≫ f') := ⟨T.comap g', inferInstance⟩
  exact ((isProperOver_tfae f' (Z.preimage g'.continuous)).out 1 0).mp h

end ClosedSubset

end AlgebraicGeometry
