module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Sections

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RelativePicard

/-- The pullback map on Picard groups is injective when every base change has
an isomorphic pushforward of its structure sheaf. -/
theorem picardPullback_injective_of_structureSheafPushforward_iso
    {S : Scheme.{u}} (X : Over S)
    (h_structure : ∀ T : Over S,
      IsIso (RingedSpace.Hom.commRingSheafPushforwardMap
        (pullback.fst T.hom X.hom).toShHom))
    (T : Over S) :
    Function.Injective (Scheme.Hom.picardPullback (pullback.fst T.hom X.hom)) := sorry

/-- A class maps to the basepoint of the sheafified relative Picard presheaf exactly
when it lies in the range of pullback from the base scheme. -/
theorem toSheafify_eq_basepoint_iff_mem_range_picardPullback
    {S : Scheme.{u}} (X : Over S)
    (h_structure : ∀ T : Over S,
      IsIso (RingedSpace.Hom.commRingSheafPushforwardMap
        (pullback.fst T.hom X.hom).toShHom))
    (T : Over S) (L : (T ⊗ X).left.PicardGroup) :
    ((Scheme.fppfTopology.over S).toSheafify (presheaf X)).app (op T) L =
        ((Scheme.fppfTopology.over S).toSheafify (presheaf X)).app (op T)
          (0 : (T ⊗ X).left.PicardGroup) ↔
      L ∈ Set.range (Scheme.Hom.picardPullback (pullback.fst T.hom X.hom)) := sorry

/-- The Picard pullback along the base-changed section is a left inverse to
   pullback along the first projection of the base change. -/
theorem picardPullback_pullbackFst_leftInverse
    {S : Scheme.{u}} (X : Over S) (s : SplitEpi X.hom) (T : Over S) :
    Function.LeftInverse
      (Scheme.Hom.picardPullback ((s.pullbackFst T.hom).section_))
      (Scheme.Hom.picardPullback (pullback.fst T.hom X.hom)) := sorry

/-- The relative Picard sheafification map is surjective under the structure-sheaf
   hypothesis when the morphism admits a chosen split epimorphism. -/
theorem toSheafify_surjective_of_structureSheafPushforward_iso_of_splitEpi
    {S : Scheme.{u}} (X : Over S) (s : SplitEpi X.hom)
    (h_structure : ∀ U : Over S,
      IsIso (RingedSpace.Hom.commRingSheafPushforwardMap
        (pullback.fst U.hom X.hom).toShHom))
    (T : Over S) :
    Function.Surjective
      (((Scheme.fppfTopology.over S).toSheafify (presheaf X)).app (op T)) := sorry

namespace Chosen

variable (𝒞 : ChosenBigFppfSite.{u, u + 1}) {S : 𝒞.carrier}

/-- The structure-sheaf condition ranges over exactly the chosen test objects. -/
def StructureSheafCondition (X : Over S) : Prop :=
  ∀ T : Over S, IsIso (RingedSpace.Hom.commRingSheafPushforwardMap
    (pullback.fst (𝒞.toScheme.map T.hom) (𝒞.toScheme.map X.hom)).toShHom)

/-- Tag 0B9M, injectivity on the chosen site. -/
theorem picardPullback_injective_of_structureSheafPushforward_iso
    (X : Over S) (h_structure : StructureSheafCondition 𝒞 X) (T : Over S) :
    Function.Injective (Scheme.Hom.picardPullback
      (pullback.fst (𝒞.toScheme.map T.hom) (𝒞.toScheme.map X.hom))) := sorry

/-- Tag 0B9M, exactness at `Pic(X_T)` for the actual chosen sheafification. -/
theorem toSheafify_eq_basepoint_iff_mem_range_picardPullback
    (X : Over S) (h_structure : StructureSheafCondition 𝒞 X) (T : Over S)
    (L : (((toOver 𝒞).obj T) ⊗ ((toOver 𝒞).obj X)).left.PicardGroup) :
    (toSheafify 𝒞 X).app (op T) L = basepoint 𝒞 X T ↔
      L ∈ Set.range (Scheme.Hom.picardPullback
        (pullback.fst (𝒞.toScheme.map T.hom) (𝒞.toScheme.map X.hom))) := sorry

/-- Tag 0B9N: the sheafification unit is surjective on the chosen tests. -/
theorem toSheafify_surjective_of_structureSheafPushforward_iso_of_splitEpi
    (X : Over S) (s : SplitEpi X.hom)
    (h_structure : StructureSheafCondition 𝒞 X) (T : Over S) :
    Function.Surjective ((toSheafify 𝒞 X).app (op T)) := sorry

/-- The splitting is pullback along the supplied section, mapped to schemes
by the canonical `SplitEpi.map`, and then base changed. -/
theorem picardPullback_pullbackFst_leftInverse
    (X : Over S) (s : SplitEpi X.hom) (T : Over S) :
    Function.LeftInverse
      (Scheme.Hom.picardPullback
        (((s.map 𝒞.toScheme).pullbackFst (𝒞.toScheme.map T.hom)).section_))
      (Scheme.Hom.picardPullback
        (pullback.fst (𝒞.toScheme.map T.hom) (𝒞.toScheme.map X.hom))) :=
  RelativePicard.picardPullback_pullbackFst_leftInverse ((toOver 𝒞).obj X)
    (s.map 𝒞.toScheme) ((toOver 𝒞).obj T)

/-- A full-site hypothesis restricts to the chosen tests. The converse is
neither required nor asserted by the source-facing exactness statements. -/
theorem structureSheafCondition_of_full (X : Over S)
    (h_structure : ∀ T : Over (𝒞.toScheme.obj S),
      IsIso (RingedSpace.Hom.commRingSheafPushforwardMap
        (pullback.fst T.hom (𝒞.toScheme.map X.hom)).toShHom)) :
    StructureSheafCondition 𝒞 X :=
  fun T ↦ h_structure ((toOver 𝒞).obj T)

end Chosen

end AlgebraicGeometry.RelativePicard
