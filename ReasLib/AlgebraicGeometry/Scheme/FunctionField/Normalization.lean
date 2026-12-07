module

public import Mathlib.AlgebraicGeometry.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Nagata

/-!
# Normalization in finite extensions of function fields

This module provides the canonical map from the spectrum of a function-field extension to an
integral scheme and records finiteness properties of its relative normalization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.FunctionFieldExtension

/-- The canonical morphism `Spec L ⟶ S` associated to an extension `L` of the function field
of an integral scheme `S`. -/
noncomputable def map
    (S : Scheme.{u}) [IsIntegral S] (L : Type u) [Field L]
    [Algebra S.functionField L] :
    Spec (CommRingCat.of L) ⟶ S :=
  FieldExtension.specMap S.functionField L ≫ S.fromSpecStalk (genericPoint S)

/-- The function-field extension map factors through the spectrum of the function field. -/
theorem map_eq
    (S : Scheme.{u}) [IsIntegral S] (L : Type u) [Field L]
    [Algebra S.functionField L] :
    map S L =
      FieldExtension.specMap S.functionField L ≫ S.fromSpecStalk (genericPoint S) := rfl

/-- The specified comparison from `Spec L` to the generic fiber of the normalization.
Its two projections are `toNormalization` and the given function-field extension map. -/
noncomputable def normalizationGenericFiberComparison
    (S : Scheme.{u}) [IsIntegral S] (L : Type u) [Field L]
    [Algebra S.functionField L] :
    Spec (CommRingCat.of L) ⟶
      pullback (map S L).fromNormalization (S.fromSpecStalk (genericPoint S)) :=
  pullback.lift (map S L).toNormalization (FieldExtension.specMap S.functionField L)
    ((map S L).toNormalization_fromNormalization.trans (map_eq S L))

/-- The generic-fiber comparison preserves the normalization projection. -/
@[reassoc (attr := simp)]
theorem normalizationGenericFiberComparison_fst
    (S : Scheme.{u}) [IsIntegral S] (L : Type u) [Field L]
    [Algebra S.functionField L] :
    normalizationGenericFiberComparison S L ≫ pullback.fst _ _ =
      (map S L).toNormalization :=
  pullback.lift_fst _ _ _

/-- The generic-fiber comparison preserves the function-field projection. -/
@[reassoc (attr := simp)]
theorem normalizationGenericFiberComparison_snd
    (S : Scheme.{u}) [IsIntegral S] (L : Type u) [Field L]
    [Algebra S.functionField L] :
    normalizationGenericFiberComparison S L ≫ pullback.snd _ _ =
      FieldExtension.specMap S.functionField L :=
  pullback.lift_snd _ _ _

/-- Normalization in a finite function-field extension has generic fiber `Spec L`.
On an affine open this is localization of its integral closure at the nonzero elements
of the base domain. This theorem concerns the specified comparison, not an arbitrary iso. -/
theorem isIso_normalizationGenericFiberComparison
    (S : Scheme.{u}) [IsIntegral S] (L : Type u) [Field L]
    [Algebra S.functionField L] [FiniteDimensional S.functionField L] :
    IsIso (normalizationGenericFiberComparison S L) := sorry

/-- Lift a specified morphism to the normalization lying over the generic point,
using the inverse of the specified generic-fiber comparison. -/
noncomputable def normalizationGenericLift
    (S : Scheme.{u}) [IsIntegral S] (L : Type u) [Field L]
    [Algebra S.functionField L] [FiniteDimensional S.functionField L]
    {T : Scheme.{u}} (a : T ⟶ (map S L).normalization)
    (b : T ⟶ Spec (CommRingCat.of S.functionField))
    (w : a ≫ (map S L).fromNormalization = b ≫ S.fromSpecStalk (genericPoint S)) :
    T ⟶ Spec (CommRingCat.of L) :=
  letI := isIso_normalizationGenericFiberComparison S L
  pullback.lift a b w ≫ inv (normalizationGenericFiberComparison S L)

/-- The generic lift factors the specified normalization morphism. -/
@[reassoc (attr := simp)]
theorem normalizationGenericLift_comp_toNormalization
    (S : Scheme.{u}) [IsIntegral S] (L : Type u) [Field L]
    [Algebra S.functionField L] [FiniteDimensional S.functionField L]
    {T : Scheme.{u}} (a : T ⟶ (map S L).normalization)
    (b : T ⟶ Spec (CommRingCat.of S.functionField))
    (w : a ≫ (map S L).fromNormalization = b ≫ S.fromSpecStalk (genericPoint S)) :
    normalizationGenericLift S L a b w ≫ (map S L).toNormalization = a := by
  letI := isIso_normalizationGenericFiberComparison S L
  dsimp only [normalizationGenericLift]
  rw [← normalizationGenericFiberComparison_fst S L, Category.assoc,
    IsIso.inv_hom_id_assoc, pullback.lift_fst]

/-- The generic lift respects the specified map to the function-field spectrum. -/
@[reassoc (attr := simp)]
theorem normalizationGenericLift_comp_specMap
    (S : Scheme.{u}) [IsIntegral S] (L : Type u) [Field L]
    [Algebra S.functionField L] [FiniteDimensional S.functionField L]
    {T : Scheme.{u}} (a : T ⟶ (map S L).normalization)
    (b : T ⟶ Spec (CommRingCat.of S.functionField))
    (w : a ≫ (map S L).fromNormalization = b ≫ S.fromSpecStalk (genericPoint S)) :
    normalizationGenericLift S L a b w ≫ FieldExtension.specMap S.functionField L = b := by
  letI := isIso_normalizationGenericFiberComparison S L
  dsimp only [normalizationGenericLift]
  rw [← normalizationGenericFiberComparison_snd S L, Category.assoc,
    IsIso.inv_hom_id_assoc, pullback.lift_snd]

/-- Factorization through the generic point of a finite normalization is unique.
No map to the generic fiber, or arbitrary lift, is assumed as extra data. -/
theorem normalizationGenericLift_unique
    (S : Scheme.{u}) [IsIntegral S] (L : Type u) [Field L]
    [Algebra S.functionField L] [FiniteDimensional S.functionField L]
    {T : Scheme.{u}} (a : T ⟶ (map S L).normalization)
    (b : T ⟶ Spec (CommRingCat.of S.functionField))
    (w : a ≫ (map S L).fromNormalization = b ≫ S.fromSpecStalk (genericPoint S))
    (g : T ⟶ Spec (CommRingCat.of L)) (hg : g ≫ (map S L).toNormalization = a) :
    g = normalizationGenericLift S L a b w := by
  letI := isIso_normalizationGenericFiberComparison S L
  apply (cancel_mono (normalizationGenericFiberComparison S L)).1
  apply pullback.hom_ext
  · simpa only [Category.assoc, normalizationGenericFiberComparison_fst,
      normalizationGenericLift_comp_toNormalization] using hg
  · apply (cancel_mono (S.fromSpecStalk (genericPoint S))).1
    simp only [Category.assoc, normalizationGenericFiberComparison_snd,
      normalizationGenericLift_comp_specMap]
    rw [← map_eq, ← (map S L).toNormalization_fromNormalization, ← Category.assoc, hg]
    exact w

/-- The normalization of a Nagata integral scheme in a finite extension of its function field
is finite over the original scheme. -/
instance instIsFiniteFromNormalization
    (S : Scheme.{u}) [IsIntegral S] [Scheme.Nagata S]
    (L : Type u) [Field L] [Algebra S.functionField L]
    [FiniteDimensional S.functionField L] :
    IsFinite (map S L).fromNormalization := sorry

/-- The normalization of a Nagata integral scheme in a finite extension of its function field
is locally Noetherian. -/
instance instIsLocallyNoetherianNormalization
    (S : Scheme.{u}) [IsIntegral S] [Scheme.Nagata S]
    (L : Type u) [Field L] [Algebra S.functionField L]
    [FiniteDimensional S.functionField L] :
    IsLocallyNoetherian (map S L).normalization := sorry

end AlgebraicGeometry.Scheme.FunctionFieldExtension
