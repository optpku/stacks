module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import ReasLib.AlgebraicGeometry.Morphisms.Thickening.Cartesian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Operations
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Cancellation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Fiber
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic.Stability
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic

/-!
# Morphism properties in cartesian deformations

This file records invariance of scheme-morphism properties in cartesian diagrams over a
thickening of the base.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsThickening

private theorem deformation_isIso_residueFieldMap {A B : Scheme.{u}}
    (i : A ⟶ B) [IsClosedImmersion i] (a : A) : IsIso (i.residueFieldMap a) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  refine ⟨(i.residueFieldMap a).hom.injective, ?_⟩
  have h : Function.Surjective (B.residue (i a) ≫ i.residueFieldMap a) := by
    rw [Scheme.residue_residueFieldMap]
    exact (A.residue_surjective a).comp (i.stalkMap_surjective a)
  exact Function.Surjective.of_comp (g := B.residue (i a)) h

private theorem deformation_fiberHomeomorph {P A B C : Scheme.{u}}
    {i : P ⟶ A} {g : P ⟶ B} {g' : A ⟶ C} {j : B ⟶ C}
    (hcart : IsPullback i g g' j) [IsClosedImmersion j] (b : B) :
    Nonempty (g.fiber b ≃ₜ g'.fiber (j b)) := by
  haveI := deformation_isIso_residueFieldMap j b
  let sqf := isPullback_fiberToSpecResidueField_of_isPullback hcart b
  haveI : IsIso sqf.cone.fst := sqf.isIso_fst_of_isIso
  exact ⟨sqf.cone.fst.homeomorph⟩

private theorem deformation_smooth_fiber {P A B C : Scheme.{u}}
    {i : P ⟶ A} {g : P ⟶ B} {g' : A ⟶ C} {j : B ⟶ C}
    (hcart : IsPullback i g g' j) [IsClosedImmersion j] [Smooth g] (b : B) :
    Smooth (g'.fiberToSpecResidueField (j b)) := by
  haveI := deformation_isIso_residueFieldMap j b
  haveI : Smooth (g.fiberToSpecResidueField b) :=
    inferInstanceAs (Smooth (Limits.pullback.snd g (B.fromSpecResidueField b)))
  haveI : IsIso (Spec.map (j.residueFieldMap b)) :=
    inferInstanceAs (IsIso (Scheme.Spec.map (j.residueFieldMap b).op))
  let sqf := isPullback_fiberToSpecResidueField_of_isPullback hcart b
  haveI : IsIso sqf.cone.fst := sqf.isIso_fst_of_isIso
  apply (MorphismProperty.cancel_left_of_respectsIso @Smooth
    sqf.cone.fst (g'.fiberToSpecResidueField (j b))).mp
  have hcomp : Smooth (g.fiberToSpecResidueField b ≫ Spec.map (j.residueFieldMap b)) :=
    MorphismProperty.comp_mem @Smooth _ _ inferInstance
      (inferInstance : Smooth (Spec.map (j.residueFieldMap b)))
  exact sqf.w.symm ▸ hcomp

open TopologicalSpace in
private theorem deformation_equidimensionalSpace_of_homeomorph {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B)
    (h : EquidimensionalSpace A) : EquidimensionalSpace B := by
  have hpre (Z : irreducibleComponents B) :
      e ⁻¹' (Z : Set B) ∈ irreducibleComponents A := by
    apply preimage_mem_irreducibleComponents Z.property e.isOpenEmbedding
    simpa [Set.range_eq_univ.mpr e.surjective] using Z.property.1.1
  constructor
  intro Z₁ Z₂
  let e₁ : (e ⁻¹' (Z₁ : Set B)) ≃ₜ Z₁ := e.subtype fun _ ↦ Iff.rfl
  let e₂ : (e ⁻¹' (Z₂ : Set B)) ≃ₜ Z₂ := e.subtype fun _ ↦ Iff.rfl
  exact (IsHomeomorph.topologicalKrullDim_eq e₁ e₁.isHomeomorph).symm.trans
    ((h.topologicalKrullDim_eq ⟨_, hpre Z₁⟩ ⟨_, hpre Z₂⟩).trans
      (IsHomeomorph.topologicalKrullDim_eq e₂ e₂.isHomeomorph))

variable {X X' Y Y' S S' : Scheme.{u}}
variable {iX : X ⟶ X'} {iY : Y ⟶ Y'} {iS : S ⟶ S'}
variable {f : X ⟶ Y} {f' : X' ⟶ Y'}
variable {pX : X ⟶ S} {pX' : X' ⟶ S'} {pY : Y ⟶ S} {pY' : Y' ⟶ S'}
variable [thickeningX : IsThickening iX] [thickeningY : IsThickening iY]
variable [thickeningS : IsThickening iS] [finiteTypeY' : LocallyOfFiniteType pY']
variable [flatX' : Flat pX'] [finitePresentationX' : LocallyOfFinitePresentation pX']
variable (sq : CommSq f iX iY f')
variable (triangle : f ≫ pY = pX) (triangle' : f' ≫ pY' = pX')
variable (pullbackX : IsPullback pX iX iS pX') (pullbackY : IsPullback pY iY iS pY')

include thickeningX thickeningY thickeningS finiteTypeY' flatX' finitePresentationX'
include sq triangle triangle' pullbackX pullbackY

/-- The morphism square is cartesian by cancellation of the target base-change square. -/
private theorem deformation_isPullback : IsPullback f iX iY f' := by
  apply IsPullback.of_right (h₁₂ := pY) (h₂₂ := pY') ?_ sq.w pullbackY
  simpa only [triangle, triangle'] using pullbackX

private theorem deformation_locallyOfFiniteType : LocallyOfFiniteType f' := by
  haveI : LocallyOfFiniteType (f' ≫ pY') := triangle'.symm ▸
    (inferInstance : LocallyOfFiniteType pX')
  exact locallyOfFiniteType_of_comp f' pY'

private theorem deformation_locallyOfFinitePresentation :
    LocallyOfFinitePresentation f' := by
  haveI : LocallyOfFinitePresentation (f' ≫ pY') := triangle'.symm ▸
    (inferInstance : LocallyOfFinitePresentation pX')
  exact LocallyOfFinitePresentation.of_comp f' pY'

private theorem deformation_mono_iff : Mono f ↔ Mono f' := by
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFiniteType f' :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFiniteType f :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hcart.flip inferInstance
  let g := Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w
  haveI : LocallyOfFiniteType g.left := by
    change LocallyOfFiniteType f
    infer_instance
  haveI : LocallyOfFiniteType g.right := by
    change LocallyOfFiniteType f'
    infer_instance
  exact Thickening.Hom.mono_iff g hcart

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is flat
if and only if the ambient morphism is flat. -/
theorem flat_iff : Flat f ↔ Flat f' := by
  constructor
  · intro h
    letI := h
    exact flatAmbient sq triangle triangle' pullbackX pullbackY
  · intro h
    exact MorphismProperty.of_isPullback
      (P := @Flat) (deformation_isPullback sq triangle triangle' pullbackX pullbackY).flip h

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is an
isomorphism if and only if the ambient morphism is an isomorphism. -/
theorem isIso_iff : IsIso f ↔ IsIso f' := by
  constructor
  · intro h
    letI := h
    haveI : Flat f' := (flat_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    haveI : Mono f' :=
      (deformation_mono_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    let g := Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w
    haveI : Surjective f' := (Thickening.Hom.surjective_iff g).mp (inferInstance : Surjective f)
    haveI : QuasiCompact f' := (Thickening.Hom.quasiCompact_iff g).mp (inferInstance : QuasiCompact f)
    exact Flat.isIso_of_surjective_of_mono f'
  · intro h
    exact (deformation_isPullback sq triangle triangle' pullbackX pullbackY).isIso_fst_of_isIso h

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is an open
immersion if and only if the ambient morphism is an open immersion. -/
theorem isOpenImmersion_iff : IsOpenImmersion f ↔ IsOpenImmersion f' := by
  constructor
  · intro h
    letI := h
    haveI : Flat f' := (flat_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    haveI : Mono f' :=
      (deformation_mono_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    haveI : LocallyOfFinitePresentation f' :=
      deformation_locallyOfFinitePresentation sq triangle triangle' pullbackX pullbackY
    exact IsOpenImmersion.of_flat_of_mono f'
  · intro h
    exact MorphismProperty.of_isPullback
      (P := @IsOpenImmersion)
      (deformation_isPullback sq triangle triangle' pullbackX pullbackY).flip h

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is
quasi-compact if and only if the ambient morphism is quasi-compact. -/
theorem quasiCompact_iff : QuasiCompact f ↔ QuasiCompact f' := by
  exact Thickening.Hom.quasiCompact_iff
    (Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w)

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is
universally closed if and only if the ambient morphism is universally closed. -/
theorem universallyClosed_iff : UniversallyClosed f ↔ UniversallyClosed f' := by
  exact Thickening.Hom.universallyClosed_iff
    (Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w)

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is separated
if and only if the ambient morphism is separated. -/
theorem isSeparated_iff : IsSeparated f ↔ IsSeparated f' := by
  exact Thickening.Hom.isSeparated_iff
    (Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w)

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is
quasi-separated if and only if the ambient morphism is quasi-separated. -/
theorem quasiSeparated_iff : QuasiSeparated f ↔ QuasiSeparated f' := by
  exact Thickening.Hom.quasiSeparated_iff
    (Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w)

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is a
monomorphism if and only if the ambient morphism is a monomorphism. -/
theorem mono_iff : Mono f ↔ Mono f' := by
  exact deformation_mono_iff sq triangle triangle' pullbackX pullbackY

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is surjective
if and only if the ambient morphism is surjective. -/
theorem surjective_iff : Surjective f ↔ Surjective f' := by
  exact Thickening.Hom.surjective_iff
    (Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w)

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is universally
injective if and only if the ambient morphism is universally injective. -/
theorem universallyInjective_iff : UniversallyInjective f ↔ UniversallyInjective f' := by
  exact Thickening.Hom.universallyInjective_iff
    (Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w)

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is affine if
and only if the ambient morphism is affine. -/
theorem isAffineHom_iff : IsAffineHom f ↔ IsAffineHom f' := by
  exact Thickening.Hom.isAffineHom_iff
    (Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w)

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is locally
quasi-finite if and only if the ambient morphism is locally quasi-finite. -/
theorem locallyQuasiFinite_iff : LocallyQuasiFinite f ↔ LocallyQuasiFinite f' := by
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFiniteType f' :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFiniteType f :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hcart.flip inferInstance
  let g := Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w
  haveI : LocallyOfFiniteType g.left := by
    change LocallyOfFiniteType f
    infer_instance
  haveI : LocallyOfFiniteType g.right := by
    change LocallyOfFiniteType f'
    infer_instance
  exact Thickening.Hom.locallyQuasiFinite_iff g hcart

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism has relative
dimension `d` if and only if the ambient morphism has relative dimension `d`. -/
theorem relativeDimension_iff (d : ℕ) :
    Scheme.Hom.RelativeDimension f d ↔ Scheme.Hom.RelativeDimension f' d := by
  have hcart := (deformation_isPullback sq triangle triangle' pullbackX pullbackY).flip
  haveI : LocallyOfFiniteType f' :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFiniteType f :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hcart inferInstance
  constructor
  · intro h
    refine
      { toLocallyOfFiniteType := inferInstance
        equidimensionalSpace_fiber := ?_
        topologicalKrullDim_fiber := ?_ }
    · intro y hy
      obtain ⟨y, rfl⟩ := iY.surjective y
      obtain ⟨e⟩ := deformation_fiberHomeomorph hcart y
      exact deformation_equidimensionalSpace_of_homeomorph e
        (h.equidimensionalSpace_fiber y (hy.map e.symm))
    · intro y hy
      obtain ⟨y, rfl⟩ := iY.surjective y
      obtain ⟨e⟩ := deformation_fiberHomeomorph hcart y
      exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm.trans
        (h.topologicalKrullDim_fiber y (hy.map e.symm))
  · intro h
    refine
      { toLocallyOfFiniteType := inferInstance
        equidimensionalSpace_fiber := ?_
        topologicalKrullDim_fiber := ?_ }
    · intro y hy
      obtain ⟨e⟩ := deformation_fiberHomeomorph hcart y
      exact deformation_equidimensionalSpace_of_homeomorph e.symm
        (h.equidimensionalSpace_fiber (iY y) (hy.map e))
    · intro y hy
      obtain ⟨e⟩ := deformation_fiberHomeomorph hcart y
      exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).trans
        (h.topologicalKrullDim_fiber (iY y) (hy.map e))

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is universally
open if and only if the ambient morphism is universally open. -/
theorem universallyOpen_iff : UniversallyOpen f ↔ UniversallyOpen f' := by
  exact Thickening.Hom.universallyOpen_iff
    (Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w)

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is syntomic if
and only if the ambient morphism is syntomic. -/
theorem syntomic_iff : Syntomic f ↔ Syntomic f' := by
  have hcart := (deformation_isPullback sq triangle triangle' pullbackX pullbackY).flip
  constructor
  · intro h
    haveI : Flat f := by
      apply (HasRingHomProperty.iff_exists_appLE (P := @Flat)
        (RingHom.Flat.stableUnderComposition.stableUnderCompositionWithLocalizationAway
          RingHom.Flat.holdsForLocalizationAway).left).mpr
      intro x
      obtain ⟨U, hx, V, e, hsyntomic⟩ := h.property x
      exact ⟨V, U, hx, e, hsyntomic.1⟩
    haveI : Flat f' := (flat_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    haveI : LocallyOfFinitePresentation f' :=
      deformation_locallyOfFinitePresentation sq triangle triangle' pullbackX pullbackY
    apply Syntomic.of_syntomic_fiberToSpecResidueField
    intro y
    obtain ⟨y, rfl⟩ := iY.surjective y
    haveI := deformation_isIso_residueFieldMap iY y
    haveI : IsIso (Spec.map (iY.residueFieldMap y)) :=
      inferInstanceAs (IsIso (Scheme.Spec.map (iY.residueFieldMap y).op))
    let sqf := isPullback_fiberToSpecResidueField_of_isPullback hcart y
    haveI : IsIso sqf.cone.fst := sqf.isIso_fst_of_isIso
    have hfiber : Syntomic (f.fiberToSpecResidueField y) :=
      MorphismProperty.of_isPullback (P := @Syntomic)
        (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)) h
    apply (MorphismProperty.cancel_left_of_respectsIso @Syntomic
      sqf.cone.fst (f'.fiberToSpecResidueField (iY y))).mp
    have hcomp := MorphismProperty.RespectsIso.postcomp @Syntomic
      (Spec.map (iY.residueFieldMap y)) (f.fiberToSpecResidueField y) hfiber
    exact sqf.w.symm ▸ hcomp
  · intro h
    exact MorphismProperty.of_isPullback (P := @Syntomic) hcart h

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is smooth if
and only if the ambient morphism is smooth. -/
theorem smooth_iff : Smooth f ↔ Smooth f' := by
  constructor
  · intro h
    letI := h
    haveI : Flat f' := (flat_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    haveI : LocallyOfFinitePresentation f' :=
      deformation_locallyOfFinitePresentation sq triangle triangle' pullbackX pullbackY
    apply Smooth.of_smooth_fiberToSpecResidueField
    intro y
    obtain ⟨y, rfl⟩ := iY.surjective y
    exact deformation_smooth_fiber
      (deformation_isPullback sq triangle triangle' pullbackX pullbackY).flip y
  · intro h
    exact MorphismProperty.of_isPullback
      (P := @Smooth) (deformation_isPullback sq triangle triangle' pullbackX pullbackY).flip h

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is unramified
if and only if the ambient morphism is unramified. -/
theorem unramified_iff : Unramified f ↔ Unramified f' := by
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFiniteType f' :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFiniteType f :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hcart.flip inferInstance
  let g := Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w
  haveI : LocallyOfFiniteType g.left := by
    change LocallyOfFiniteType f
    infer_instance
  haveI : LocallyOfFiniteType g.right := by
    change LocallyOfFiniteType f'
    infer_instance
  exact Thickening.Hom.unramified_iff g hcart

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is étale if and
only if the ambient morphism is étale. -/
theorem etale_iff : Etale f ↔ Etale f' := by
  constructor
  · intro h
    letI := h
    haveI : Flat f' := (flat_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    haveI : Unramified f' :=
      (unramified_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    haveI : LocallyOfFinitePresentation f' :=
      deformation_locallyOfFinitePresentation sq triangle triangle' pullbackX pullbackY
    exact Etale.of_formallyUnramified_of_flat f'
  · intro h
    exact MorphismProperty.of_isPullback
      (P := @Etale) (deformation_isPullback sq triangle triangle' pullbackX pullbackY).flip h

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is proper if
and only if the ambient morphism is proper. -/
theorem isProper_iff : IsProper f ↔ IsProper f' := by
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFiniteType f' :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFiniteType f :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hcart.flip inferInstance
  let g := Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w
  haveI : LocallyOfFiniteType g.left := by
    change LocallyOfFiniteType f
    infer_instance
  haveI : LocallyOfFiniteType g.right := by
    change LocallyOfFiniteType f'
    infer_instance
  exact Thickening.Hom.isProper_iff g hcart

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is finite if
and only if the ambient morphism is finite. -/
theorem isFinite_iff : IsFinite f ↔ IsFinite f' := by
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFiniteType f' :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFiniteType f :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hcart.flip inferInstance
  let g := Thickening.homMk (T := Thickening.of iX) (U := Thickening.of iY) f f' sq.w
  haveI : LocallyOfFiniteType g.left := by
    change LocallyOfFiniteType f
    infer_instance
  haveI : LocallyOfFiniteType g.right := by
    change LocallyOfFiniteType f'
    infer_instance
  exact Thickening.Hom.isFinite_iff g hcart

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is finite
locally free if and only if the ambient morphism is finite locally free. -/
theorem isFiniteLocallyFree_iff : IsFiniteLocallyFree f ↔ IsFiniteLocallyFree f' := by
  rw [finiteLocallyFree_iff_isFinite_and_flat_and_locallyOfFinitePresentation,
    finiteLocallyFree_iff_isFinite_and_flat_and_locallyOfFinitePresentation,
    isFinite_iff sq triangle triangle' pullbackX pullbackY,
    flat_iff sq triangle triangle' pullbackX pullbackY]
  haveI : LocallyOfFinitePresentation f' :=
    deformation_locallyOfFinitePresentation sq triangle triangle' pullbackX pullbackY
  haveI : LocallyOfFinitePresentation f :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (deformation_isPullback sq triangle triangle' pullbackX pullbackY).flip inferInstance
  simp only [show LocallyOfFinitePresentation f from inferInstance,
    show LocallyOfFinitePresentation f' from inferInstance]

/-- In a cartesian diagram over a thickening of the base, the closed-fiber morphism is finite
locally free of rank `d` if and only if the ambient morphism is finite locally free of rank `d`. -/
theorem isFiniteLocallyFreeOfRank_iff (d : ℕ) :
    IsFiniteLocallyFreeOfRank f d ↔ IsFiniteLocallyFreeOfRank f' d := sorry

end AlgebraicGeometry.IsThickening
