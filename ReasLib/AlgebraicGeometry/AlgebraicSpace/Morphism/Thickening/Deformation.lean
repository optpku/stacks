module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.Properties
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyOpen
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Thickening.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FiniteLocallyFree.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation.Cancellation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.CartesianProperties
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Morphism properties in cartesian deformations of algebraic spaces

This file records invariance of morphism properties of algebraic spaces in
cartesian diagrams of thickenings over a thickening of the base.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry (Scheme)
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsThickening

variable {S : Scheme.{u}} {X X' Y Y' B B' : AlgebraicSpace S}
variable {iX : X ⟶ X'} {iY : Y ⟶ Y'} {iB : B ⟶ B'}
variable {f : X ⟶ Y} {f' : X' ⟶ Y'}
variable {pX : X ⟶ B} {pX' : X' ⟶ B'} {pY : Y ⟶ B} {pY' : Y' ⟶ B'}
variable [thickeningX : IsThickening iX] [thickeningY : IsThickening iY]
variable [thickeningB : IsThickening iB] [finiteTypeY' : LocallyOfFiniteType pY']
variable [flatX' : Flat pX'] [finitePresentationX' : LocallyOfFinitePresentation pX']
variable (sq : CommSq f iX iY f')
variable (triangle : f ≫ pY = pX) (triangle' : f' ≫ pY' = pX')
variable (pullbackX : IsPullback pX iX iB pX') (pullbackY : IsPullback pY iY iB pY')

include thickeningX thickeningY thickeningB finiteTypeY' flatX' finitePresentationX'
include sq triangle triangle' pullbackX pullbackY

omit thickeningX thickeningY thickeningB finiteTypeY' flatX' finitePresentationX' in
/-- The square between the two morphisms is cartesian by cancellation of the
cartesian square over the base. -/
private theorem deformation_isPullback : IsPullback f iX iY f' := by
  have h : IsPullback (f ≫ pY) iX iB (f' ≫ pY') := by
    simpa only [triangle, triangle'] using pullbackX
  exact h.of_right sq.w pullbackY

omit thickeningX thickeningY thickeningB finiteTypeY' flatX' in
/-- Both morphisms are locally of finite type: the ambient map is a factor of
the locally finitely presented structure map, and the closed map is its base change. -/
private theorem deformation_locallyOfFiniteType :
    LocallyOfFiniteType f ∧ LocallyOfFiniteType f' := by
  haveI : LocallyOfFiniteType (f' ≫ pY') := by
    rw [triangle']
    infer_instance
  haveI : LocallyOfFiniteType f' := LocallyOfFiniteType.of_comp f' pY'
  exact ⟨LocallyOfFiniteType.of_isPullback
    (deformation_isPullback sq triangle triangle' pullbackX pullbackY).flip inferInstance,
    inferInstance⟩

omit thickeningX thickeningY thickeningB flatX' in
/-- Local finite presentation of the two morphisms follows from cancellation
against the locally finite type structure map and then base change. -/
private theorem deformation_locallyOfFinitePresentation :
    LocallyOfFinitePresentation f ∧ LocallyOfFinitePresentation f' := by
  haveI : LocallyOfFinitePresentation (f' ≫ pY') := by
    rw [triangle']
    infer_instance
  haveI : LocallyOfFinitePresentation f' := LocallyOfFinitePresentation.of_comp f' pY'
  exact ⟨LocallyOfFinitePresentation.of_isPullback
    (deformation_isPullback sq triangle triangle' pullbackX pullbackY).flip inferInstance,
    inferInstance⟩

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is representable if and only if the ambient
morphism is representable. -/
theorem relativelyRepresentable_iff :
    yoneda.relativelyRepresentable f ↔ yoneda.relativelyRepresentable f' := by
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := Thickening.Hom.relativelyRepresentable_iff g
  change yoneda.relativelyRepresentable g.left ↔ yoneda.relativelyRepresentable g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is flat if and only if the ambient morphism
is flat. -/
theorem flat_iff : Flat f ↔ Flat f' := by
  have hcart : IsPullback f iX iY f' := by
    have houter : IsPullback (f ≫ pY) iX iB (f' ≫ pY') := by
      simpa only [triangle, triangle'] using pullbackX
    exact IsPullback.of_right houter sq.w pullbackY
  constructor
  · intro hf
    exact flatAmbient sq triangle triangle' pullbackX pullbackY
  · intro hf'
    exact Flat.of_isPullback hcart.flip hf'

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is an isomorphism if and only if the ambient
morphism is an isomorphism. -/
theorem isIso_iff : IsIso f ↔ IsIso f' := by
  obtain ⟨hf, hf'⟩ :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  letI : LocallyOfFiniteType g.left := hf
  letI : LocallyOfFiniteType g.right := hf'
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  constructor
  · intro h
    letI := h
    letI : Flat f' := (flat_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    letI : QuasiCompact f' := (Thickening.Hom.quasiCompact_iff g).mp (inferInstance : QuasiCompact f)
    letI : Surjective f' := (Thickening.Hom.surjective_iff g).mp (inferInstance : Surjective f)
    letI : Mono f' := (Thickening.Hom.mono_iff g hcart).mp (inferInstance : Mono f)
    exact isIso_of_quasiCompact_flat_surjective_mono f'
  · intro h
    exact hcart.flip.isIso_snd_of_isIso h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is an open immersion if and only if the
ambient morphism is an open immersion. -/
theorem isOpenImmersion_iff : IsOpenImmersion f ↔ IsOpenImmersion f' := by
  obtain ⟨hf, hf'⟩ :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  obtain ⟨_, hfp'⟩ :=
    deformation_locallyOfFinitePresentation sq triangle triangle' pullbackX pullbackY
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  letI : LocallyOfFiniteType g.left := hf
  letI : LocallyOfFiniteType g.right := hf'
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  constructor
  · intro h
    letI := h
    letI : LocallyOfFinitePresentation f' := hfp'
    letI : Flat f' := (flat_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    letI : Unramified f' := (Thickening.Hom.unramified_iff g hcart).mp (inferInstance : Unramified f)
    letI : UniversallyInjective f :=
      (Unramified.mono_iff_universallyInjective f).mp inferInstance
    letI : UniversallyInjective f' :=
      (Thickening.Hom.universallyInjective_iff g).mp (inferInstance : UniversallyInjective f)
    exact IsOpenImmersion.of_etale_of_universallyInjective f'
  · intro h
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion S) hcart.flip h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is quasi-compact if and only if the ambient
morphism is quasi-compact. -/
theorem quasiCompact_iff : QuasiCompact f ↔ QuasiCompact f' := by
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := Thickening.Hom.quasiCompact_iff g
  change QuasiCompact g.left ↔ QuasiCompact g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is universally closed if and only if the
ambient morphism is universally closed. -/
theorem universallyClosed_iff : UniversallyClosed f ↔ UniversallyClosed f' := by
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := Thickening.Hom.universallyClosed_iff g
  change UniversallyClosed g.left ↔ UniversallyClosed g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is separated if and only if the ambient
morphism is separated. -/
theorem separated_iff : Separated f ↔ Separated f' := by
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := Thickening.Hom.separated_iff g
  change Separated g.left ↔ Separated g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is quasi-separated if and only if the ambient
morphism is quasi-separated. -/
theorem quasiSeparated_iff : QuasiSeparated f ↔ QuasiSeparated f' := by
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := Thickening.Hom.quasiSeparated_iff g
  change QuasiSeparated g.left ↔ QuasiSeparated g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is a monomorphism if and only if the ambient
morphism is a monomorphism. -/
theorem mono_iff : Mono f ↔ Mono f' := by
  obtain ⟨hf, hf'⟩ :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  letI : LocallyOfFiniteType g.left := hf
  letI : LocallyOfFiniteType g.right := hf'
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  exact Thickening.Hom.mono_iff g hcart

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is surjective if and only if the ambient
morphism is surjective. -/
theorem surjective_iff : Surjective f ↔ Surjective f' := by
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := Thickening.Hom.surjective_iff g
  change Surjective g.left ↔ Surjective g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is universally injective if and only if the
ambient morphism is universally injective. -/
theorem universallyInjective_iff :
    UniversallyInjective f ↔ UniversallyInjective f' := by
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := Thickening.Hom.universallyInjective_iff g
  change UniversallyInjective g.left ↔ UniversallyInjective g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is affine if and only if the ambient morphism
is affine. -/
theorem affine_iff : Affine f ↔ Affine f' := by
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := Thickening.Hom.affine_iff g
  change Affine g.left ↔ Affine g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is locally quasi-finite if and only if the
ambient morphism is locally quasi-finite. -/
theorem locallyQuasiFinite_iff : LocallyQuasiFinite f ↔ LocallyQuasiFinite f' := by
  obtain ⟨hf, hf'⟩ :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  letI : LocallyOfFiniteType g.left := hf
  letI : LocallyOfFiniteType g.right := hf'
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  exact Thickening.Hom.locallyQuasiFinite_iff g hcart

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is locally of finite type of relative
dimension `d` if and only if the ambient morphism is locally of finite type of
relative dimension `d`. -/
theorem relativeDimension_iff (d : ℕ) :
    (LocallyOfFiniteType f ∧ RelativeDimension f d) ↔
      (LocallyOfFiniteType f' ∧ RelativeDimension f' d) := sorry

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is universally open if and only if the
ambient morphism is universally open. -/
theorem universallyOpen_iff : UniversallyOpen f ↔ UniversallyOpen f' := by
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := Thickening.Hom.universallyOpen_iff g
  change UniversallyOpen g.left ↔ UniversallyOpen g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is syntomic if and only if the ambient
morphism is syntomic. -/
theorem syntomic_iff : Syntomic f ↔ Syntomic f' := sorry

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is smooth if and only if the ambient morphism
is smooth. -/
theorem smooth_iff : Smooth f ↔ Smooth f' := sorry

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is unramified if and only if the ambient
morphism is unramified. -/
theorem unramified_iff : Unramified f ↔ Unramified f' := by
  obtain ⟨hf, hf'⟩ :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  letI : LocallyOfFiniteType g.left := hf
  letI : LocallyOfFiniteType g.right := hf'
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  exact Thickening.Hom.unramified_iff g hcart

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is étale if and only if the ambient morphism
is étale. -/
theorem etale_iff : Etale f ↔ Etale f' := by
  obtain ⟨_, hf'⟩ :=
    deformation_locallyOfFinitePresentation sq triangle triangle' pullbackX pullbackY
  constructor
  · intro h
    letI := h
    letI : LocallyOfFinitePresentation f' := hf'
    letI : Flat f' := (flat_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    letI : Unramified f' :=
      (unramified_iff sq triangle triangle' pullbackX pullbackY).mp inferInstance
    exact etale_of_locallyOfFinitePresentation_of_flat_of_unramified f'
  · intro h
    exact Etale.of_isPullback
      (deformation_isPullback sq triangle triangle' pullbackX pullbackY).flip h

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is proper if and only if the ambient morphism
is proper. -/
theorem proper_iff : Proper f ↔ Proper f' := by
  obtain ⟨hf, hf'⟩ :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  letI : LocallyOfFiniteType g.left := hf
  letI : LocallyOfFiniteType g.right := hf'
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  exact Thickening.Hom.proper_iff g hcart

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is finite if and only if the ambient morphism
is finite. -/
theorem isFinite_iff : IsFinite f ↔ IsFinite f' := by
  obtain ⟨hf, hf'⟩ :=
    deformation_locallyOfFiniteType sq triangle triangle' pullbackX pullbackY
  let T : Thickening S := Thickening.of iX
  let U : Thickening S := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  letI : LocallyOfFiniteType g.left := hf
  letI : LocallyOfFiniteType g.right := hf'
  have hcart := deformation_isPullback sq triangle triangle' pullbackX pullbackY
  exact Thickening.Hom.isFinite_iff g hcart

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is finite locally free if and only if the
ambient morphism is finite locally free. -/
theorem finiteLocallyFree_iff : FiniteLocallyFree f ↔ FiniteLocallyFree f' := by
  obtain ⟨hf, hf'⟩ :=
    deformation_locallyOfFinitePresentation sq triangle triangle' pullbackX pullbackY
  rw [FiniteLocallyFree.iff_isFinite_and_flat_and_locallyOfFinitePresentation,
    FiniteLocallyFree.iff_isFinite_and_flat_and_locallyOfFinitePresentation]
  exact and_congr (isFinite_iff sq triangle triangle' pullbackX pullbackY)
    (and_congr (flat_iff sq triangle triangle' pullbackX pullbackY) (iff_of_true hf hf'))

/-- In a cartesian diagram of thickenings of algebraic spaces over a thickening of
the base, the closed-fiber morphism is finite locally free of rank `d` if and
only if the ambient morphism is finite locally free of rank `d`. -/
theorem finiteLocallyFreeOfRank_iff (d : ℕ) :
    FiniteLocallyFreeOfRank f d ↔ FiniteLocallyFreeOfRank f' d := sorry

end IsThickening

end AlgebraicGeometry.AlgebraicSpace
