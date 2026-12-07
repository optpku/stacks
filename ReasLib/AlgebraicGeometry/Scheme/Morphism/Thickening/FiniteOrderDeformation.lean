module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Morphisms.Thickening.FiniteOrder
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic

/-!
# Morphism properties in finite-order deformations

This file records invariance of scheme-morphism properties in cartesian diagrams over a
finite-order thickening of the base, assuming that the ambient source is flat over the base.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsFiniteOrderThickening

variable {X X' Y Y' S S' : Scheme.{u}}
variable {iX : X ⟶ X'} {iY : Y ⟶ Y'} {iS : S ⟶ S'}
variable {f : X ⟶ Y} {f' : X' ⟶ Y'}
variable {pX : X ⟶ S} {pX' : X' ⟶ S'} {pY : Y ⟶ S} {pY' : Y' ⟶ S'}
variable [thickeningX : IsThickening iX] [thickeningY : IsThickening iY]
variable [finiteOrderS : IsFiniteOrderThickening iS] [flatX' : Flat pX']
variable (sq : CommSq f iX iY f')
variable (triangle : f ≫ pY = pX) (triangle' : f' ≫ pY' = pX')
variable (pullbackX : IsPullback pX iX iS pX') (pullbackY : IsPullback pY iY iS pY')

include thickeningX thickeningY finiteOrderS flatX'
include sq triangle triangle' pullbackX pullbackY

private theorem sq_isPullback : IsPullback f iX iY f' := by
  refine IsPullback.of_isLimit' sq ?_
  let L : ∀ s : Limits.PullbackCone iY f', s.pt ⟶ X := fun s ↦
    pullbackX.lift (s.fst ≫ pY) s.snd (by
      calc
        (s.fst ≫ pY) ≫ iS = s.fst ≫ (pY ≫ iS) := by simp
        _ = s.fst ≫ (iY ≫ pY') := by rw [pullbackY.w]
        _ = (s.fst ≫ iY) ≫ pY' := by simp
        _ = (s.snd ≫ f') ≫ pY' := by rw [s.condition]
        _ = s.snd ≫ pX' := by
          simpa only [Category.assoc] using congrArg (fun k ↦ s.snd ≫ k) triangle')
  refine Limits.PullbackCone.IsLimit.mk _ (fun s ↦ L s) ?_ ?_ ?_
  · intro s
    apply (cancel_mono iY).mp
    rw [Category.assoc, sq.w, ← Category.assoc, pullbackX.lift_snd]
    exact s.condition.symm
  · intro s
    simp [L]
  · intro s m hm₁ hm₂
    apply pullbackX.hom_ext
    · rw [← triangle]
      change (m ≫ f) ≫ pY = (L s ≫ f) ≫ pY
      rw [hm₁]
      simp only [Category.assoc]
      rw [triangle, pullbackX.lift_fst]
    · rw [hm₂, pullbackX.lift_snd]

private theorem finiteOrderY (pullbackY : IsPullback pY iY iS pY') : IsFiniteOrderThickening iY := by
  sorry

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is flat if and only if the ambient morphism is flat. -/
theorem flat_iff : Flat f ↔ Flat f' := by
  constructor
  · intro h
    exact IsFiniteOrderThickening.flatAmbient sq triangle triangle' pullbackX pullbackY
  · intro h
    exact MorphismProperty.of_isPullback
      (P := @Flat) (sq_isPullback sq triangle triangle' pullbackX pullbackY).flip h

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is an isomorphism if and only if the ambient morphism is an isomorphism. -/
theorem isIso_iff : IsIso f ↔ IsIso f' := sorry

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is an open immersion if and only if the ambient morphism is an open immersion. -/
theorem isOpenImmersion_iff : IsOpenImmersion f ↔ IsOpenImmersion f' := sorry

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is quasi-compact if and only if the ambient morphism is quasi-compact. -/
theorem quasiCompact_iff : QuasiCompact f ↔ QuasiCompact f' := by
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := AlgebraicGeometry.Thickening.Hom.quasiCompact_iff g
  change QuasiCompact g.left ↔ QuasiCompact g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is universally closed if and only if the ambient morphism is universally closed. -/
theorem universallyClosed_iff : UniversallyClosed f ↔ UniversallyClosed f' := by
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := AlgebraicGeometry.Thickening.Hom.universallyClosed_iff g
  change UniversallyClosed g.left ↔ UniversallyClosed g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is separated if and only if the ambient morphism is separated. -/
theorem isSeparated_iff : IsSeparated f ↔ IsSeparated f' := by
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := AlgebraicGeometry.Thickening.Hom.isSeparated_iff g
  change IsSeparated g.left ↔ IsSeparated g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is quasi-separated if and only if the ambient morphism is quasi-separated. -/
theorem quasiSeparated_iff : QuasiSeparated f ↔ QuasiSeparated f' := by
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := AlgebraicGeometry.Thickening.Hom.quasiSeparated_iff g
  change QuasiSeparated g.left ↔ QuasiSeparated g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is a monomorphism if and only if the ambient morphism is a monomorphism. -/
theorem mono_iff : Mono f ↔ Mono f' := by
  letI : IsFiniteOrderThickening iY := finiteOrderY sq triangle triangle' pullbackX pullbackY pullbackY
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  letI : IsFiniteOrderThickening U.hom := by
    change IsFiniteOrderThickening iY
    infer_instance
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have hcart : IsPullback T.hom g.left g.right U.hom := by
    change IsPullback iX f f' iY
    exact (sq_isPullback sq triangle triangle' pullbackX pullbackY).flip
  exact AlgebraicGeometry.Thickening.Hom.mono_iff_of_isPullback g
    hcart

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is surjective if and only if the ambient morphism is surjective. -/
theorem surjective_iff : Surjective f ↔ Surjective f' := by
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := AlgebraicGeometry.Thickening.Hom.surjective_iff g
  change Surjective g.left ↔ Surjective g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is universally injective if and only if the ambient morphism is universally injective. -/
theorem universallyInjective_iff : UniversallyInjective f ↔ UniversallyInjective f' := by
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := AlgebraicGeometry.Thickening.Hom.universallyInjective_iff g
  change UniversallyInjective g.left ↔ UniversallyInjective g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is affine if and only if the ambient morphism is affine. -/
theorem isAffineHom_iff : IsAffineHom f ↔ IsAffineHom f' := by
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := AlgebraicGeometry.Thickening.Hom.isAffineHom_iff g
  change IsAffineHom g.left ↔ IsAffineHom g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is locally of finite type if and only if the ambient morphism is locally of finite type. -/
theorem locallyOfFiniteType_iff : LocallyOfFiniteType f ↔ LocallyOfFiniteType f' := by
  letI : IsFiniteOrderThickening iY := finiteOrderY sq triangle triangle' pullbackX pullbackY pullbackY
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  letI : IsFiniteOrderThickening U.hom := by
    change IsFiniteOrderThickening iY
    infer_instance
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have hcart : IsPullback T.hom g.left g.right U.hom := by
    change IsPullback iX f f' iY
    exact (sq_isPullback sq triangle triangle' pullbackX pullbackY).flip
  exact AlgebraicGeometry.Thickening.Hom.locallyOfFiniteType_iff_of_isPullback g
    hcart

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is locally quasi-finite if and only if the ambient morphism is locally quasi-finite. -/
theorem locallyQuasiFinite_iff : LocallyQuasiFinite f ↔ LocallyQuasiFinite f' := by
  letI : IsFiniteOrderThickening iY := finiteOrderY sq triangle triangle' pullbackX pullbackY pullbackY
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  letI : IsFiniteOrderThickening U.hom := by
    change IsFiniteOrderThickening iY
    infer_instance
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have hcart : IsPullback T.hom g.left g.right U.hom := by
    change IsPullback iX f f' iY
    exact (sq_isPullback sq triangle triangle' pullbackX pullbackY).flip
  exact AlgebraicGeometry.Thickening.Hom.locallyQuasiFinite_iff_of_isPullback g
    hcart

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is locally of finite presentation if and only if the ambient morphism is locally of finite
presentation. -/
theorem locallyOfFinitePresentation_iff :
    LocallyOfFinitePresentation f ↔ LocallyOfFinitePresentation f' := sorry

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
has relative dimension `d` if and only if the ambient morphism has relative dimension `d`. -/
theorem relativeDimension_iff (d : ℕ) :
    Scheme.Hom.RelativeDimension f d ↔ Scheme.Hom.RelativeDimension f' d := by
  letI : IsFiniteOrderThickening iY := finiteOrderY sq triangle triangle' pullbackX pullbackY pullbackY
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  letI : IsFiniteOrderThickening U.hom := by
    change IsFiniteOrderThickening iY
    infer_instance
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have hcart : IsPullback T.hom g.left g.right U.hom := by
    change IsPullback iX f f' iY
    exact (sq_isPullback sq triangle triangle' pullbackX pullbackY).flip
  exact AlgebraicGeometry.Thickening.Hom.relativeDimension_iff_of_isPullback g
    hcart d

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is universally open if and only if the ambient morphism is universally open. -/
theorem universallyOpen_iff : UniversallyOpen f ↔ UniversallyOpen f' := by
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := AlgebraicGeometry.Thickening.Hom.universallyOpen_iff g
  change UniversallyOpen g.left ↔ UniversallyOpen g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is syntomic if and only if the ambient morphism is syntomic. -/
theorem syntomic_iff : Syntomic f ↔ Syntomic f' := sorry

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is smooth if and only if the ambient morphism is smooth. -/
theorem smooth_iff : Smooth f ↔ Smooth f' := sorry

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is unramified if and only if the ambient morphism is unramified. -/
theorem unramified_iff : Unramified f ↔ Unramified f' := by
  letI : IsFiniteOrderThickening iY := finiteOrderY sq triangle triangle' pullbackX pullbackY pullbackY
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  letI : IsFiniteOrderThickening U.hom := by
    change IsFiniteOrderThickening iY
    infer_instance
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have hcart : IsPullback T.hom g.left g.right U.hom := by
    change IsPullback iX f f' iY
    exact (sq_isPullback sq triangle triangle' pullbackX pullbackY).flip
  exact AlgebraicGeometry.Thickening.Hom.unramified_iff_of_isPullback g
    hcart

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is étale if and only if the ambient morphism is étale. -/
theorem etale_iff : Etale f ↔ Etale f' := sorry

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is proper if and only if the ambient morphism is proper. -/
theorem isProper_iff : IsProper f ↔ IsProper f' := by
  letI : IsFiniteOrderThickening iY := finiteOrderY sq triangle triangle' pullbackX pullbackY pullbackY
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  letI : IsFiniteOrderThickening U.hom := by
    change IsFiniteOrderThickening iY
    infer_instance
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have hcart : IsPullback T.hom g.left g.right U.hom := by
    change IsPullback iX f f' iY
    exact (sq_isPullback sq triangle triangle' pullbackX pullbackY).flip
  exact AlgebraicGeometry.Thickening.Hom.isProper_iff_of_isPullback g
    hcart

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is integral if and only if the ambient morphism is integral. -/
theorem isIntegralHom_iff : IsIntegralHom f ↔ IsIntegralHom f' := by
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have h := AlgebraicGeometry.Thickening.Hom.isIntegralHom_iff g
  change IsIntegralHom g.left ↔ IsIntegralHom g.right at h
  rw [show g.left = f by rfl, show g.right = f' by rfl] at h
  exact h

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is finite if and only if the ambient morphism is finite. -/
theorem isFinite_iff : IsFinite f ↔ IsFinite f' := by
  letI : IsFiniteOrderThickening iY := finiteOrderY sq triangle triangle' pullbackX pullbackY pullbackY
  let T : Thickening := Thickening.of iX
  let U : Thickening := Thickening.of iY
  letI : IsFiniteOrderThickening U.hom := by
    change IsFiniteOrderThickening iY
    infer_instance
  let g : T ⟶ U := Thickening.homMk f f' sq.w
  have hcart : IsPullback T.hom g.left g.right U.hom := by
    change IsPullback iX f f' iY
    exact (sq_isPullback sq triangle triangle' pullbackX pullbackY).flip
  exact AlgebraicGeometry.Thickening.Hom.isFinite_iff_of_isPullback g
    hcart

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is finite locally free if and only if the ambient morphism is finite locally free. -/
theorem isFiniteLocallyFree_iff : IsFiniteLocallyFree f ↔ IsFiniteLocallyFree f' := sorry

/-- In a cartesian diagram over a finite-order thickening of the base, the closed-fiber morphism
is finite locally free of rank `d` if and only if the ambient morphism is finite locally free of
rank `d`. -/
theorem isFiniteLocallyFreeOfRank_iff (d : ℕ) :
    IsFiniteLocallyFreeOfRank f d ↔ IsFiniteLocallyFreeOfRank f' d := sorry

end AlgebraicGeometry.IsFiniteOrderThickening
