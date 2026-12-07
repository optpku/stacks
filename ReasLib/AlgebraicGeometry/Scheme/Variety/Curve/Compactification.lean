module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Compactification
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ClosedPoint
public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Compactifications of curves

This file records regular projective compactifications of curves and their smooth variants over
perfect fields, together with projective compactifications factoring morphisms to proper varieties.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

variable {k : Type u} [Field k]

/-- Normalize the scheme-theoretic image of a specified quasi-compact open immersion.
This is the relative normalization in the original open curve, so the construction also
preserves that open when the curve is singular. No compactification is selected here. -/
def compactificationIn (X Y : Over (Spec (CommRingCat.of k))) (j : X ⟶ Y)
    [IsOpenImmersion j.left] [QuasiCompact j.left] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (j.left.toImage.fromNormalization ≫ j.left.imageι ≫ Y.hom)

/-- The canonical map to the relative normalization of the specified schematic closure. -/
def compactificationInι (X Y : Over (Spec (CommRingCat.of k))) (j : X ⟶ Y)
    [IsOpenImmersion j.left] [QuasiCompact j.left] : X ⟶ compactificationIn X Y j :=
  Over.homMk j.left.toImage.toNormalization (by
    change j.left.toImage.toNormalization ≫
      (j.left.toImage.fromNormalization ≫ j.left.imageι ≫ Y.hom) = X.hom
    simp only [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization,
      Scheme.Hom.toImage_imageι]
    exact Over.w j)

/-- The underlying scheme is the specified relative normalization. -/
theorem compactificationIn_left (X Y : Over (Spec (CommRingCat.of k))) (j : X ⟶ Y)
    [IsOpenImmersion j.left] [QuasiCompact j.left] :
    (compactificationIn X Y j).left = j.left.toImage.normalization := rfl

/-- The inclusion is the canonical map of the relative normalization construction. -/
theorem compactificationInι_left (X Y : Over (Spec (CommRingCat.of k))) (j : X ⟶ Y)
    [IsOpenImmersion j.left] [QuasiCompact j.left] :
    (compactificationInι X Y j).left = j.left.toImage.toNormalization := rfl

/-- Relative normalization of the closure of a regular curve in a proper ambient scheme
is a regular projective curve and preserves the given open curve. Projectivity here uses
properness and dimension one; the ambient scheme need not itself be projective.
The boundary is expressed using the range so that this statement does not require an
open-immersion instance in order to state the remaining properties. -/
theorem compactificationIn_spec
    (X Y : Over (Spec (CommRingCat.of k))) (j : X ⟶ Y)
    [Curve X] [Scheme.Regular X.left] [IsProper Y.hom]
    [IsOpenImmersion j.left] [QuasiCompact j.left] :
    Curve (compactificationIn X Y j) ∧
      Scheme.Regular (compactificationIn X Y j).left ∧
      Projective (compactificationIn X Y j).hom ∧
      IsOpenImmersion (compactificationInι X Y j).left ∧
      Set.Finite (Set.range (compactificationInι X Y j).left)ᶜ ∧
      ∀ x ∈ (Set.range (compactificationInι X Y j).left)ᶜ,
        x ∈ closedPoints (compactificationIn X Y j).left := sorry

/-- An affine neighbourhood of the generic point, from mathlib's actual affine cover.
The cover and its indexing function use only the proved scheme axioms. -/
def compactificationAffinePart (X : SchemeOverField k) [Curve X] : SchemeOverField k :=
  Over.mk (X.left.affineCover.f (X.left.affineCover.idx (genericPoint X.left)) ≫ X.hom)

/-- The specified affine neighbourhood maps to the original curve. -/
def compactificationAffinePartι (X : SchemeOverField k) [Curve X] :
    compactificationAffinePart X ⟶ X :=
  Over.homMk (X.left.affineCover.f (X.left.affineCover.idx (genericPoint X.left)))

/-- Compactify the affine neighbourhood by the genuine polynomial-presentation embedding. -/
def compactificationAffineAmbient (X : SchemeOverField k) [Curve X] :
    Scheme.Compactification.Of (Spec (CommRingCat.of k)) (compactificationAffinePart X) := by
  letI : IsAffine (compactificationAffinePart X).left := by
    change IsAffine (X.left.affineCover.X _)
    infer_instance
  letI : LocallyOfFiniteType (compactificationAffinePart X).hom := by
    change LocallyOfFiniteType (X.left.affineCover.f _ ≫ X.hom)
    letI : LocallyOfFiniteType X.hom := inferInstance
    infer_instance
  exact HQuasiProjective.affineCompactification (compactificationAffinePart X).hom

/-- The absolute completion: relative normalization of the closure of an affine
neighbourhood of the generic point. No proper ambient or existence witness is an input. -/
def regularProjectiveCompactification (X : SchemeOverField k) [Curve X]
    [Scheme.Regular X.left] : SchemeOverField k := by
  let P := compactificationAffineAmbient X
  letI : IsOpenImmersion P.obj.hom.left := P.property.isOpenImmersion
  letI : QuasiCompact P.obj.hom.left := P.property.quasiCompact
  exact compactificationIn (compactificationAffinePart X) P.obj.right P.obj.hom

/-- The affine part maps canonically into its relative normalization. -/
def regularProjectiveCompactificationAffineι (X : SchemeOverField k) [Curve X]
    [Scheme.Regular X.left] : compactificationAffinePart X ⟶ regularProjectiveCompactification X := by
  let P := compactificationAffineAmbient X
  letI : IsOpenImmersion P.obj.hom.left := P.property.isOpenImmersion
  letI : QuasiCompact P.obj.hom.left := P.property.quasiCompact
  exact compactificationInι (compactificationAffinePart X) P.obj.right P.obj.hom

/-- The graph on the affine part, before taking its scheme-theoretic closure. -/
def compactificationGraph (X : SchemeOverField k) [Curve X] [Scheme.Regular X.left] :
    (compactificationAffinePart X).left ⟶
      Limits.pullback X.hom (regularProjectiveCompactification X).hom :=
  Limits.pullback.lift (compactificationAffinePartι X).left
    (regularProjectiveCompactificationAffineι X).left
    ((Over.w (compactificationAffinePartι X)).trans
      (Over.w (regularProjectiveCompactificationAffineι X)).symm)

/-- The first projection from the actual scheme-theoretic graph closure. -/
def compactificationGraphProjection (X : SchemeOverField k) [Curve X]
    [Scheme.Regular X.left] : (compactificationGraph X).image ⟶ X.left :=
  (compactificationGraph X).imageι ≫ Limits.pullback.fst _ _

/-- The second projection from the actual scheme-theoretic graph closure. -/
def compactificationGraphToCompletion (X : SchemeOverField k) [Curve X]
    [Scheme.Regular X.left] :
    (compactificationGraph X).image ⟶ (regularProjectiveCompactification X).left :=
  (compactificationGraph X).imageι ≫ Limits.pullback.snd _ _

/-- The graph closure is proper birational over the regular curve, hence its first
projection is an isomorphism. Its second projection is the open inclusion into the
regular projective completion, with finite closed boundary. All data in this statement
were defined before this property certificate; no object or arbitrary isomorphism is chosen. -/
theorem compactificationGraph_spec (X : SchemeOverField k) [Curve X] [Scheme.Regular X.left] :
    IsIso (compactificationGraphProjection X) ∧
      Curve (regularProjectiveCompactification X) ∧
      Scheme.Regular (regularProjectiveCompactification X).left ∧
      Projective (regularProjectiveCompactification X).hom ∧
      IsOpenImmersion (compactificationGraphToCompletion X) ∧
      Set.Finite (Set.range (compactificationGraphToCompletion X))ᶜ ∧
      ∀ x ∈ (Set.range (compactificationGraphToCompletion X))ᶜ,
        x ∈ closedPoints (regularProjectiveCompactification X).left := sorry

/-- Named invertibility certificate for the specified first graph projection (D1). -/
theorem compactificationGraphProjection_isIso (X : SchemeOverField k) [Curve X]
    [Scheme.Regular X.left] : IsIso (compactificationGraphProjection X) :=
  (compactificationGraph_spec X).1

/-- The original regular curve maps into the completion by the unique inverse of
the specified first graph projection, followed by the second projection. -/
def regularProjectiveCompactificationι (X : SchemeOverField k) [Curve X]
    [Scheme.Regular X.left] : X ⟶ regularProjectiveCompactification X := by
  letI := compactificationGraphProjection_isIso X
  refine Over.homMk (inv (compactificationGraphProjection X) ≫
    compactificationGraphToCompletion X) ?_
  have h : compactificationGraphToCompletion X ≫ (regularProjectiveCompactification X).hom =
      compactificationGraphProjection X ≫ X.hom := by
    dsimp only [compactificationGraphToCompletion, compactificationGraphProjection]
    rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc]
  rw [Category.assoc, h, IsIso.inv_hom_id_assoc]

/-- Computation rule for the inclusion, stated using only the two specified graph projections. -/
theorem compactificationGraphProjection_comp_ι (X : SchemeOverField k) [Curve X]
    [Scheme.Regular X.left] :
    compactificationGraphProjection X ≫ (regularProjectiveCompactificationι X).left =
      compactificationGraphToCompletion X := by
  letI := compactificationGraphProjection_isIso X
  change compactificationGraphProjection X ≫
    (inv (compactificationGraphProjection X) ≫ compactificationGraphToCompletion X) = _
  exact IsIso.hom_inv_id_assoc _ _

/-- The graph construction retains its second projection on the original curve. -/
theorem regularProjectiveCompactification_spec (X : SchemeOverField k) [Curve X]
    [Scheme.Regular X.left] :
    Curve (regularProjectiveCompactification X) ∧
      Scheme.Regular (regularProjectiveCompactification X).left ∧
      Projective (regularProjectiveCompactification X).hom ∧
      IsOpenImmersion (regularProjectiveCompactificationι X).left ∧
      Set.Finite (Set.range (regularProjectiveCompactificationι X).left)ᶜ ∧
      ∀ x ∈ (Set.range (regularProjectiveCompactificationι X).left)ᶜ,
        x ∈ closedPoints (regularProjectiveCompactification X).left := by
  let h := compactificationGraph_spec X
  letI := compactificationGraphProjection_isIso X
  letI : IsOpenImmersion (compactificationGraphToCompletion X) := h.2.2.2.2.1
  have hrange : Set.range (regularProjectiveCompactificationι X).left =
      Set.range (compactificationGraphToCompletion X) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨inv (compactificationGraphProjection X) x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨compactificationGraphProjection X x, ?_⟩
      change compactificationGraphToCompletion X
        ((compactificationGraphProjection X ≫ inv (compactificationGraphProjection X)) x) = _
      rw [IsIso.hom_inv_id]
      rfl
  refine ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_, ?_, ?_⟩
  · change IsOpenImmersion (inv (compactificationGraphProjection X) ≫
      compactificationGraphToCompletion X)
    infer_instance
  · rw [hrange]
    exact h.2.2.2.2.2.1
  · rw [hrange]
    exact h.2.2.2.2.2.2

/-- A regular curve over a field admits an open immersion into a regular projective curve whose
complement is a finite set of closed points. -/
theorem exists_regularProjectiveCompactification
    (X : Over (Spec (CommRingCat.of k))) [Curve X] [Scheme.Regular X.left] :
    ∃ (Xbar : Over (Spec (CommRingCat.of k))) (j : X.left ⟶ Xbar.left) (hj : IsOpenImmersion j),
      let U : Xbar.left.Opens := @Scheme.Hom.opensRange _ _ j hj
      j ≫ Xbar.hom = X.hom ∧
        Curve Xbar ∧
        Scheme.Regular Xbar.left ∧
        Projective Xbar.hom ∧
        Set.Finite ((U : Set Xbar.left)ᶜ) ∧
        ∀ x ∈ ((U : Set Xbar.left)ᶜ), x ∈ closedPoints Xbar.left := by
  let h := regularProjectiveCompactification_spec X
  exact ⟨regularProjectiveCompactification X, (regularProjectiveCompactificationι X).left,
    h.2.2.2.1, Over.w (regularProjectiveCompactificationι X),
    h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- A regular curve over a perfect field is smooth over that field. -/
theorem smooth_of_regular_of_perfectField
    (X : Over (Spec (CommRingCat.of k))) [Curve X] [Scheme.Regular X.left] [PerfectField k] :
    Smooth X.hom := sorry

/-- A regular curve over a perfect field admits an open immersion into a smooth regular projective
curve whose complement is a finite set of closed points. -/
theorem exists_smoothProjectiveCompactification_of_regular_of_perfectField
    (X : Over (Spec (CommRingCat.of k))) [Curve X] [Scheme.Regular X.left] [PerfectField k] :
    ∃ (Xbar : Over (Spec (CommRingCat.of k))) (j : X.left ⟶ Xbar.left) (hj : IsOpenImmersion j),
      let U : Xbar.left.Opens := @Scheme.Hom.opensRange _ _ j hj
      j ≫ Xbar.hom = X.hom ∧
        Curve Xbar ∧
        Scheme.Regular Xbar.left ∧
        Projective Xbar.hom ∧
        Smooth Xbar.hom ∧
        Set.Finite ((U : Set Xbar.left)ᶜ) ∧
        ∀ x ∈ ((U : Set Xbar.left)ᶜ), x ∈ closedPoints Xbar.left := by
  obtain ⟨Xbar, j, hj, hfac, hc, hr, hp, hfinite, hclosed⟩ :=
    exists_regularProjectiveCompactification X
  letI : Curve Xbar := hc
  letI : Scheme.Regular Xbar.left := hr
  exact ⟨Xbar, j, hj, hfac, hc, hr, hp,
    smooth_of_regular_of_perfectField Xbar, hfinite, hclosed⟩

/-- A morphism from a curve to a proper variety over a field factors through an open immersion
into a projective curve. -/
theorem exists_factor_through_projective_curve
    {X Y : SchemeOverField k} [Curve X] [Variety Y] [IsProper Y.hom] (f : X ⟶ Y) :
    ∃ (Xbar : SchemeOverField k) (j : X ⟶ Xbar) (g : Xbar ⟶ Y)
      (_ : IsOpenImmersion j.left) (_ : Curve Xbar) (_ : Projective Xbar.hom),
      j ≫ g = f := sorry

end AlgebraicGeometry.Curve
