module

public import Mathlib.Logic.Equiv.Defs
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Scheme points versus algebraic-space points

A scheme over `S`, viewed as an algebraic space via `ofOver`, has field-valued points
canonically equivalent to the field-valued points of its underlying scheme. Passing to
equivalence classes yields a correspondence between the points of `X` as a scheme and the
points of `X` as an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace FieldValuedPoint

/-- View a field-valued point of the underlying scheme of `X : Over S` as a field-valued point
of the algebraic space `ofOver X`. -/
def ofScheme {X : Over S} (p : Scheme.FieldValuedPoint X.left) :
    FieldValuedPoint (ofOver X) :=
  FieldValuedPoint.of p.K (p.hom ≫ X.hom) (yoneda.map (Over.homMk p.hom))

/-- Recover the underlying scheme morphism of a field-valued point of `ofOver X`. -/
def toScheme {X : Over S} (q : FieldValuedPoint (ofOver X)) :
    Scheme.FieldValuedPoint X.left :=
  @Scheme.FieldValuedPoint.of X.left q.K q.field (yonedaEquiv q.hom).left

end FieldValuedPoint

namespace ofOver

/-- The scheme comparison followed by its inverse recovers the original scheme point. -/
theorem fieldValuedPointEquiv_left_inv (X : Over S)
    (p : Scheme.FieldValuedPoint X.left) :
    FieldValuedPoint.toScheme (FieldValuedPoint.ofScheme p) = p := by
  cases p
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The algebraic-space comparison followed by its inverse recovers the original point. -/
theorem fieldValuedPointEquiv_right_inv (X : Over S)
    (q : FieldValuedPoint (ofOver X)) :
    FieldValuedPoint.ofScheme (FieldValuedPoint.toScheme q) = q := by
  rcases q with @⟨K, field, σ, φ⟩
  obtain ⟨f, rfl⟩ := yoneda.map_surjective φ
  rcases f with ⟨f, r, hf⟩
  change Spec (.of K) ⟶ X.left at f
  change f ≫ X.hom = σ at hf
  have hη : ({ left := f, right := r, w := hf } : Over.mk σ ⟶ X) =
      Over.homMk f hf := Over.OverMorphism.ext rfl
  rw [hη]
  clear hη r
  subst σ
  simp only [FieldValuedPoint.ofScheme, FieldValuedPoint.toScheme,
    yonedaEquiv_yoneda_map]
  rfl

/-- Field-valued points of a scheme over `S` correspond to field-valued points of the
associated algebraic space. -/
def fieldValuedPointEquiv (X : Over S) :
    Scheme.FieldValuedPoint X.left ≃ FieldValuedPoint (ofOver X) where
  toFun := FieldValuedPoint.ofScheme
  invFun := FieldValuedPoint.toScheme
  left_inv := fieldValuedPointEquiv_left_inv X
  right_inv := fieldValuedPointEquiv_right_inv X

set_option backward.isDefEq.respectTransparency false in
/-- The representative equivalence identifies the scheme-side and algebraic-space-side
common-extension relations. -/
theorem fieldValuedPointEquiv_rel (X : Over S)
    (p q : Scheme.FieldValuedPoint X.left) :
    Scheme.FieldValuedPoint.equivalentSetoid X.left p q ↔
      equivalentSetoid (ofOver X)
        (fieldValuedPointEquiv X p) (fieldValuedPointEquiv X q) := by
  rw [Scheme.FieldValuedPoint.equivalentSetoid_rel_iff]
  constructor
  · rintro ⟨e⟩
    refine ⟨⟨FieldValuedPoint.ofScheme e.point, ?_, ?_⟩⟩
    · refine ⟨Scheme.FieldValuedPoint.schemeHom e.left, ?_, ?_⟩
      · exact (Category.assoc _ _ _).symm.trans
          (congrArg (fun k ↦ k ≫ X.hom) (Scheme.FieldValuedPoint.schemeHom_fac e.left))
      · change yoneda.map _ ≫ yoneda.map _ = yoneda.map _
        rw [← yoneda.map_comp]
        apply congrArg yoneda.map
        exact Over.OverMorphism.ext (Scheme.FieldValuedPoint.schemeHom_fac e.left)
    · refine ⟨Scheme.FieldValuedPoint.schemeHom e.right, ?_, ?_⟩
      · exact (Category.assoc _ _ _).symm.trans
          (congrArg (fun k ↦ k ≫ X.hom) (Scheme.FieldValuedPoint.schemeHom_fac e.right))
      · change yoneda.map _ ≫ yoneda.map _ = yoneda.map _
        rw [← yoneda.map_comp]
        apply congrArg yoneda.map
        exact Over.OverMorphism.ext (Scheme.FieldValuedPoint.schemeHom_fac e.right)
  · rintro ⟨e⟩
    refine ⟨⟨FieldValuedPoint.toScheme e.point, ?_, ?_⟩⟩
    · refine Scheme.FieldValuedPoint.homMk
        (p := FieldValuedPoint.toScheme e.point) (q := p) e.left.schemeHom ?_
      have hh : yoneda.map (Over.homMk e.left.schemeHom e.left.fac_structure) ≫
          yoneda.map (Over.homMk p.hom) = e.point.hom := e.left.fac_hom
      rw [← yoneda.map_comp] at hh
      have hs := congrArg (fun k : yoneda.obj e.point.overObj ⟶ yoneda.obj X ↦ (yonedaEquiv k).left) hh
      simp only [yonedaEquiv_yoneda_map, Over.comp_left] at hs
      exact hs
    · refine Scheme.FieldValuedPoint.homMk
        (p := FieldValuedPoint.toScheme e.point) (q := q) e.right.schemeHom ?_
      have hh : yoneda.map (Over.homMk e.right.schemeHom e.right.fac_structure) ≫
          yoneda.map (Over.homMk q.hom) = e.point.hom := e.right.fac_hom
      rw [← yoneda.map_comp] at hh
      have hs := congrArg (fun k : yoneda.obj e.point.overObj ⟶ yoneda.obj X ↦ (yonedaEquiv k).left) hh
      simp only [yonedaEquiv_yoneda_map, Over.comp_left] at hs
      exact hs

/-- The points of a scheme over `S` are in canonical bijection with the points of the
associated algebraic space. -/
def pointsEquiv (X : Over S) : X.left ≃ Points (ofOver X) :=
  (Scheme.FieldValuedPoint.classesEquiv X.left).symm.trans
    (Quotient.congr (fieldValuedPointEquiv X) (fieldValuedPointEquiv_rel X))

/-- The forward map of `pointsEquiv` sends a scheme point to the class of its residue-field
point, viewed as a field-valued point of `ofOver X`. -/
theorem pointsEquiv_apply (X : Over S) (x : X.left) :
    pointsEquiv X x =
      Points.mk (FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint x)) := rfl

/-- The inverse map of `pointsEquiv` sends the class of a field-valued point to the image of
the corresponding morphism of schemes. -/
theorem pointsEquiv_symm_apply (X : Over S) (p : FieldValuedPoint (ofOver X)) :
    (pointsEquiv X).symm (Points.mk p) = (FieldValuedPoint.toScheme p).image := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of points is natural in morphisms of schemes over `S`. -/
theorem pointsEquiv_naturality {X Y : Over S} (f : X ⟶ Y) (x : X.left) :
    pointsEquiv Y (f.left x) = Points.map (ofOverMap f) (pointsEquiv X x) := by
  apply (pointsEquiv Y).symm.injective
  rw [Equiv.symm_apply_apply, pointsEquiv_apply, Points.map_mk, pointsEquiv_symm_apply]
  have hp : FieldValuedPoint.toScheme
      ((FieldValuedPoint.ofScheme (Scheme.FieldValuedPoint.residuePoint x)).map (ofOverMap f)) =
      (Scheme.FieldValuedPoint.residuePoint x).map f.left := by
    let p := Scheme.FieldValuedPoint.residuePoint x
    let a : Over.mk (p.hom ≫ X.hom) ⟶ X := Over.homMk p.hom rfl
    change Scheme.FieldValuedPoint.of p.K
      (yonedaEquiv (yoneda.map a ≫ yoneda.map f)).left = _
    rw [← yoneda.map_comp, yonedaEquiv_yoneda_map]
    rfl
  rw [hp, Scheme.FieldValuedPoint.image_map, Scheme.FieldValuedPoint.image_residuePoint]

/-- The explicit inverse recovers a scheme point after comparison. -/
@[simp] theorem pointsEquiv_left_inv (X : Over S) (x : X.left) :
    (pointsEquiv X).symm (pointsEquiv X x) = x :=
  (pointsEquiv X).symm_apply_apply x

/-- Comparison recovers an algebraic-space point after the explicit inverse. -/
@[simp] theorem pointsEquiv_right_inv (X : Over S) (x : Points (ofOver X)) :
    pointsEquiv X ((pointsEquiv X).symm x) = x :=
  (pointsEquiv X).apply_symm_apply x


end ofOver

end AlgebraicGeometry.AlgebraicSpace
