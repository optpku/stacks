module

public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import Mathlib.Logic.Equiv.Defs

/-!
# Points of presheaves on schemes

Field-valued sections are identified when their restrictions agree over a common
extension field. The presheaf value universe is independent of the base universe.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace AlgebraicGeometry.SpacePresheaf

variable {S : Scheme.{u}}

/-- A field-valued point of a presheaf is a field-valued point of the base together
with a section over its spectrum. -/
structure FieldValuedPoint (F : (Over S)ᵒᵖ ⥤ Type v) where
  /-- The field spectrum and its structure morphism to the base. -/
  basePoint : Scheme.FieldValuedPoint S
  /-- The section over the field spectrum. -/
  value : F.obj (op basePoint.over)

namespace FieldValuedPoint

/-- Construct a field-valued section from a field, a structure morphism, and a section. -/
def of {F : (Over S)ᵒᵖ ⥤ Type v} (K : Type u) [Field K]
    (structureHom : Spec (.of K) ⟶ S)
    (value : F.obj (op (Over.mk structureHom))) : FieldValuedPoint F where
  basePoint := Scheme.FieldValuedPoint.of K structureHom
  value := value

/-- Apply a natural transformation to a field-valued section. -/
def map {F G : (Over S)ᵒᵖ ⥤ Type v} (p : FieldValuedPoint F) (f : F ⟶ G) :
    FieldValuedPoint G where
  basePoint := p.basePoint
  value := f.app (op p.basePoint.over) p.value

/-- Two field-valued sections are equivalent when they agree after restriction
to a common extension field over the base. -/
def Equivalent {F : (Over S)ᵒᵖ ⥤ Type v} (p q : FieldValuedPoint F) : Prop :=
  ∃ (r : Scheme.FieldValuedPoint S) (i : r ⟶ p.basePoint) (j : r ⟶ q.basePoint),
    F.map ((Scheme.FieldValuedPoint.toOver S).map i).op p.value =
      F.map ((Scheme.FieldValuedPoint.toOver S).map j).op q.value

/-- Every field-valued section is equivalent to itself. -/
theorem Equivalent.refl {F : (Over S)ᵒᵖ ⥤ Type v} (p : FieldValuedPoint F) :
    Equivalent p p := sorry

/-- Natural transformations preserve common-extension equivalence. -/
theorem Equivalent.map {F G : (Over S)ᵒᵖ ⥤ Type v} {p q : FieldValuedPoint F}
    (h : Equivalent p q) (f : F ⟶ G) : Equivalent (p.map f) (q.map f) := sorry

/-- Field-valued sections form a setoid under common-extension equivalence. -/
def equivalentSetoid (F : (Over S)ᵒᵖ ⥤ Type v) : Setoid (FieldValuedPoint F) where
  r := Equivalent
  iseqv := sorry

/-- The setoid relation is equality after restriction to a common extension field. -/
theorem equivalentSetoid_rel_iff {F : (Over S)ᵒᵖ ⥤ Type v}
    (p q : FieldValuedPoint F) : equivalentSetoid F p q ↔ Equivalent p q := sorry

end FieldValuedPoint

/-- The points of a presheaf are common-extension equivalence classes of
field-valued sections. -/
def Points (F : (Over S)ᵒᵖ ⥤ Type v) :=
  Quotient (FieldValuedPoint.equivalentSetoid F)

namespace Points

/-- The point represented by a field-valued section. -/
def mk {F : (Over S)ᵒᵖ ⥤ Type v} (p : FieldValuedPoint F) : Points F :=
  Quotient.mk (FieldValuedPoint.equivalentSetoid F) p

/-- Two representatives give the same point exactly when they agree over a
common extension field. -/
theorem mk_eq_mk_iff {F : (Over S)ᵒᵖ ⥤ Type v} (p q : FieldValuedPoint F) :
    mk p = mk q ↔ FieldValuedPoint.Equivalent p q := sorry

/-- A natural transformation induces a map on points. -/
def map {F G : (Over S)ᵒᵖ ⥤ Type v} (f : F ⟶ G) : Points F → Points G :=
  Quotient.map (fun p ↦ p.map f) fun _ _ h ↦ FieldValuedPoint.Equivalent.map h f

/-- The induced map on points applies the natural transformation to a representative. -/
theorem map_mk {F G : (Over S)ᵒᵖ ⥤ Type v} (f : F ⟶ G) (p : FieldValuedPoint F) :
    map f (mk p) = mk (p.map f) := sorry

end Points

namespace FieldValuedPoint

/-- Yoneda identifies field-valued sections of the functor of points with the
canonical field-valued morphisms into the algebraic space. -/
def algebraicSpaceEquiv (X : AlgebraicSpace S) :
    FieldValuedPoint X.functorOfPoints ≃ AlgebraicSpace.FieldValuedPoint X where
  toFun p := AlgebraicSpace.FieldValuedPoint.of p.basePoint.K p.basePoint.hom
    (yonedaEquiv.symm p.value)
  invFun p := of p.K p.structureHom p.elem
  left_inv := by
    intro p
    rcases p with ⟨b, x⟩
    cases b
    change of _ _ (yonedaEquiv (yonedaEquiv.symm x)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv := by
    intro p
    cases p
    change AlgebraicSpace.FieldValuedPoint.of _ _
      (yonedaEquiv.symm (yonedaEquiv _)) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- The Yoneda comparison identifies the two common-extension relations. -/
theorem algebraicSpaceEquiv_rel (X : AlgebraicSpace S)
    (p q : FieldValuedPoint X.functorOfPoints) :
    Equivalent p q ↔ AlgebraicSpace.FieldValuedPoint.Equivalent
      (algebraicSpaceEquiv X p) (algebraicSpaceEquiv X q) := by
  constructor
  · rintro ⟨b, i, j, h⟩
    let r : AlgebraicSpace.FieldValuedPoint X :=
      AlgebraicSpace.FieldValuedPoint.of b.K b.hom
        (yonedaEquiv.symm (X.functorOfPoints.map
          ((Scheme.FieldValuedPoint.toOver S).map i).op p.value))
    refine ⟨⟨r, ⟨Scheme.FieldValuedPoint.schemeHom i,
      Scheme.FieldValuedPoint.schemeHom_fac i, ?_⟩,
      ⟨Scheme.FieldValuedPoint.schemeHom j,
      Scheme.FieldValuedPoint.schemeHom_fac j, ?_⟩⟩⟩
    · change yoneda.map ((Scheme.FieldValuedPoint.toOver S).map i) ≫
        yonedaEquiv.symm p.value = yonedaEquiv.symm _
      exact yonedaEquiv_symm_naturality_left _ _ _
    · change yoneda.map ((Scheme.FieldValuedPoint.toOver S).map j) ≫
        yonedaEquiv.symm q.value = yonedaEquiv.symm _
      rw [yonedaEquiv_symm_naturality_left, h]
  · rintro ⟨e⟩
    let b := Scheme.FieldValuedPoint.of e.point.K e.point.structureHom
    let i : b ⟶ p.basePoint :=
      Scheme.FieldValuedPoint.homMk e.left.schemeHom e.left.fac_structure
    let j : b ⟶ q.basePoint :=
      Scheme.FieldValuedPoint.homMk e.right.schemeHom e.right.fac_structure
    refine ⟨b, i, j, ?_⟩
    apply yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_naturality_left, ← yonedaEquiv_symm_naturality_left]
    exact e.left.fac_hom.trans e.right.fac_hom.symm

/-- Changing only the value universe preserves the field and the section. -/
def uliftEquiv (F : (Over S)ᵒᵖ ⥤ Type v) :
    FieldValuedPoint (F ⋙ uliftFunctor.{w}) ≃ FieldValuedPoint F where
  toFun p := ⟨p.basePoint, p.value.down⟩
  invFun p := ⟨p.basePoint, ULift.up p.value⟩
  left_inv := by rintro ⟨b, ⟨x⟩⟩; rfl
  right_inv := by rintro ⟨b, x⟩; rfl

/-- Lifting the value universe does not change common-extension equivalence. -/
theorem uliftEquiv_rel (F : (Over S)ᵒᵖ ⥤ Type v)
    (p q : FieldValuedPoint (F ⋙ uliftFunctor.{w})) :
    Equivalent p q ↔ Equivalent (uliftEquiv F p) (uliftEquiv F q) := by
  constructor
  · rintro ⟨b, i, j, h⟩
    exact ⟨b, i, j, congrArg ULift.down h⟩
  · rintro ⟨b, i, j, h⟩
    exact ⟨b, i, j, ULift.ext _ _ h⟩

end FieldValuedPoint

namespace Points

/-- The canonical comparison with the main algebraic-space point model. -/
def algebraicSpaceEquiv (X : AlgebraicSpace S) :
    Points X.functorOfPoints ≃ AlgebraicSpace.Points X :=
  Quotient.congr (FieldValuedPoint.algebraicSpaceEquiv X)
    (FieldValuedPoint.algebraicSpaceEquiv_rel X)

/-- The comparison sends the class of a section to its Yoneda morphism. -/
@[simp]
theorem algebraicSpaceEquiv_mk (X : AlgebraicSpace S)
    (p : FieldValuedPoint X.functorOfPoints) :
    algebraicSpaceEquiv X (mk p) =
      AlgebraicSpace.Points.mk (FieldValuedPoint.algebraicSpaceEquiv X p) := rfl

/-- The inverse comparison sends a field-valued morphism to its Yoneda section. -/
@[simp]
theorem algebraicSpaceEquiv_symm_mk (X : AlgebraicSpace S)
    (p : AlgebraicSpace.FieldValuedPoint X) :
    (algebraicSpaceEquiv X).symm (AlgebraicSpace.Points.mk p) =
      mk ((FieldValuedPoint.algebraicSpaceEquiv X).symm p) := rfl

/-- The comparison commutes with the maps induced by algebraic-space morphisms. -/
theorem algebraicSpaceEquiv_map {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (x : Points X.functorOfPoints) :
    algebraicSpaceEquiv Y (map f x) =
      AlgebraicSpace.Points.map f (algebraicSpaceEquiv X x) := by
  refine Quotient.inductionOn x ?_
  intro p
  apply congrArg AlgebraicSpace.Points.mk
  change AlgebraicSpace.FieldValuedPoint.of _ _ (yonedaEquiv.symm (f.app _ p.value)) =
    AlgebraicSpace.FieldValuedPoint.of _ _ (yonedaEquiv.symm p.value ≫ f)
  exact congrArg (AlgebraicSpace.FieldValuedPoint.of p.basePoint.K p.basePoint.hom)
    (yonedaEquiv_symm_naturality_right p.basePoint.over f p.value).symm

/-- Points are independent of a lift of the presheaf's value universe. -/
def uliftEquiv (F : (Over S)ᵒᵖ ⥤ Type v) :
    Points (F ⋙ uliftFunctor.{w}) ≃ Points F :=
  Quotient.congr (FieldValuedPoint.uliftEquiv F) (FieldValuedPoint.uliftEquiv_rel F)

/-- The universe comparison lowers the section of a representative. -/
@[simp]
theorem uliftEquiv_mk (F : (Over S)ᵒᵖ ⥤ Type v)
    (p : FieldValuedPoint (F ⋙ uliftFunctor.{w})) :
    uliftEquiv F (mk p) = mk (FieldValuedPoint.uliftEquiv F p) := rfl

/-- Universe comparison is natural in the presheaf. -/
theorem uliftEquiv_map {F G : (Over S)ᵒᵖ ⥤ Type v} (f : F ⟶ G)
    (x : Points (F ⋙ uliftFunctor.{w})) :
    uliftEquiv G (map (Functor.whiskerRight f uliftFunctor) x) = map f (uliftEquiv F x) := by
  refine Quotient.inductionOn x ?_
  intro p
  rfl

/-- The algebraic-space comparison in any lifted sheaf value universe. -/
def uliftAlgebraicSpaceEquiv (X : AlgebraicSpace S) :
    Points (X.functorOfPoints ⋙ uliftFunctor.{v}) ≃ AlgebraicSpace.Points X :=
  (uliftEquiv X.functorOfPoints).trans (algebraicSpaceEquiv X)

/-- On representatives the lifted comparison lowers the section and applies Yoneda. -/
@[simp]
theorem uliftAlgebraicSpaceEquiv_mk (X : AlgebraicSpace S)
    (p : FieldValuedPoint (X.functorOfPoints ⋙ uliftFunctor.{v})) :
    uliftAlgebraicSpaceEquiv X (mk p) = AlgebraicSpace.Points.mk
      (FieldValuedPoint.algebraicSpaceEquiv X (FieldValuedPoint.uliftEquiv _ p)) := rfl

/-- The lifted comparison also commutes with induced maps. -/
theorem uliftAlgebraicSpaceEquiv_map {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (x : Points (X.functorOfPoints ⋙ uliftFunctor.{v})) :
    uliftAlgebraicSpaceEquiv Y (map (Functor.whiskerRight f uliftFunctor) x) =
      AlgebraicSpace.Points.map f (uliftAlgebraicSpaceEquiv X x) := by
  exact (congrArg (algebraicSpaceEquiv Y) (uliftEquiv_map f x)).trans
    (algebraicSpaceEquiv_map f (uliftEquiv _ x))

end Points

end AlgebraicGeometry.SpacePresheaf
