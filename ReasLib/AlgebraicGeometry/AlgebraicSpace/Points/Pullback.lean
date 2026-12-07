module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Points of a cartesian square of algebraic spaces

A cartesian square of algebraic spaces over a scheme `S` induces a comparison from the
points of the apex to the set-theoretic fibre product of points. That comparison is
surjective, though not in general injective.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Points

/-- The set-theoretic fibre product of points of algebraic spaces over a common target. -/
abbrev pullbackObj {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Type (u + 1) :=
  Types.PullbackObj (TypeCat.ofHom (map f)) (TypeCat.ofHom (map g))

section

variable {S : Scheme.{u}} {P X Y Z : AlgebraicSpace S}
variable {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The two legs of a cartesian square of algebraic spaces agree after mapping to points of the
common target. -/
theorem pullbackComparison_condition (h : IsPullback fst snd f g) (p : Points P) :
    map f (map fst p) = map g (map snd p) := by
  rw [← map_comp, ← map_comp, h.w]

/-- The comparison of points associated to a cartesian square of algebraic spaces. -/
def pullbackComparison (h : IsPullback fst snd f g) : Points P → pullbackObj f g :=
  fun p ↦ ⟨(map fst p, map snd p), pullbackComparison_condition h p⟩

/-- The first component of the points comparison is the map on points induced by `fst`. -/
theorem pullbackComparison_fst (h : IsPullback fst snd f g) (p : Points P) :
    (pullbackComparison h p).1.1 = map fst p := rfl

/-- The second component of the points comparison is the map on points induced by `snd`. -/
theorem pullbackComparison_snd (h : IsPullback fst snd f g) (p : Points P) :
    (pullbackComparison h p).1.2 = map snd p := rfl

/-- The points comparison sends a point of the apex to the compatible pair of its images. -/
theorem pullbackComparison_apply (h : IsPullback fst snd f g) (p : Points P) :
    pullbackComparison h p =
      ⟨(map fst p, map snd p), pullbackComparison_condition h p⟩ := rfl

/-- The comparison of points of a cartesian square of algebraic spaces is surjective. -/
theorem pullbackComparison_surjective (h : IsPullback fst snd f g) :
    Function.Surjective (pullbackComparison h) := by
  rintro ⟨⟨x, y⟩, hxy⟩
  revert hxy
  refine Quotient.inductionOn₂ x y ?_
  intro p q hxy
  obtain ⟨e⟩ := (mk_eq_mk_iff (p.map f) (q.map g)).mp hxy
  let a := ofOverHomMk e.left.schemeHom e.left.fac_structure ≫ p.hom
  let b := ofOverHomMk e.right.schemeHom e.right.fac_structure ≫ q.hom
  have hab : a ≫ f = b ≫ g :=
    (Category.assoc _ _ _).trans
      (e.left.fac_hom.trans e.right.fac_hom.symm) |>.trans (Category.assoc _ _ _).symm
  let r := FieldValuedPoint.of e.point.K e.point.structureHom (h.lift a b hab)
  have hx : map fst (mk r) = mk p := by
    apply (mk_eq_mk_iff _ _).mpr
    exact ⟨⟨r.map fst, FieldValuedPoint.Factorization.refl _,
      ⟨e.left.schemeHom, e.left.fac_structure, (h.lift_fst a b hab).symm⟩⟩⟩
  have hy : map snd (mk r) = mk q := by
    apply (mk_eq_mk_iff _ _).mpr
    exact ⟨⟨r.map snd, FieldValuedPoint.Factorization.refl _,
      ⟨e.right.schemeHom, e.right.fac_structure, (h.lift_snd a b hab).symm⟩⟩⟩
  exact ⟨mk r, Subtype.ext (Prod.ext hx hy)⟩

/-- A compatible pair of points of `X` and `Y` over `Z` lifts to a point of a cartesian apex. -/
theorem exists_of_map_eq (h : IsPullback fst snd f g) (x : Points X) (y : Points Y)
    (hxy : map f x = map g y) :
    ∃ p : Points P, map fst p = x ∧ map snd p = y := by
  obtain ⟨p, hp⟩ := pullbackComparison_surjective h ⟨(x, y), hxy⟩
  exact ⟨p, congrArg (fun z ↦ z.1.1) hp, congrArg (fun z ↦ z.1.2) hp⟩

/-- Fixing a point on one side of a cartesian square, the other projection
has image exactly the points with compatible image in the base. -/
theorem image_fixed_snd_eq (h : IsPullback fst snd f g) (y : Points Y) :
    map fst '' {w | map snd w = y} =
      {x | map f x = map g y} := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    change map f (map fst w) = map g y
    rw [pullbackComparison_condition h w, hw]
  · intro hx
    obtain ⟨w, hwx, hwy⟩ := exists_of_map_eq h x y hx
    exact ⟨w, hwy, hwx⟩

end

/-- Specialization of points-comparison surjectivity to a chosen fibre product. -/
theorem pullbackComparison_surjective_of_hasPullback {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g] :
    Function.Surjective (pullbackComparison (IsPullback.of_hasPullback f g)) :=
  pullbackComparison_surjective _

end AlgebraicGeometry.AlgebraicSpace.Points
