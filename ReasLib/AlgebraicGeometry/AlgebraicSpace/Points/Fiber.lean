module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.PairFiber
public import Mathlib.Data.Set.Finite.Basic

/-!
# Set-theoretic fibres of morphisms of algebraic spaces

The fibre of a morphism `f : X ⟶ Y` of algebraic spaces over a point `y` of
`Y` is the preimage of `{y}` under the induced map on points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- The set-theoretic fibre of a morphism of algebraic spaces over a point of the
target, as a subset of `Points X` with the induced topology. -/
def fiberOver (f : X ⟶ Y) (y : Points Y) : Set (Points X) :=
  Points.map f ⁻¹' {y}

/-- Membership in the set-theoretic fibre is the equation on points. -/
theorem mem_fiberOver_iff (f : X ⟶ Y) {y : Points Y} {x : Points X} :
    x ∈ fiberOver f y ↔ Points.map f x = y :=
  Iff.rfl

/-- The set-theoretic fibre is the singleton preimage of the given point. -/
theorem fiberOver_eq (f : X ⟶ Y) (y : Points Y) :
    fiberOver f y = Points.map f ⁻¹' {y} :=
  rfl

/-- Replacing the point by the class of a field-valued representative does not
change the set-theoretic fibre. -/
theorem fiberOver_eq_of_mk (f : X ⟶ Y) (p : FieldValuedPoint Y) {y : Points Y}
    (hy : Points.mk p = y) :
    fiberOver f y = fiberOver f (Points.mk p) :=
  by rw [hy]

/-- The canonical map on points from the field-valued fibre lands in the
set-theoretic fibre over the class of `p`. -/
theorem mapsTo_fieldFiberι_fiberOver (f : X ⟶ Y) (p : FieldValuedPoint Y) :
    Set.MapsTo (Points.map (fieldFiberι f p)) Set.univ
      (fiberOver f (Points.mk p)) :=
  sorry

/-- The canonical map on points from the field-valued fibre is surjective onto
the set-theoretic fibre over the class of `p`. -/
theorem surjOn_pointsMap_fieldFiberι (f : X ⟶ Y) (p : FieldValuedPoint Y) :
    Set.SurjOn (Points.map (fieldFiberι f p)) Set.univ
      (fiberOver f (Points.mk p)) :=
  sorry

namespace Points

/-- The point equations on the pullback to a chart use the composite to the
unchanged side and the projection to the chart. -/
theorem mem_fibre_chart_iff {W W' X Z' : AlgebraicSpace S}
    (r : W' ⟶ W) (p : W ⟶ X) (q' : W' ⟶ Z')
    (x : Points X) (z' : Points Z') (w' : Points W') :
    w' ∈ fibre (r ≫ p) q' x z' ↔
      map p (map r w') = x ∧ map q' w' = z' := by
  change (map (r ≫ p) w' = x ∧ map q' w' = z') ↔ _
  rw [map_comp]

/-- Pulling one side back to any pointed chart gives exactly the original
pair-fibre as image, without requiring the chart to be globally surjective. -/
theorem image_fibre_chart_eq {W W' X Z Z' : AlgebraicSpace S}
    {r : W' ⟶ W} {q' : W' ⟶ Z'} {q : W ⟶ Z} {a : Z' ⟶ Z}
    (sq : IsPullback r q' q a) (p : W ⟶ X)
    (x : Points X) (z' : Points Z') (z : Points Z) (hz : map a z' = z) :
    map r '' fibre (r ≫ p) q' x z' = fibre p q x z := by
  ext w
  constructor
  · rintro ⟨w', hw', rfl⟩
    obtain ⟨hp, hq⟩ := (mem_fibre_chart_iff r p q' x z' w').mp hw'
    exact ⟨hp, by rw [pullbackComparison_condition sq w', hq, hz]⟩
  · rintro ⟨hp, hq⟩
    obtain ⟨w', hr, hq'⟩ := exists_of_map_eq sq w z' (hq.trans hz.symm)
    refine ⟨w', ?_, hr⟩
    exact (mem_fibre_chart_iff r p q' x z' w').mpr ⟨by rw [hr, hp], hq'⟩

/-- The pointed fibre of the original square is the image of the pointed
base-changed fibre.  This orientation is convenient for finite-image descent.
-/
theorem fibre_eq_image_of_isPullback {W W' X Z Z' : AlgebraicSpace S}
    {r : W' ⟶ W} {q' : W' ⟶ Z'} {q : W ⟶ Z} {a : Z' ⟶ Z}
    (sq : IsPullback r q' q a) (p : W ⟶ X)
    (x : Points X) (z' : Points Z') (z : Points Z) (hz : map a z' = z) :
    fibre p q x z = map r '' fibre (r ≫ p) q' x z' := by
  exact (image_fibre_chart_eq sq p x z' z hz).symm

/-- Finiteness descends along the image description furnished by a pointed
pullback square. -/
theorem fibre_finite_of_isPullback_lift {W W' X Z Z' : AlgebraicSpace S}
    {r : W' ⟶ W} {q' : W' ⟶ Z'} {q : W ⟶ Z} {a : Z' ⟶ Z}
    (sq : IsPullback r q' q a) (p : W ⟶ X)
    (x : Points X) (z' : Points Z') (z : Points Z) (hz : map a z' = z)
    (hf : (fibre (r ≫ p) q' x z').Finite) : (fibre p q x z).Finite := by
  rw [fibre_eq_image_of_isPullback sq p x z' z hz]
  exact hf.image (map r)

/-- Finiteness descends from a pointed chart pullback along its full image. -/
theorem finite_fibre_of_chart {W W' X Z Z' : AlgebraicSpace S}
    {r : W' ⟶ W} {q' : W' ⟶ Z'} {q : W ⟶ Z} {a : Z' ⟶ Z}
    (sq : IsPullback r q' q a) (p : W ⟶ X)
    (x : Points X) (z' : Points Z') (z : Points Z) (hz : map a z' = z)
    (hf : (fibre (r ≫ p) q' x z').Finite) : (fibre p q x z).Finite := by
  exact fibre_finite_of_isPullback_lift sq p x z' z hz hf

/-- Finiteness can be descended after two successive pointed base changes,
first on the second side and then on the first side of the pair-fibre. -/
theorem finite_fibre_of_two_charts {W W' W'' X X' Z Z' : AlgebraicSpace S}
    {r : W' ⟶ W} {q' : W' ⟶ Z'} {q : W ⟶ Z} {a : Z' ⟶ Z}
    (sqZ : IsPullback r q' q a) (p : W ⟶ X)
    {t : W'' ⟶ W'} {p' : W'' ⟶ X'} {b : X' ⟶ X}
    (sqX : IsPullback t p' (r ≫ p) b)
    (x' : Points X') (x : Points X) (hx : map b x' = x)
    (z' : Points Z') (z : Points Z) (hz : map a z' = z)
    (hf : (fibre (t ≫ q') p' z' x').Finite) : (fibre p q x z).Finite := by
  apply finite_fibre_of_chart sqZ p x z' z hz
  have h := finite_fibre_of_chart sqX q' z' x' x hx hf
  change ({w | map (r ≫ p) w = x ∧ map q' w = z'} : Set (Points W')).Finite
  convert h using 1
  ext w
  exact and_comm

end Points

end AlgebraicGeometry.AlgebraicSpace
