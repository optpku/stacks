module

public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Point

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents
open scoped CategoryTheory.MonoidalCategory

universe w v u

variable (k : Type u) [Field k]
variable (GradedCorrespondence : Type u → Type v)
variable [Category.{w} (GradedCorrespondence k)]
variable [MonoidalCategory (GradedCorrespondence k)]
variable [SymmetricCategory (GradedCorrespondence k)]
variable (gradedObject : AlgebraicGeometry.SchemeOverField k → ℤ → GradedCorrespondence k)

namespace ChowMotive

/-- The tensor unit of the category of Chow motives is the identity formal image of the
ambient graded-correspondence unit, hence of the degree-zero motive of the spectrum of `k`
whenever that unit is identified with `gradedObject (SchemeOverField.point k) 0`. -/
theorem tensorUnit_eq
    (h_unit : 𝟙_ (GradedCorrespondence k) =
      gradedObject (AlgebraicGeometry.SchemeOverField.point k) 0) :
    𝟙_ (ChowMotive k GradedCorrespondence) =
      (gradedObject (AlgebraicGeometry.SchemeOverField.point k) 0 :
        Karoubi (GradedCorrespondence k)) := by
  change (toKaroubi (GradedCorrespondence k)).obj (𝟙_ (GradedCorrespondence k)) =
    (toKaroubi (GradedCorrespondence k)).obj _
  exact congrArg (toKaroubi (GradedCorrespondence k)).obj h_unit

/-!  The equality above is the specified identification of the geometric point
with the formal tensor unit.  Expose its transport as an `Iso`, so consumers
can use the actual inverse rather than treating a forward equality as an
isomorphism. -/

noncomputable def tensorUnitPointIso
    (h_unit : 𝟙_ (GradedCorrespondence k) =
      gradedObject (AlgebraicGeometry.SchemeOverField.point k) 0) :
    𝟙_ (ChowMotive k GradedCorrespondence) ≅
      (gradedObject (AlgebraicGeometry.SchemeOverField.point k) 0 :
        Karoubi (GradedCorrespondence k)) :=
  eqToIso (tensorUnit_eq k GradedCorrespondence gradedObject h_unit)

@[simp] theorem tensorUnitPointIso_hom
    (h_unit : 𝟙_ (GradedCorrespondence k) =
      gradedObject (AlgebraicGeometry.SchemeOverField.point k) 0) :
    (tensorUnitPointIso k GradedCorrespondence gradedObject h_unit).hom =
      eqToHom (tensorUnit_eq k GradedCorrespondence gradedObject h_unit) := rfl

@[simp] theorem tensorUnitPointIso_inv_hom_id
    (h_unit : 𝟙_ (GradedCorrespondence k) =
      gradedObject (AlgebraicGeometry.SchemeOverField.point k) 0) :
    (tensorUnitPointIso k GradedCorrespondence gradedObject h_unit).inv ≫
        (tensorUnitPointIso k GradedCorrespondence gradedObject h_unit).hom =
      𝟙 _ := (tensorUnitPointIso k GradedCorrespondence gradedObject h_unit).inv_hom_id

end ChowMotive
