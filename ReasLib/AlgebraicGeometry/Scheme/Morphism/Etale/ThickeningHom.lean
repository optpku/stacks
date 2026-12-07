module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.AffineLift
public import Mathlib.CategoryTheory.Types.Basic

/-!
# The inverse on Hom sets across a general thickening

The map to be inverted is the specified base-change map, and its invertibility
is recorded by a named proposition. This is a unique inverse, not a choice of
an extension object or an arbitrary comparison isomorphism (the D1 interface).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Etale

variable {S₀ S : Scheme.{u}} (i : S₀ ⟶ S) [IsThickening i]
variable (X Y : Over S) [Etale X.hom]

/-- The prescribed restriction map on morphisms, regarded as a morphism of types. -/
noncomputable def homRestrictionOfIsThickening :
    (Y ⟶ X) ⟶ ((Over.pullback i).obj Y ⟶ (Over.pullback i).obj X) :=
  TypeCat.ofHom fun a ↦ (Over.pullback i).map a

/-- Invertibility of the prescribed restriction map. This is kept named so any
proof debt in the thickening Hom theorem remains visible to callers of the inverse. -/
theorem homRestrictionOfIsThickening_isIso : IsIso (homRestrictionOfIsThickening i X Y) :=
  (CategoryTheory.isIso_iff_bijective _).mpr
    (overPullbackMap_bijective_of_isThickening i X Y)

/-- The unique inverse of the specified restriction map on Hom sets. -/
noncomputable def liftHomOfIsThickening
    (a : (Over.pullback i).obj Y ⟶ (Over.pullback i).obj X) : Y ⟶ X := by
  letI := homRestrictionOfIsThickening_isIso i X Y
  exact inv (homRestrictionOfIsThickening i X Y) a

@[simp]
theorem pullback_liftHomOfIsThickening
    (a : (Over.pullback i).obj Y ⟶ (Over.pullback i).obj X) :
    (Over.pullback i).map (liftHomOfIsThickening i X Y a) = a := by
  letI := homRestrictionOfIsThickening_isIso i X Y
  exact congrArg (fun f ↦ f a) (IsIso.inv_hom_id (homRestrictionOfIsThickening i X Y))

@[simp]
theorem liftHomOfIsThickening_pullback (a : Y ⟶ X) :
    liftHomOfIsThickening i X Y ((Over.pullback i).map a) = a := by
  letI := homRestrictionOfIsThickening_isIso i X Y
  exact congrArg (fun f ↦ f a) (IsIso.hom_inv_id (homRestrictionOfIsThickening i X Y))

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem fst_liftHomOfIsThickening
    (a : (Over.pullback i).obj Y ⟶ (Over.pullback i).obj X) :
    pullback.fst Y.hom i ≫ (liftHomOfIsThickening i X Y a).left =
      a.left ≫ pullback.fst X.hom i := by
  have hh := congrArg
    (fun b : (Over.pullback i).obj Y ⟶ (Over.pullback i).obj X ↦
      b.left ≫ pullback.fst X.hom i) (pullback_liftHomOfIsThickening i X Y a)
  change pullback.lift _ _ _ ≫ pullback.fst X.hom i = _ at hh
  simpa only [pullback.lift_fst] using hh

end AlgebraicGeometry.Etale
