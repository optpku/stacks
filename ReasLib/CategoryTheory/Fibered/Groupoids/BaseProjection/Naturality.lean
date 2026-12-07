module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Base

/-!
# Naturality of the canonical base projection

Morphisms of categories fibred in groupoids commute with their canonical projections to the
identity fibration up to a canonical invertible 2-cell.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory
open Bicategory
open scoped Bicategory

universe u v w vS

namespace CategoryTheory.FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.Groupoids.{u, v, max u v, v} C}

/-- The whiskered projection comparison of a 1-morphism lifts the identity on the base. -/
private theorem baseProjection.naturality.isHomLift (f : X ⟶ Y) (a : X.total) :
    Functor.IsHomLift (base C).p (𝟙 (X.p.obj a))
      ((Functor.isoWhiskerRight (commIso f) (baseSection C)).hom.app a) := sorry

/-- A 1-morphism of categories fibred in groupoids is compatible with the canonical projections
to the identity fibration. -/
noncomputable def baseProjection.naturality (f : X ⟶ Y) :
    f ≫ baseProjection Y ≅ baseProjection X :=
  BasedFunctorIso.lift
    (BasedNatIso.mkNatIso
      (Functor.isoWhiskerRight (commIso f) (baseSection C))
      (baseProjection.naturality.isHomLift f))

namespace TwoULift

variable {X Y : FiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vS)), max v vS} C}

/-- The whiskered projection comparison of a 1-morphism lifts the identity on the base. -/
private theorem baseProjection.naturality.isHomLift (f : X ⟶ Y) (a : X.total) :
    Functor.IsHomLift (base.{u, v, w, vS} C).p (𝟙 (X.p.obj a))
      ((Functor.isoWhiskerRight (commIso f) (baseSection.{u, v, w, vS} C)).hom.app a)  := by
  change Functor.IsHomLift (base.{u, v, w, vS} C).p (𝟙 (X.p.obj a))
    ((baseSection.{u, v, w, vS} C).map ((eqToHom (FiberedCategoryOver.Groupoids.comm f)).app a))
  rw [eqToHom_app, eqToHom_map]
  exact IsHomLift.eqToHom_codomain_lift_id _ rfl

/-- A 1-morphism of categories fibred in groupoids is compatible with the canonical projections
to the identity fibration. -/
noncomputable def baseProjection.naturality (f : X ⟶ Y) :
    f ≫ baseProjection Y ≅ baseProjection X :=
  BasedFunctorIso.lift
    (BasedNatIso.mkNatIso
      (Functor.isoWhiskerRight (commIso f) (baseSection.{u, v, w, vS} C))
      (baseProjection.naturality.isHomLift.{u, v, w, vS} f))



/-- The forward naturality component is the image of the given morphism's projection equation. -/
@[simp] theorem baseProjection.naturality.hom.app (f : X ⟶ Y) (a : X.total) :
    (toNatTrans (baseProjection.naturality f).hom).app a =
      (baseSection.{u, v, w, vS} C).map ((commIso f).hom.app a) := rfl

/-- The inverse naturality component uses the inverse of that same specified comparison. -/
@[simp] theorem baseProjection.naturality.inv.app (f : X ⟶ Y) (a : X.total) :
    (toNatTrans (baseProjection.naturality f).inv).app a =
      (baseSection.{u, v, w, vS} C).map ((commIso f).inv.app a) := rfl

end TwoULift

end CategoryTheory.FiberedCategoryOver.Groupoids
