module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.Logic.UnivLE

/-!
# Universe lifts of bundled commutative rings

This module packages universe lifting as a functor on bundled commutative rings.
-/

@[expose] public section

open CategoryTheory

universe u w

namespace CommRingCat

/-- The universe lift of a morphism of bundled commutative rings. -/
def liftedMap {R S : CommRingCat.{u}} (f : R ⟶ S) :
    CommRingCat.of (ULift.{w, u} R) ⟶ CommRingCat.of (ULift.{w, u} S) :=
  CommRingCat.ofHom f.hom.ulift

/-- Universe lifting carries identity ring morphisms to identity morphisms. -/
theorem liftedMap_id (R : CommRingCat.{u}) :
    liftedMap.{u, w} (𝟙 R) = 𝟙 (CommRingCat.of (ULift.{w, u} R)) := by
  ext x
  rfl

/-- Universe lifting carries composites of ring morphisms to composites. -/
theorem liftedMap_comp {R S T : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ T) :
    liftedMap.{u, w} (f ≫ g) = liftedMap.{u, w} f ≫ liftedMap.{u, w} g := by
  ext x
  rfl

/-- Universe lifting as a functor on bundled commutative rings. -/
def universeLift : CommRingCat.{u} ⥤ CommRingCat.{max u w} where
  obj R := CommRingCat.of (ULift.{w, u} R)
  map f := liftedMap.{u, w} f
  map_id R := liftedMap_id.{u, w} R
  map_comp f g := liftedMap_comp.{u, w} f g

/-- The object action of `universeLift` is the ordinary `ULift` of the
underlying commutative ring. -/
theorem universeLift_obj (R : CommRingCat.{u}) :
    (universeLift.{u, w}).obj R = CommRingCat.of (ULift.{w, u} R) := rfl

/-- The morphism action of `universeLift` is induced by `RingHom.ulift`. -/
theorem universeLift_map {R S : CommRingCat.{u}} (f : R ⟶ S) :
    (universeLift.{u, w}).map f = CommRingCat.ofHom f.hom.ulift := rfl

/-- Universe lifting of commutative rings commutes with forgetting to abelian
groups, by the identity on underlying `ULift` additive groups. -/
def universeLiftForgetAddIso :
    CommRingCat.universeLift.{u, w} ⋙
        forget₂ CommRingCat.{max u w} RingCat.{max u w} ⋙
          forget₂ RingCat.{max u w} AddCommGrpCat.{max u w} ≅
      forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u} ⋙
          AddCommGrpCat.uliftFunctor.{w, u} where
  hom := { app := fun R => 𝟙 _, naturality := by intros; ext x; rfl }
  inv := { app := fun R => 𝟙 _, naturality := by intros; ext x; rfl }
  hom_inv_id := by ext R x; rfl
  inv_hom_id := by ext R x; rfl

section Shrink

variable [UnivLE.{u, w}]

/-- Resize coefficients using the proved smallness bound and the canonical
`Shrink.ringEquiv.{w}`. Morphisms are conjugated by those same equivalences. -/
noncomputable def universeShrink : CommRingCat.{u} ⥤ CommRingCat.{w} where
  obj R := CommRingCat.of (Shrink.{w} R)
  map {R S} f := CommRingCat.ofHom
    ((Shrink.ringEquiv.{w} S).symm.toRingHom.comp
      (f.hom.comp (Shrink.ringEquiv.{w} R).toRingHom))
  map_id R := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (Shrink.ringEquiv.{w} R).symm_apply_apply x
  map_comp {R S T} f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change (Shrink.ringEquiv.{w} T).symm (g.hom (f.hom (Shrink.ringEquiv.{w} R x))) =
      (Shrink.ringEquiv.{w} T).symm (g.hom
        (Shrink.ringEquiv.{w} S ((Shrink.ringEquiv.{w} S).symm
          (f.hom (Shrink.ringEquiv.{w} R x)))))
    rw [RingEquiv.apply_symm_apply]

/-- The resized coefficient morphism decodes to the original morphism. -/
@[simp]
theorem universeShrink_map_apply {R S : CommRingCat.{u}} (f : R ⟶ S)
    (x : (universeShrink.{u, w}).obj R) :
    Shrink.ringEquiv.{w} S (((universeShrink.{u, w}).map f).hom x) =
      f.hom (Shrink.ringEquiv.{w} R x) :=
  (Shrink.ringEquiv.{w} S).apply_symm_apply _

/-- The same calculation with an original coefficient as input. -/
@[simp]
theorem universeShrink_map_equiv_symm {R S : CommRingCat.{u}} (f : R ⟶ S)
    (x : R) :
    ((universeShrink.{u, w}).map f).hom ((Shrink.ringEquiv.{w} R).symm x) =
      (Shrink.ringEquiv.{w} S).symm (f.hom x) := by
  change (Shrink.ringEquiv.{w} S).symm
      (f.hom (Shrink.ringEquiv.{w} R ((Shrink.ringEquiv.{w} R).symm x))) = _
  rw [RingEquiv.apply_symm_apply]

end Shrink

end CommRingCat
