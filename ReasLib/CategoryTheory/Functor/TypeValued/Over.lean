module

public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
import all Mathlib.CategoryTheory.Functor.TypeValuedFlat

/-!
# Computation rules for the fiber-elements equivalence

The equivalence is owned by Mathlib.  This module supplies computation rules
for its functor and inverse, together with a compatibility abbreviation for
clients using the former local name.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.FunctorToTypes

variable {C : Type u} [Category.{v} C]

open CategoryOfElements in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Computational form of the functor of Mathlib's fiber-elements equivalence. -/
@[simp]
theorem fromOverFunctorElementsEquivalence_functor
    (F : C ⥤ Type w) {X : C} (x : F.obj X) :
    (fromOverFunctorElementsEquivalence F x).functor =
      { obj := fun u ↦
          Over.mk (homMk (F.elementsMk u.fst.left u.snd.1) _ u.fst.hom (by
            simpa only [Functor.elementsMk] using
              (mem_fromOverSubfunctor_iff (F := F) (x := x)
                (U := u.fst) u.snd.1).mp u.snd.2))
        map := fun f ↦
          Over.homMk (homMk _ _ f.val.left (Subtype.ext_iff.1 f.prop)) } := by
  exact Eq.trans (by rfl) (by rfl)

open CategoryOfElements in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Computational form of the inverse of Mathlib's fiber-elements equivalence. -/
@[simp]
theorem fromOverFunctorElementsEquivalence_inverse
    (F : C ⥤ Type w) {X : C} (x : F.obj X) :
    (fromOverFunctorElementsEquivalence F x).inverse =
      { obj := fun u ↦
          Functor.elementsMk _ (Over.mk u.hom.1) ⟨u.left.snd, (by
            simpa only [Functor.elementsMk] using
              (mem_fromOverSubfunctor_iff (F := F) (x := x)
                (U := Over.mk u.hom.1) u.left.snd).mpr u.hom.2)⟩
        map := fun f ↦
          homMk _ _ (Over.homMk f.left.val (Subtype.ext_iff.1 (Over.w f)))
            (by cat_disch) } := by
  exact Eq.trans (by rfl) (by rfl)

/-- Compatibility name for Mathlib's canonical fiber-elements equivalence. -/
abbrev FromOverFunctor.elementsEquivalence
    (F : C ⥤ Type w) {X : C} (x : F.obj X) :
    (fromOverFunctor F x).Elements ≌ Over (F.elementsMk X x) :=
  fromOverFunctorElementsEquivalence F x

end CategoryTheory.FunctorToTypes
