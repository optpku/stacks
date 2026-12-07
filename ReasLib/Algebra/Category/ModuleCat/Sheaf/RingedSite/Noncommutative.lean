module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.CategoryTheory.Adjunction.Limits

/-! # General rings on a site
Right modules are the existing module sheaves over the pointwise opposite ring sheaf.
No tensor monoidal structure on left modules over a general ring is asserted.
-/
@[expose] public section

open CategoryTheory
universe u v w
namespace SheafOfModules.RingedSite.Noncommutative
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Pointwise opposite, with the original restriction homomorphisms. -/
def oppositePresheaf (R : Cᵒᵖ ⥤ RingCat.{w}) : Cᵒᵖ ⥤ RingCat.{w} where
  obj U := RingCat.of (R.obj U)ᵐᵒᵖ
  map f := RingCat.ofHom (RingHom.op (R.map f).hom)
  map_id U := by
    ext x
    exact congrArg MulOpposite.op (ConcreteCategory.congr_hom (R.map_id U) x.unop)
  map_comp f g := by
    ext x
    exact congrArg MulOpposite.op (ConcreteCategory.congr_hom (R.map_comp f g) x.unop)

/-- Opposite rings form an involutive equivalence, in every universe. -/
def oppositeRingFunctor : RingCat.{w} ⥤ RingCat.{w} where
  obj A := RingCat.of Aᵐᵒᵖ
  map f := RingCat.ofHom (RingHom.op f.hom)
  map_id A := by ext x; rfl
  map_comp f g := by ext x; rfl

/-- Explicit double-opposite identification. -/
def doubleOppositeIso (A : RingCat.{w}) : A ≅
    oppositeRingFunctor.obj (oppositeRingFunctor.obj A) :=
  RingEquiv.toRingCatIso
    { toFun := fun a => MulOpposite.op (MulOpposite.op a)
      invFun := fun a => a.unop.unop
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

/-- The inverse and both comparison maps are explicit double-opposite operations. -/
def oppositeRingEquivalence : RingCat.{w} ≌ RingCat.{w} where
  functor := oppositeRingFunctor
  inverse := oppositeRingFunctor
  unitIso := NatIso.ofComponents doubleOppositeIso (by intros; ext x; rfl)
  counitIso := (NatIso.ofComponents doubleOppositeIso (by intros; ext x; rfl)).symm
  functor_unitIso_comp A := by ext x; rfl

/-- Opposite preserves the sheaf condition since it is an equivalence of ring categories. -/
theorem oppositePresheaf_isSheaf (R : Sheaf J RingCat.{w}) :
    Presheaf.IsSheaf J (oppositePresheaf R.obj) := by
  exact Presheaf.isSheaf_comp_of_isSheaf J R.obj oppositeRingEquivalence.functor R.property

/-- The opposite sheaf uses exactly the pointwise opposite rings, without choosing a model. -/
def oppositeSheaf (R : Sheaf J RingCat.{w}) : Sheaf J RingCat.{w} :=
  ⟨oppositePresheaf R.obj, oppositePresheaf_isSheaf R⟩

end SheafOfModules.RingedSite.Noncommutative
