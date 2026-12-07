module

public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Basic
public import Mathlib.CategoryTheory.Conj
import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition in canonical Hom-presheaves

Restriction in the canonical Hom-presheaf of a `Cat`-valued pseudofunctor
preserves composition.  This is independent of any groupoid or stack
assumption and is the reusable algebraic input for automorphism-group lifts.
-/

@[expose] public section

universe uC vC uP vP

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor

variable {C : Type uC} [Category.{vC} C]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction in a canonical Hom-presheaf preserves the composition of two
compatible local morphisms. -/
theorem presheafHom_map_comp
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP})
    {U : C} {x y z : F.obj (.mk (op U))}
    {W₁ W₂ : (Over U)ᵒᵖ} (f : W₁ ⟶ W₂)
    (α : (F.presheafHom x y).obj W₁)
    (β : (F.presheafHom y z).obj W₁) :
    (F.presheafHom x z).map f (α ≫ β) =
      (F.presheafHom x y).map f α ≫ (F.presheafHom y z).map f β := by
  dsimp [presheafHom, LocallyDiscreteOpToCat.pullHom]
  simp [Functor.map_comp, Category.assoc, ← reassoc_of% Cat.Hom₂.comp_app]


set_option backward.isDefEq.respectTransparency false in
/-- Restriction of endomorphisms commutes with conjugation by a specified fiber isomorphism.
This calculation uses only pseudofunctorial composition, before any sheaf or gerbe condition. -/
theorem presheafHom_map_conj
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP})
    {U : C} {x y : F.obj (.mk (op U))} (e : x ≅ y)
    {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y)
    (a : (F.presheafHom x x).obj X) :
    (((F.map Y.unop.hom.op.toLoc).toFunctor.mapIso e).conj
      ((F.presheafHom x x).map f a)) =
    (F.presheafHom y y).map f
      (((F.map X.unop.hom.op.toLoc).toFunctor.mapIso e).conj a) := by
  let c := F.mapComp' X.unop.hom.op.toLoc f.unop.left.op.toLoc
    Y.unop.hom.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Over.w])
  change ((F.map Y.unop.hom.op.toLoc).toFunctor.map e.inv) ≫
      (c.hom.toNatTrans.app x ≫ (F.map f.unop.left.op.toLoc).toFunctor.map a ≫
        c.inv.toNatTrans.app x) ≫
      (F.map Y.unop.hom.op.toLoc).toFunctor.map e.hom =
    c.hom.toNatTrans.app y ≫ (F.map f.unop.left.op.toLoc).toFunctor.map
      ((F.map X.unop.hom.op.toLoc).toFunctor.map e.inv ≫ a ≫
        (F.map X.unop.hom.op.toLoc).toFunctor.map e.hom) ≫ c.inv.toNatTrans.app y
  have hi := c.hom.toNatTrans.naturality e.inv
  have hh := c.inv.toNatTrans.naturality e.hom
  dsimp at hi hh
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hi, hh]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction sends the identity local endomorphism to the identity. -/
theorem presheafHom_map_local_id
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP})
    {U : C} {x : F.obj (.mk (op U))}
    {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y) :
    (F.presheafHom x x).map f (𝟙 _) = 𝟙 _ := by
  let c := F.mapComp' X.unop.hom.op.toLoc f.unop.left.op.toLoc
    Y.unop.hom.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, Over.w])
  change c.hom.toNatTrans.app x ≫
    (F.map f.unop.left.op.toLoc).toFunctor.map (𝟙 _) ≫ c.inv.toNatTrans.app x = 𝟙 _
  rw [Functor.map_id]
  change ((Cat.Hom.toNatIso c).app x).hom ≫ 𝟙 _ ≫
    ((Cat.Hom.toNatIso c).app x).inv = 𝟙 _
  simp only [Category.id_comp, Iso.hom_inv_id]

/-- Restriction of a specified local isomorphism. Both maps are restrictions in the
canonical Hom-presheaves, with inverse laws obtained from preservation of composition. -/
def presheafHomRestrictIso
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP})
    {U : C} {x y : F.obj (.mk (op U))}
    {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y)
    (e : (F.map X.unop.hom.op.toLoc).toFunctor.obj x ≅
      (F.map X.unop.hom.op.toLoc).toFunctor.obj y) :
    (F.map Y.unop.hom.op.toLoc).toFunctor.obj x ≅
      (F.map Y.unop.hom.op.toLoc).toFunctor.obj y where
  hom := (F.presheafHom x y).map f e.hom
  inv := (F.presheafHom y x).map f e.inv
  hom_inv_id := by
    rw [← presheafHom_map_comp, e.hom_inv_id, presheafHom_map_local_id]
  inv_hom_id := by
    rw [← presheafHom_map_comp, e.inv_hom_id, presheafHom_map_local_id]

/-- Restriction commutes with conjugation by an arbitrary local isomorphism. The isomorphism
may vary with the chart; it need not come from an isomorphism over the original base. -/
theorem presheafHom_map_local_conj
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP})
    {U : C} {x y : F.obj (.mk (op U))}
    {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y)
    (e : (F.map X.unop.hom.op.toLoc).toFunctor.obj x ≅
      (F.map X.unop.hom.op.toLoc).toFunctor.obj y)
    (a : (F.presheafHom x x).obj X) :
    (F.presheafHom y y).map f (e.conj a) =
      (F.presheafHomRestrictIso f e).conj ((F.presheafHom x x).map f a) := by
  change (F.presheafHom y y).map f (e.inv ≫ a ≫ e.hom) =
    (F.presheafHom y x).map f e.inv ≫
      (F.presheafHom x x).map f a ≫ (F.presheafHom x y).map f e.hom
  rw [presheafHom_map_comp, presheafHom_map_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility wrapper for `PresheafHom.Map.IdentitySlice.overMk`, retaining the
implicit endpoint arguments of the original terminal-slice API. New callers should use
`PresheafHom.Map.IdentitySlice.overMk` directly. -/
theorem presheafHom_map_from_terminal
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP})
    {U V : C} {x y : F.obj (.mk (op U))} (f : V ⟶ U) (φ : x ⟶ y) :
    (F.presheafHom x y).map (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 U)).op
        (F.presheafHomObjHomEquiv φ) =
      (F.map f.op.toLoc).toFunctor.map φ := by
  exact PresheafHom.Map.IdentitySlice.overMk F f x y φ

end Pseudofunctor

end CategoryTheory
