module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Logic.Small.Basic
public import Mathlib.Logic.UnivLE
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Size bounds and small models for descent sections

Separatedness embeds global sections into their restrictions on a cover, giving a size bound.
Once the pointwise size bounds have been proved, mathlib's `Shrink.addEquiv` transports the
carrier, group operations, restriction maps and sheaf condition to the smaller universe.
-/

@[expose] public section

universe u v w w'

namespace CategoryTheory.Sheaf

open Opposite

/-- A sheaf with small sections on a small covering has small sections on its target.
This proof constructs only the restriction embedding; it does not choose a small model. -/
theorem sections_small_of_cover
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (F : Sheaf J (Type w)) {U : C} (T : J.Cover U)
    [Small.{w'} T.Arrow]
    (h : ∀ I : T.Arrow, Small.{w'} (F.obj.obj (op I.Y))) :
    Small.{w'} (F.obj.obj (op U)) := by
  letI : ∀ I : T.Arrow, Small.{w'} (F.obj.obj (op I.Y)) := h
  apply small_of_injective (f := fun s (I : T.Arrow) ↦ F.obj.map I.f.op s)
  intro a b hab
  apply (F.property.isSheafFor T.1 T.condition).isSeparatedFor.ext
  intro V f hf
  exact congrFun hab ⟨V, f, hf⟩

/-- Pointwise resizing of an additive presheaf through the existing `Shrink.addEquiv`.
The `Small` instances must already be supplied; this definition proves no size assertion. -/
noncomputable def shrinkAddCommGrpPresheaf
    {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    [∀ U, Small.{w'} (P.obj U)] : Cᵒᵖ ⥤ AddCommGrpCat.{w'} where
  obj U := AddCommGrpCat.of (Shrink.{w'} (P.obj U))
  map {U V} f := AddCommGrpCat.ofHom
    ((Shrink.addEquiv (α := P.obj V)).symm.toAddMonoidHom.comp
      ((P.map f).hom.comp (Shrink.addEquiv (α := P.obj U)).toAddMonoidHom))
  map_id U := by
    apply AddCommGrpCat.ext
    intro a
    change (Shrink.addEquiv (α := P.obj U)).symm
      (P.map (𝟙 U) ((Shrink.addEquiv (α := P.obj U)) a)) = a
    rw [P.map_id]
    exact (Shrink.addEquiv (α := P.obj U)).symm_apply_apply a
  map_comp {U V W} f g := by
    apply AddCommGrpCat.ext
    intro a
    change (Shrink.addEquiv (α := P.obj W)).symm
        (P.map (f ≫ g) ((Shrink.addEquiv (α := P.obj U)) a)) =
      (Shrink.addEquiv (α := P.obj W)).symm
        (P.map g ((Shrink.addEquiv (α := P.obj V))
          ((Shrink.addEquiv (α := P.obj V)).symm
            (P.map f ((Shrink.addEquiv (α := P.obj U)) a)))))
    rw [P.map_comp]
    simp only [AddEquiv.apply_symm_apply]
    rfl

/-- The resizing equivalence commutes with every presheaf restriction. -/
theorem shrinkAddCommGrpPresheaf_map
    {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    [∀ U, Small.{w'} (P.obj U)] {U V : Cᵒᵖ} (f : U ⟶ V)
    (a : (shrinkAddCommGrpPresheaf P).obj U) :
    (Shrink.addEquiv (α := P.obj V)) ((shrinkAddCommGrpPresheaf P).map f a) =
      P.map f ((Shrink.addEquiv (α := P.obj U)) a) :=
  (Shrink.addEquiv (α := P.obj V)).apply_symm_apply _

/-- The pointwise small model of an additive sheaf is a sheaf by transport of the actual
restriction maps, not by a new sheaf-existence certificate. -/
theorem shrinkAddCommGrpPresheaf_isSheaf
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (F : Sheaf J AddCommGrpCat.{w}) [∀ U, Small.{w'} (F.obj.obj U)] :
    Presheaf.IsSheaf J (shrinkAddCommGrpPresheaf F.obj) := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat)
  rw [isSheaf_iff_isSheaf_of_type]
  apply (Presieve.isSheaf_iff_of_nat_equiv
    (P₁ := shrinkAddCommGrpPresheaf F.obj ⋙ CategoryTheory.forget AddCommGrpCat)
    (P₂ := F.obj ⋙ CategoryTheory.forget AddCommGrpCat)
    (fun {U} ↦ (Shrink.addEquiv (α := F.obj.obj (op U))).toEquiv)
    (fun {_ _} f a ↦ shrinkAddCommGrpPresheaf_map F.obj f.op a)).2
  exact (isSheaf_iff_isSheaf_of_type J _).1
    (Presheaf.isSheaf_comp_of_isSheaf J _ _ F.property)

/-- A small additive sheaf model, with the carrier and maps transported from the supplied
sheaf through mathlib's proved shrinking equivalence. -/
noncomputable def shrinkAddCommGrp
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (F : Sheaf J AddCommGrpCat.{w}) [∀ U, Small.{w'} (F.obj.obj U)] :
    Sheaf J AddCommGrpCat.{w'} :=
  ⟨shrinkAddCommGrpPresheaf F.obj, shrinkAddCommGrpPresheaf_isSheaf F⟩

end CategoryTheory.Sheaf
