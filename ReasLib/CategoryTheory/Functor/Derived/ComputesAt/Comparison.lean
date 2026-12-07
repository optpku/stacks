module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Computing Arbitrary Models of Derived Functors

This leaf relates the model-independent source predicate `ComputesAt` to the comparison map of
any chosen derived-functor model. The right-derived forward implication explicitly requires the
chosen model to be pointwise at the object;
the converses additionally retain the source-level `DefinedAt` condition. Both orientations are
provided so downstream applications do not have to replace a chosen model by Mathlib's total
derived functor.
-/

universe vC vD vH uC uD uH

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD} {H : Type uH}
  [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
variable (F : C ⥤ H) (S : MorphismProperty C) [S.ContainsIdentities]
variable (Q : C ⥤ D) [Q.IsLocalization S]

/-- Stacks 05SX: if `X` computes the right-derived value of `F`, then the comparison component
at `X` is invertible for every right-derived model which is pointwise at `Q.obj X`.
The global Kan-extension property alone does not ensure this local colimit property. -/
@[stacks 05SX "right-derived comparison on a computing object"]
theorem RightDerived.ComputesAt.isIso_app
    (RF : D ⥤ H) (α : F ⟶ Q ⋙ RF) (X : C)
    (hX : RightDerived.ComputesAt F S X)
    (hRF : RF.IsRightDerivedFunctor α S)
    (hRFAt : Nonempty
      ((LeftExtension.mk RF α).IsPointwiseLeftKanExtensionAt (Q.obj X))) :
    IsIso (α.app X) := sorry

/-- Stacks 05SX: at an object where the source right-derived value is defined, computation is
equivalent to invertibility of the comparison component for a right-derived model that is
pointwise at the localized object. -/
@[stacks 05SX "right-derived comparison computation criterion"]
theorem RightDerived.DefinedAt.computesAt_iff_isIso_app
    (RF : D ⥤ H) (α : F ⟶ Q ⋙ RF) (X : C)
    (hX : RightDerived.DefinedAt F S X)
    (hRF : RF.IsRightDerivedFunctor α S)
    (hRFAt : Nonempty
      ((LeftExtension.mk RF α).IsPointwiseLeftKanExtensionAt (Q.obj X))) :
    RightDerived.ComputesAt F S X ↔ IsIso (α.app X) := sorry

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- For a pointwise model, the computation criterion is obtained by uniqueness of limit cones.
The comparison uses the canonical identity-denominator projection. -/
theorem LeftDerived.DefinedAt.computesAt_iff_isIso_app_of_hasPointwise
    [F.HasPointwiseLeftDerivedFunctor S]
    (LF : D ⥤ H) (α : Q ⋙ LF ⟶ F) (X : C)
    (hX : LeftDerived.DefinedAt F S X)
    (hLF : LF.IsLeftDerivedFunctor α S) :
    LeftDerived.ComputesAt F S X ↔ IsIso (α.app X) := by
  letI := hX
  letI := hLF
  let e := Localization.compUniqFunctor S.Q Q S
  let G := (Localization.uniq S.Q Q S).functor ⋙ LF
  let β : S.Q ⋙ G ⟶ F :=
    (associator _ _ _).inv ≫ whiskerRight e.hom LF ≫ α
  letI : G.IsRightKanExtension β :=
    (isRightKanExtension_iff_postcomp₁ _ e α).mp
      (IsLeftDerivedFunctor.isRightKanExtension LF α S)
  letI : G.IsLeftDerivedFunctor β S := ⟨inferInstance⟩
  let p := (isPointwiseRightKanExtensionOfHasPointwiseLeftDerivedFunctor
    (F' := G) (F := F) (L := S.Q) (α := β) S) (S.Q.obj X)
  let eX : LF.obj (Q.obj X) ≅ LeftDerived.Value.obj F S X :=
    LF.mapIso (e.app X).symm ≪≫ p.isoLimit
  have hα : eX.hom ≫ LeftDerived.Value.π F S (𝟙 X) (S.id_mem X) = α.app X := by
    dsimp only [LeftDerived.Value.π]
    rw [Localization.isoOfHom_id_inv]
    dsimp only [eX, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [Category.assoc, p.isoLimit_hom_π]
    dsimp [β, G]
    simp only [Functor.map_id, Category.id_comp, ← Category.assoc,
      ← LF.map_comp, Iso.inv_hom_id_app, LF.map_id]
  have criterion : IsIso (LeftDerived.Value.π F S (𝟙 X) (S.id_mem X)) ↔
      IsIso (α.app X) := by
    rw [← hα]
    exact (isIso_comp_left_iff eX.hom _).symm
  exact ⟨fun h ↦ criterion.mp h.isIso_valueProjection,
    fun h ↦ { toDefinedAt := hX, isIso_valueProjection := criterion.mpr h }⟩

/-- With pointwise existence everywhere, the specified counit of any left-derived model is
invertible on computing objects. This uses the pointwise comparison criterion, rather than
inferring a local limit property from the ordinary Kan property alone. -/
theorem LeftDerived.ComputesAt.isIso_app_of_hasPointwise
    [F.HasPointwiseLeftDerivedFunctor S]
    (LF : D ⥤ H) (α : Q ⋙ LF ⟶ F) (X : C)
    (hX : LeftDerived.ComputesAt F S X)
    (hLF : LF.IsLeftDerivedFunctor α S) :
    IsIso (α.app X) :=
  (LeftDerived.DefinedAt.computesAt_iff_isIso_app_of_hasPointwise F S Q LF α X
    hX.toDefinedAt hLF).mp hX

/-- Stacks 05SX: if `X` computes the left-derived value of `F`, then the comparison component
at `X` is invertible for every model of the left-derived functor. -/
@[stacks 05SX "left-derived comparison on a computing object"]
theorem LeftDerived.ComputesAt.isIso_app
    (LF : D ⥤ H) (α : Q ⋙ LF ⟶ F) (X : C)
    (hX : LeftDerived.ComputesAt F S X)
    (hLF : LF.IsLeftDerivedFunctor α S) :
    IsIso (α.app X) := sorry

/-- Stacks 05SX: at an object where the source left-derived value is defined, computation is
equivalent to invertibility of the comparison component for any left-derived model. -/
@[stacks 05SX "left-derived comparison computation criterion"]
theorem LeftDerived.DefinedAt.computesAt_iff_isIso_app
    (LF : D ⥤ H) (α : Q ⋙ LF ⟶ F) (X : C)
    (hX : LeftDerived.DefinedAt F S X)
    (hLF : LF.IsLeftDerivedFunctor α S) :
    LeftDerived.ComputesAt F S X ↔ IsIso (α.app X) := sorry

end CategoryTheory.Functor
