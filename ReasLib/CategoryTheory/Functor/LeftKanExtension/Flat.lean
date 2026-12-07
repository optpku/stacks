module

public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.Logic.UnivLE
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite limits of flat left Kan extensions of type-valued presheaves

A representably flat functor makes the comma categories indexing its presheaf left Kan
extension filtered. When those categories have small object types, their colimits in `Type w`
commute with finite limits. The category object and morphism universes may vary independently.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w uC vC uD vD

namespace CategoryTheory.Functor

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the presheaf Kan extension is the colimit over its comma category.
Only the objects of this comma category need to be small in the value universe. -/
noncomputable def typeLanEvaluationIsoColim
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (F : C ⥤ D) (X : D) [∀ Y : D, Small.{w} (CostructuredArrow F Y)]
    [∀ P : C ⥤ Type w, F.HasLeftKanExtension P] :
    F.lan ⋙ (evaluation D (Type w)).obj X ≅
      (whiskeringLeft _ _ (Type w)).obj (CostructuredArrow.proj F X) ⋙ colim :=
  NatIso.ofComponents (fun G =>
    IsColimit.coconePointUniqueUpToIso
      (isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X)
      (colimit.isColimit _)) (fun {G₁ G₂} φ => by
    apply (isPointwiseLeftKanExtensionLeftKanExtensionUnit F G₁ X).hom_ext
    intro T
    have h₁ := fun (G : C ⥤ Type w) => IsColimit.comp_coconePointUniqueUpToIso_hom
      (isPointwiseLeftKanExtensionLeftKanExtensionUnit F G X) (colimit.isColimit _) T
    have h₂ := congr_app (F.lanUnit.naturality φ) T.left
    dsimp at h₁ h₂ ⊢
    simp only [Category.assoc] at h₁ ⊢
    simp only [Functor.lan, Functor.lanUnit] at h₂ ⊢
    rw [reassoc_of% h₁, NatTrans.naturality_assoc, ← reassoc_of% h₂, h₁,
      ι_colimMap, Functor.whiskerLeft_app]
    rfl)

/-- Representable flatness gives filtered comma colimits; these commute with finite
limits in `Type w`. This formulation bounds the actual comma objects, independently
of their ambient universe. -/
theorem typePresheafLan_preservesFiniteLimits_of_smallComma
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (F : C ⥤ D) [RepresentablyFlat F]
    [∀ X : Dᵒᵖ, Small.{w} (CostructuredArrow F.op X)]
    [∀ P : Cᵒᵖ ⥤ Type w, F.op.HasLeftKanExtension P] :
    PreservesFiniteLimits
      (F.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ Dᵒᵖ ⥤ Type w) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{w}
  intro J _ _
  apply preservesLimitsOfShape_of_evaluation (F.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ Dᵒᵖ ⥤ Type w) J
  intro X
  haveI : IsFiltered (CostructuredArrow F.op X) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence F (Opposite.unop X))
  exact preservesLimitsOfShape_of_natIso (typeLanEvaluationIsoColim F.op X).symm

/-- The object-small, locally small version of left exactness for presheaf Kan extension.
`Small C` bounds the source objects and `LocallySmall D` bounds each arrow into an image
object; neither asserts an inequality between their ambient universes. -/
instance typePresheafLan_preservesFiniteLimits_of_small
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (F : C ⥤ D) [RepresentablyFlat F] [Small.{w} C] [LocallySmall.{w} D]
    [∀ P : Cᵒᵖ ⥤ Type w, F.op.HasLeftKanExtension P] :
    PreservesFiniteLimits
      (F.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ Dᵒᵖ ⥤ Type w) :=
  typePresheafLan_preservesFiniteLimits_of_smallComma F

/-- Left Kan extension of type-valued presheaves along the opposite of a representably flat
functor preserves finite limits. The size condition bounds the object types of the comma
categories; the existing Kan-extension instances specify the functor being tested. -/
@[stacks 00X5 "left-exact presheaf inverse image"]
instance typePresheafLan_preservesFiniteLimits
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (F : C ⥤ D) [RepresentablyFlat F] [UnivLE.{max uC vD, w}]
    [∀ P : Cᵒᵖ ⥤ Type w, F.op.HasLeftKanExtension P] :
    PreservesFiniteLimits
      (F.op.lan : (Cᵒᵖ ⥤ Type w) ⥤ Dᵒᵖ ⥤ Type w) := by
  haveI : ∀ X : Dᵒᵖ, Small.{w} (CostructuredArrow F.op X) := fun _ ↦ inferInstance
  exact typePresheafLan_preservesFiniteLimits_of_smallComma F

end CategoryTheory.Functor
