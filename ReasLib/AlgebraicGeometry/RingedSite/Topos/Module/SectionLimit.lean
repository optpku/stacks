module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Sections of a site-presented module pushforward

The pointwise right Kan extension used by a cocontinuous site presentation is
the canonical source of sections on a comma category.  This file only exposes
the limit coordinates; it does not add a site model to an arbitrary topos
morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.SiteUniverse

/-- A value universe containing a site of objects in `u + 1` admits type sheafification. -/
theorem types {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C) :
    HasSheafify J (Type (u + 1)) := by
  infer_instance

/-- The full structured-arrow limit for a site functor fits in `Type (u + 1)`. -/
theorem rightKan {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) (P : Cᵒᵖ ⥤ Type (u + 1)) : F.op.HasPointwiseRightKanExtension P := by
  intro V
  letI : HasLimitsOfShape (StructuredArrow V F.op) (Type (u + 1)) := by
    infer_instance
  infer_instance

end CategoryTheory.SiteUniverse

namespace RingedSite.ToposHom.ModulePushforward

universe uC vC uD vD w

variable {C : Type vC} [Category.{uC} C] {D : Type vD} [Category.{uD} D]

/-- The canonical limit coordinates for a pointwise right Kan extension. -/
noncomputable def sectionLimitIso (G : C ⥤ D) (P : Cᵒᵖ ⥤ Type w)
    [∀ Q : Cᵒᵖ ⥤ Type w, G.op.HasRightKanExtension Q]
    [G.op.HasPointwiseRightKanExtension P] (V : D) :
    (G.op.ran.obj P).obj (Opposite.op V) ≅
      limit (StructuredArrow.proj (Opposite.op V) G.op ⋙ P) :=
  G.op.ranObjObjIsoLimit P (Opposite.op V)

/-- Evaluation of a right-Kan section at a specified comma arrow. -/
def sectionEvaluation (G : C ⥤ D) (P : Cᵒᵖ ⥤ Type w)
    [∀ Q : Cᵒᵖ ⥤ Type w, G.op.HasRightKanExtension Q]
    [G.op.HasPointwiseRightKanExtension P] (V : D) (a : C)
    (g : G.obj a ⟶ V) (x : (G.op.ran.obj P).obj (Opposite.op V)) : P.obj (Opposite.op a) :=
  (sectionLimitIso G P V).hom x |>
    limit.π (StructuredArrow.proj (Opposite.op V) G.op ⋙ P)
      (StructuredArrow.mk g.op)

/-- The complete compatible family of a right-Kan section. -/
def compatibleFamily (G : C ⥤ D) (P : Cᵒᵖ ⥤ Type w)
    [∀ Q : Cᵒᵖ ⥤ Type w, G.op.HasRightKanExtension Q]
    [G.op.HasPointwiseRightKanExtension P] (V : D)
    (x : (G.op.ran.obj P).obj (Opposite.op V)) :
    ∀ q : StructuredArrow (Opposite.op V) G.op, P.obj q.right :=
  fun q =>
    (sectionLimitIso G P V).hom x |>
      limit.π (StructuredArrow.proj (Opposite.op V) G.op ⋙ P) q

/-- The evaluation wrapper is exactly the corresponding limit projection. -/
theorem sectionEvaluation_eq_projection (G : C ⥤ D) (P : Cᵒᵖ ⥤ Type w)
    [∀ Q : Cᵒᵖ ⥤ Type w, G.op.HasRightKanExtension Q]
    [G.op.HasPointwiseRightKanExtension P] (V : D) (a : C)
    (g : G.obj a ⟶ V) (x : (G.op.ran.obj P).obj (Opposite.op V)) :
    sectionEvaluation G P V a g x =
      ((sectionLimitIso G P V).hom ≫
        limit.π (StructuredArrow.proj (Opposite.op V) G.op ⋙ P)
          (StructuredArrow.mk g.op)) x :=
  rfl

/-- The comma-family projections satisfy the compatibility relation. -/
theorem compatibleFamily_isSection (G : C ⥤ D) (P : Cᵒᵖ ⥤ Type w)
    [∀ Q : Cᵒᵖ ⥤ Type w, G.op.HasRightKanExtension Q]
    [G.op.HasPointwiseRightKanExtension P] (V : D)
    (x : (G.op.ran.obj P).obj (Opposite.op V)) :
    ∀ q q' (φ : q ⟶ q'),
      (StructuredArrow.proj (Opposite.op V) G.op ⋙ P).map φ
          (compatibleFamily G P V x q) =
        compatibleFamily G P V x q' := by
  intro q q' φ
  have h := limit.w
    (StructuredArrow.proj (Opposite.op V) G.op ⋙ P) φ
  exact congrArg (fun k => k ((sectionLimitIso G P V).hom x)) h

section ModuleLevel

universe uXM vXM uYM vYM uDM vDM wM

variable {X : RingedSite.{uXM, vXM, wM}} {Y : RingedSite.{uYM, vYM, wM}}
variable [@GrothendieckTopology.HasSheafCompose X.carrier X.carrier.str RingCat.{wM}
    inferInstance (Type wM) inferInstance X.siteTopology (forget RingCat.{wM})]
  [@GrothendieckTopology.HasSheafCompose Y.carrier Y.carrier.str RingCat.{wM}
    inferInstance (Type wM) inferInstance Y.siteTopology (forget RingCat.{wM})]

/-- Evaluate a module-pushforward section after its underlying forgetful map
has been identified with the selected site right-Kan object. -/
def modulePushforwardSectionEvaluation
    (f : RingedSite.ToposHom X Y) {D : Type vDM} [Category.{uDM} D]
    (G : X.carrier ⥤ D)
    (M : @_root_.SheafOfModules.{wM} X.carrier X.carrier.str X.siteTopology X.structureSheaf)
    [∀ P : X.carrierᵒᵖ ⥤ Type wM, G.op.HasRightKanExtension P]
    [G.op.HasPointwiseRightKanExtension
      ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj M).obj]
    (VY : Y.carrier) (V : D) (a : X.carrier) (g : G.obj a ⟶ V)
    (forgetToKan :
      ((f.modulePushforward.obj M).val.obj (Opposite.op VY) : Type wM) →
        (G.op.ran.obj
          ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj M).obj).obj
          (Opposite.op V))
    (x : (f.modulePushforward.obj M).val.obj (Opposite.op VY)) :
    ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj M).val.obj
      (Opposite.op a) :=
  sectionEvaluation G
    ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj M).obj
    V a g (forgetToKan x)

theorem modulePushforwardSectionEvaluation_eq_sectionEvaluation
    (f : RingedSite.ToposHom X Y) {D : Type vDM} [Category.{uDM} D]
    (G : X.carrier ⥤ D)
    (M : @_root_.SheafOfModules.{wM} X.carrier X.carrier.str X.siteTopology X.structureSheaf)
    [∀ P : X.carrierᵒᵖ ⥤ Type wM, G.op.HasRightKanExtension P]
    [G.op.HasPointwiseRightKanExtension
      ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj M).obj]
    (VY : Y.carrier) (V : D) (a : X.carrier) (g : G.obj a ⟶ V)
    (forgetToKan :
      ((f.modulePushforward.obj M).val.obj (Opposite.op VY) : Type wM) →
        (G.op.ran.obj
          ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj M).obj).obj
          (Opposite.op V))
    (x : (f.modulePushforward.obj M).val.obj (Opposite.op VY)) :
    modulePushforwardSectionEvaluation f G M VY V a g forgetToKan x =
      sectionEvaluation G
        ((Sheaf.InternalModule.ToInternal.underlying X.structureSheaf).obj M).obj
        V a g (forgetToKan x) :=
  rfl

end ModuleLevel

end RingedSite.ToposHom.ModulePushforward

end
