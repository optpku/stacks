module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LinearSheafHom
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Point.FiniteLinearLift
public import ReasLib.CategoryTheory.Sites.Point.OverFiber
public import ReasLib.CategoryTheory.Sites.LocallyConstant.PointedChart
public import Mathlib.CategoryTheory.Sites.CoverLifting

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
noncomputable section
universe u

namespace ActualLinearHomStalk
variable {Y : Scheme.{u}}
variable (R : Type (u + 1)) [CommRing R] (xbar : GeometricPoint Y)
variable (F G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))

local instance etaleLocallySmall : LocallySmall.{u} Y.Etale :=
  CategoryTheory.locallySmall_self _

local instance overMapRightKan {U W : Y.Etale} (f : W ⟶ U)
    (P : (Over W)ᵒᵖ ⥤ ModuleCat.{u + 1} R) :
    (Over.map f).op.HasPointwiseRightKanExtension P := by
  intro V
  letI : Small.{u + 1} (StructuredArrow V (Over.map f).op) := small_self _
  letI : HasLimitsOfShape (StructuredArrow V (Over.map f).op) (ModuleCat.{u + 1} R) :=
    ModuleCat.hasLimitsOfShape
  infer_instance

local instance moduleMulticospanLimits (J : MulticospanShape.{u + 1, u + 1}) :
    HasLimitsOfShape (WalkingMulticospan J) (ModuleCat.{u + 1} R) :=
  ModuleCat.hasLimitsOfShape

/-- A common pointed neighborhood representing the local morphism germ and
the input germ. The equalities fix exactly which elements are represented. -/
structure Representative
    (α : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
        (ActualLinearSheafHom.obj Y R F G))
    (s : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F) where
  U : Y.Etale
  point : xbar.toSmallEtalePoint.fiber.obj U
  morphism : (ActualLinearSheafHom.obj Y R F G).obj.obj (op U)
  sectionValue : F.obj.obj (op U)
  morphism_germ : xbar.toSmallEtalePoint.toPresheafFiber U point
    (ActualLinearSheafHom.obj Y R F G).obj morphism = α
  section_germ : xbar.toSmallEtalePoint.toPresheafFiber U point F.obj sectionValue = s

/-- Choose representatives using the native stalk colimit, then restrict both values to
an actual common pointed neighborhood. -/
def representative
    (α : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
        (ActualLinearSheafHom.obj Y R F G))
    (s : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F) :
    Representative R xbar F G α s := by
  classical
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
      (CategoryTheory.forget (ModuleCat.{u + 1} R))
  let Φ := xbar.toSmallEtalePoint
  let H := ActualLinearSheafHom.obj Y R F G
  let hα := Φ.toPresheafFiber_jointly_surjective (P := H.obj) α
  let hs := Φ.toPresheafFiber_jointly_surjective (P := F.obj) s
  let Uα : Y.Etale := hα.choose
  let pα : Φ.fiber.obj Uα := hα.choose_spec.choose
  let zα : H.obj.obj (op Uα) := hα.choose_spec.choose_spec.choose
  let Us : Y.Etale := hs.choose
  let ps : Φ.fiber.obj Us := hs.choose_spec.choose
  let zs : F.obj.obj (op Us) := hs.choose_spec.choose_spec.choose
  let A : Φ.fiber.Elements := ⟨Uα, pα⟩
  let B : Φ.fiber.Elements := ⟨Us, ps⟩
  let N := IsCofiltered.min A B
  let left := IsCofiltered.minToLeft A B
  let right := IsCofiltered.minToRight A B
  exact
    { U := N.1
      point := N.2
      morphism := H.obj.map left.val.op zα
      sectionValue := F.obj.map right.val.op zs
      morphism_germ := by
        have h := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w left.val N.2 H.obj) zα
        rw [left.property] at h
        exact h.trans hα.choose_spec.choose_spec.choose_spec
      section_germ := by
        have h := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w right.val N.2 F.obj) zs
        rw [right.property] at h
        exact h.trans hs.choose_spec.choose_spec.choose_spec }

/-- Filteredness gives a common representative for two germs. -/
theorem representative_nonempty
    (α : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
        (ActualLinearSheafHom.obj Y R F G))
    (s : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F) :
    Nonempty (Representative R xbar F G α s) :=
  ⟨representative R xbar F G α s⟩

/-- Evaluate the local linear morphism before taking its germ. -/
def evaluateRepresentative
    {α : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
        (ActualLinearSheafHom.obj Y R F G)}
    {s : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F}
    (r : Representative R xbar F G α s) :
    (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj G :=
  xbar.toSmallEtalePoint.toPresheafFiber r.U r.point G.obj
    ((r.morphism.app (op (Over.mk (𝟙 r.U)))).hom r.sectionValue)

/-- Restriction of a local morphism and its argument preserves the evaluated germ. -/
theorem evaluation_restrict {U W : Y.Etale} (f : W ⟶ U)
    (p : xbar.toSmallEtalePoint.fiber.obj W)
    (a : (ActualLinearSheafHom.obj Y R F G).obj.obj (op U)) (s : F.obj.obj (op U)) :
    xbar.toSmallEtalePoint.toPresheafFiber W p G.obj
        ((((ActualLinearSheafHom.obj Y R F G).obj.map f.op a).app
          (op (Over.mk (𝟙 W)))).hom (F.obj.map f.op s)) =
      xbar.toSmallEtalePoint.toPresheafFiber U
        (xbar.toSmallEtalePoint.fiber.map f p) G.obj
        ((a.app (op (Over.mk (𝟙 U)))).hom s) := by
  have h := ConcreteCategory.congr_hom
    (a.naturality (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 U)).op) s
  change (a.app (op (Over.mk f))).hom (F.obj.map f.op s) =
    G.obj.map f.op ((a.app (op (Over.mk (𝟙 U)))).hom s) at h
  change xbar.toSmallEtalePoint.toPresheafFiber W p G.obj
      ((a.app (op (Over.mk f))).hom (F.obj.map f.op s)) = _
  rw [h]
  exact ConcreteCategory.congr_hom (xbar.toSmallEtalePoint.toPresheafFiber_w f p G.obj) _

set_option maxHeartbeats 2000000 in
/-- Germ evaluation does not depend on the common representative. -/
theorem evaluateRepresentative_eq
    {α : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
        (ActualLinearSheafHom.obj Y R F G)}
    {s : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F}
    (r t : Representative R xbar F G α s) :
    evaluateRepresentative R xbar F G r = evaluateRepresentative R xbar F G t := by
  letI : HasColimitsOfSize.{u, u} (ModuleCat.{u + 1} R) :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} (ModuleCat.{u + 1} R)
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
      (CategoryTheory.forget (ModuleCat.{u + 1} R))
  let Φ := xbar.toSmallEtalePoint
  let H := ActualLinearSheafHom.obj Y R F G
  let A : Φ.fiber.Elements := ⟨r.U, r.point⟩
  let B : Φ.fiber.Elements := ⟨t.U, t.point⟩
  let N := IsCofiltered.min A B
  let l := IsCofiltered.minToLeft A B
  let k := IsCofiltered.minToRight A B
  have germ (P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R)
      {T S : Φ.fiber.Elements} (f : T ⟶ S) (z : P.obj (op S.1)) :
      Φ.toPresheafFiber T.1 T.2 P (P.map f.val.op z) =
        Φ.toPresheafFiber S.1 S.2 P z := by
    have h := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w f.val T.2 P) z
    rw [f.property] at h
    exact h
  have ha : Φ.toPresheafFiber N.1 N.2 H.obj (H.obj.map l.val.op r.morphism) =
      Φ.toPresheafFiber N.1 N.2 H.obj (H.obj.map k.val.op t.morphism) := by
    rw [germ H.obj l, germ H.obj k, r.morphism_germ, t.morphism_germ]
  let E := Φ.equalityRefinement H.obj N _ _ ha
  have hs : Φ.toPresheafFiber E.neighborhood.1 E.neighborhood.2 F.obj
        (F.obj.map (E.map ≫ l).val.op r.sectionValue) =
      Φ.toPresheafFiber E.neighborhood.1 E.neighborhood.2 F.obj
        (F.obj.map (E.map ≫ k).val.op t.sectionValue) := by
    rw [germ F.obj (E.map ≫ l), germ F.obj (E.map ≫ k), r.section_germ, t.section_germ]
  let D := Φ.equalityRefinement F.obj E.neighborhood _ _ hs
  let fl := D.map ≫ E.map ≫ l
  let fk := D.map ≫ E.map ≫ k
  have hm : H.obj.map fl.val.op r.morphism = H.obj.map fk.val.op t.morphism := by
    have h := congrArg (fun z ↦ H.obj.map D.map.val.op z) E.eq_map
    simpa only [fl, fk, Category.assoc, ← ModuleCat.comp_apply, ← H.obj.map_comp,
      ← op_comp, CategoryOfElements.comp_val] using h
  have hv : F.obj.map fl.val.op r.sectionValue = F.obj.map fk.val.op t.sectionValue := by
    simpa only [fl, fk, Category.assoc, ← ModuleCat.comp_apply, ← F.obj.map_comp,
      ← op_comp, CategoryOfElements.comp_val] using D.eq_map
  have hl := evaluation_restrict R xbar F G fl.val D.neighborhood.2 r.morphism r.sectionValue
  have hk := evaluation_restrict R xbar F G fk.val D.neighborhood.2 t.morphism t.sectionValue
  rw [fl.property] at hl
  rw [fk.property] at hk
  apply hl.symm.trans
  rw [hm, hv]
  exact hk

/-- Evaluate the local morphism and input on a common pointed neighborhood,
then take the germ of the resulting section. -/
def evaluate
    (α : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
        (ActualLinearSheafHom.obj Y R F G))
    (s : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F) :
    (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj G :=
  evaluateRepresentative R xbar F G (representative R xbar F G α s)

/-- On germs from the same pointed neighborhood, evaluation is the germ of local evaluation. -/
theorem evaluate_germ (U : Y.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U)
    (α : (ActualLinearSheafHom.obj Y R F G).obj.obj (op U)) (s : F.obj.obj (op U)) :
    evaluate R xbar F G
        (xbar.toSmallEtalePoint.toPresheafFiber U p
          (ActualLinearSheafHom.obj Y R F G).obj α)
        (xbar.toSmallEtalePoint.toPresheafFiber U p F.obj s) =
      xbar.toSmallEtalePoint.toPresheafFiber U p G.obj
        ((α.app (op (Over.mk (𝟙 U)))).hom s) :=
  evaluateRepresentative_eq R xbar F G _
    { U := U
      point := p
      morphism := α
      sectionValue := s
      morphism_germ := rfl
      section_germ := rfl }

set_option backward.isDefEq.respectTransparency false in
/-- The explicit local evaluation is linear in both the morphism and its input. -/
def map : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
    (ActualLinearSheafHom.obj Y R F G) →ₗ[R]
    ((xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F →ₗ[R]
        (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj G) where
  toFun α :=
    { toFun := evaluate R xbar F G α
      map_add' := by
        intro s t
        letI : PreservesFilteredColimitsOfSize.{u, u}
            (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
          preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
            (CategoryTheory.forget (ModuleCat.{u + 1} R))
        let Φ := xbar.toSmallEtalePoint
        let H := ActualLinearSheafHom.obj Y R F G
        obtain ⟨U, p, a, ha⟩ := Φ.toPresheafFiber_jointly_surjective (P := H.obj) α
        obtain ⟨V, q, b, c, hb, hc⟩ := Φ.toPresheafFiber_jointly_surjective₂ (P := F.obj) s t
        let A : Φ.fiber.Elements := ⟨U, p⟩
        let B : Φ.fiber.Elements := ⟨V, q⟩
        let N := IsCofiltered.min A B
        let l := IsCofiltered.minToLeft A B
        let k := IsCofiltered.minToRight A B
        have ha' := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w l.val N.2 H.obj) a
        have hb' := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w k.val N.2 F.obj) b
        have hc' := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w k.val N.2 F.obj) c
        erw [l.property, ha] at ha'
        erw [k.property, hb] at hb'
        erw [k.property, hc] at hc'
        let a' := H.obj.map l.val.op a
        let b' := F.obj.map k.val.op b
        let c' := F.obj.map k.val.op c
        change Φ.toPresheafFiber N.1 N.2 H.obj a' = α at ha'
        change Φ.toPresheafFiber N.1 N.2 F.obj b' = s at hb'
        change Φ.toPresheafFiber N.1 N.2 F.obj c' = t at hc'
        have hsum := evaluate_germ R xbar F G N.1 N.2 a' (b' + c')
        have hleft := evaluate_germ R xbar F G N.1 N.2 a' b'
        have hright := evaluate_germ R xbar F G N.1 N.2 a' c'
        erw [map_add, ha', hb', hc'] at hsum
        erw [ha', hb'] at hleft
        erw [ha', hc'] at hright
        erw [hsum, hleft, hright]
        erw [(a'.app (op (Over.mk (𝟙 N.1)))).hom.map_add]
        exact (Φ.toPresheafFiber N.1 N.2 G.obj).hom.map_add _ _
      map_smul' := by
        intro c s
        change evaluate R xbar F G α (c • s) = c • evaluate R xbar F G α s
        let r := representative R xbar F G α s
        have he : evaluate R xbar F G α s = evaluateRepresentative R xbar F G r :=
          evaluateRepresentative_eq R xbar F G (representative R xbar F G α s) r
        have h : evaluate R xbar F G α (c • s) =
            xbar.toSmallEtalePoint.toPresheafFiber r.U r.point G.obj
              ((r.morphism.app (op (Over.mk (𝟙 r.U)))).hom (c • r.sectionValue)) := by
          simpa only [map_smul, r.morphism_germ, r.section_germ] using
            evaluate_germ R xbar F G r.U r.point r.morphism (c • r.sectionValue)
        erw [h, he]
        erw [(r.morphism.app (op (Over.mk (𝟙 r.U)))).hom.map_smul]
        exact (xbar.toSmallEtalePoint.toPresheafFiber r.U r.point G.obj).hom.map_smul c _ }
  map_add' := by
    intro α β
    ext s
    change evaluate R xbar F G (α + β) s =
      evaluate R xbar F G α s + evaluate R xbar F G β s
    letI : PreservesFilteredColimitsOfSize.{u, u}
        (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
      preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
        (CategoryTheory.forget (ModuleCat.{u + 1} R))
    let Φ := xbar.toSmallEtalePoint
    let H := ActualLinearSheafHom.obj Y R F G
    obtain ⟨U, p, a, b, ha, hb⟩ := Φ.toPresheafFiber_jointly_surjective₂ (P := H.obj) α β
    obtain ⟨V, q, c, hc⟩ := Φ.toPresheafFiber_jointly_surjective (P := F.obj) s
    let A : Φ.fiber.Elements := ⟨U, p⟩
    let B : Φ.fiber.Elements := ⟨V, q⟩
    let N := IsCofiltered.min A B
    let l := IsCofiltered.minToLeft A B
    let k := IsCofiltered.minToRight A B
    have ha' := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w l.val N.2 H.obj) a
    have hb' := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w l.val N.2 H.obj) b
    have hc' := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w k.val N.2 F.obj) c
    erw [l.property, ha] at ha'
    erw [l.property, hb] at hb'
    erw [k.property, hc] at hc'
    let a' := H.obj.map l.val.op a
    let b' := H.obj.map l.val.op b
    let c' := F.obj.map k.val.op c
    change Φ.toPresheafFiber N.1 N.2 H.obj a' = α at ha'
    change Φ.toPresheafFiber N.1 N.2 H.obj b' = β at hb'
    change Φ.toPresheafFiber N.1 N.2 F.obj c' = s at hc'
    have hsum := evaluate_germ R xbar F G N.1 N.2 (a' + b') c'
    have hleft := evaluate_germ R xbar F G N.1 N.2 a' c'
    have hright := evaluate_germ R xbar F G N.1 N.2 b' c'
    erw [map_add, ha', hb', hc'] at hsum
    erw [ha', hc'] at hleft
    erw [hb', hc'] at hright
    erw [hsum, hleft, hright]
    change Φ.toPresheafFiber N.1 N.2 G.obj
      ((a'.app (op (Over.mk (𝟙 N.1)))).hom c' + (b'.app (op (Over.mk (𝟙 N.1)))).hom c') = _
    exact (Φ.toPresheafFiber N.1 N.2 G.obj).hom.map_add _ _
  map_smul' := by
    intro c α
    ext s
    change evaluate R xbar F G (c • α) s = c • evaluate R xbar F G α s
    let r := representative R xbar F G α s
    have he : evaluate R xbar F G α s = evaluateRepresentative R xbar F G r :=
      evaluateRepresentative_eq R xbar F G (representative R xbar F G α s) r
    have h : evaluate R xbar F G (c • α) s =
        xbar.toSmallEtalePoint.toPresheafFiber r.U r.point G.obj
          (((c • r.morphism).app (op (Over.mk (𝟙 r.U)))).hom r.sectionValue) := by
      simpa only [map_smul, r.morphism_germ, r.section_germ] using
        evaluate_germ R xbar F G r.U r.point (c • r.morphism) r.sectionValue
    erw [h, he]
    change xbar.toSmallEtalePoint.toPresheafFiber r.U r.point G.obj
      (c • (r.morphism.app (op (Over.mk (𝟙 r.U)))).hom r.sectionValue) = _
    exact (xbar.toSmallEtalePoint.toPresheafFiber r.U r.point G.obj).hom.map_smul c _

/-- The slice/ambient comparison directly from the underlying presheaf colimit. -/
def overFiberIso (Φ : GrothendieckTopology.Point.{u} Y.smallEtaleTopology)
    (U : Y.Etale) (p : Φ.fiber.obj U) :
    (Φ.over p).sheafFiber.obj (F.over U) ≅ Φ.sheafFiber.obj F :=
  GrothendieckTopology.Point.OverFiber.presheafObjIso Φ p F.obj

/-- Localized stalk comparison on an actual section germ. -/
@[reassoc]
theorem overFiber_hom_fac (Φ : GrothendieckTopology.Point.{u} Y.smallEtaleTopology)
    (U : Y.Etale) (p : Φ.fiber.obj U) (V : Over U)
    (q : (Φ.over p).fiber.obj V) :
    (Φ.over p).toPresheafFiber V q (F.over U).obj ≫
        (overFiberIso R F Φ U p).hom = Φ.toPresheafFiber V.left q.val F.obj :=
  GrothendieckTopology.Point.OverFiber.presheafObjIso_hom_fac Φ p F.obj V q

variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)]

/-- Restricting a constant module sheaf along a map of neighborhoods keeps its constant model.
Both directions come from the native sheafification/continuous-pushforward comparison. -/
def constantRestrictionIso {U W : Y.Etale} (f : W ⟶ U) (M : ModuleCat.{u + 1} R) :
    (Y.smallEtaleTopology.overMapPullback (ModuleCat.{u + 1} R) f).obj
        ((constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M) ≅
      (constantSheaf (Y.smallEtaleTopology.over W) (ModuleCat.{u + 1} R)).obj M :=
  ((Over.map f).pushforwardContinuousSheafificationCompatibility (ModuleCat.{u + 1} R)
    (Y.smallEtaleTopology.over W) (Y.smallEtaleTopology.over U)).symm.app
      ((Functor.const (Over U)ᵒᵖ).obj M)

/-- The model of a given constant chart maps to the ambient stalk by its constant sections. -/
def modelToStalk (U : Y.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U)
    (M : ModuleCat.{u + 1} R)
    (e : F.over U ≅ (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M) :
    M ⟶ (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F :=
  (toSheafify (Y.smallEtaleTopology.over U)
      ((Functor.const (Over U)ᵒᵖ).obj M)).app (op (Over.mk (𝟙 U))) ≫
    e.inv.hom.app (op (Over.mk (𝟙 U))) ≫ xbar.toSmallEtalePoint.toPresheafFiber U p F.obj

omit [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)] in
set_option backward.isDefEq.respectTransparency false in
/-- The constant-sheaf adjunction extends the prescribed map on constant sections. -/
theorem constantSheafAdj_fac (U : Y.Etale) (M : ModuleCat.{u + 1} R)
    (H : Sheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R))
    (l : M ⟶ H.obj.obj (op (Over.mk (𝟙 U)))) :
    (toSheafify (Y.smallEtaleTopology.over U) ((Functor.const (Over U)ᵒᵖ).obj M)).app
        (op (Over.mk (𝟙 U))) ≫
      (((constantSheafAdj (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)
        Over.mkIdTerminal).homEquiv M H).symm l).hom.app (op (Over.mk (𝟙 U))) = l := by
  let adj := constantSheafAdj (Y.smallEtaleTopology.over U)
    (ModuleCat.{u + 1} R) Over.mkIdTerminal
  have h := (adj.homEquiv M H).apply_symm_apply l
  rw [Adjunction.homEquiv_unit] at h
  change (𝟙 M ≫ (toSheafify (Y.smallEtaleTopology.over U)
      ((Functor.const (Over U)ᵒᵖ).obj M)).app (op (Over.mk (𝟙 U)))) ≫
    (((constantSheafAdj (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)
      Over.mkIdTerminal).homEquiv M H).symm l).hom.app (op (Over.mk (𝟙 U))) = l at h
  simpa only [Category.id_comp] using h

omit [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)] in
set_option backward.isDefEq.respectTransparency false in
/-- Every germ on a supplied constant chart comes from a constant model section. -/
theorem modelToStalk_surjective (U : Y.Etale)
    (p : xbar.toSmallEtalePoint.fiber.obj U) (M : ModuleCat.{u + 1} R)
    (e : F.over U ≅ (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M) :
    Function.Surjective (modelToStalk R xbar F U p M e) := by
  letI : HasColimitsOfSize.{u, u} (ModuleCat.{u + 1} R) :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} (ModuleCat.{u + 1} R)
  letI : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
      (CategoryTheory.forget (ModuleCat.{u + 1} R))
  let Φ := xbar.toSmallEtalePoint
  let Ψ := Φ.over p
  let C := (Functor.const (Over U)ᵒᵖ).obj M
  let η := toSheafify (Y.smallEtaleTopology.over U) C
  letI : Presheaf.IsLocallySurjective (Y.smallEtaleTopology.over U) η :=
    Presheaf.isLocallySurjective_toSheafify' _ C
  let E := overFiberIso R F Φ U p
  let e' := Ψ.sheafFiber.mapIso e
  intro s
  obtain ⟨t, ht⟩ := Ψ.toPresheafFiber_map_surjective η (e'.hom (E.inv s))
  obtain ⟨V, q, m, rfl⟩ := Ψ.toPresheafFiber_jointly_surjective (P := C) t
  refine ⟨m, ?_⟩
  have hs : (Ψ.toPresheafFiber V q C ≫ Ψ.presheafFiber.map η ≫
      Ψ.sheafFiber.map e.inv ≫ E.hom) m = s := by
    change E.hom (e'.inv ((Ψ.presheafFiber.map η) (Ψ.toPresheafFiber V q C m))) = s
    rw [ht, Iso.hom_inv_id_apply, Iso.inv_hom_id_apply]
  have fac : Ψ.toPresheafFiber V q C ≫ Ψ.presheafFiber.map η ≫
      Ψ.sheafFiber.map e.inv ≫ E.hom =
        η.app (op V) ≫ e.inv.hom.app (op V) ≫ Φ.toPresheafFiber V.left q.val F.obj := by
    rw [Ψ.toPresheafFiber_naturality_assoc]
    change η.app (op V) ≫ (Ψ.toPresheafFiber V q _ ≫
      Ψ.presheafFiber.map e.inv.hom ≫ E.hom) = _
    rw [Ψ.toPresheafFiber_naturality_assoc, overFiber_hom_fac]
  rw [fac] at hs
  let f : V ⟶ Over.mk (𝟙 U) := Over.homMk V.hom
  have hn := (η ≫ e.inv.hom).naturality f.op
  have hp : Φ.fiber.map V.hom q.val = p :=
    (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber p (U := V) q.val).1 q.property
  have hc : modelToStalk R xbar F U p M e =
      η.app (op V) ≫ e.inv.hom.app (op V) ≫ Φ.toPresheafFiber V.left q.val F.obj := by
    change (η ≫ e.inv.hom).app (op (Over.mk (𝟙 U))) ≫ Φ.toPresheafFiber U p F.obj = _
    have hn' : η.app (op V) ≫ e.inv.hom.app (op V) =
        (η ≫ e.inv.hom).app (op (Over.mk (𝟙 U))) ≫ F.obj.map V.hom.op := by
      change 𝟙 M ≫ (η.app (op V) ≫ e.inv.hom.app (op V)) =
        (η ≫ e.inv.hom).app (op (Over.mk (𝟙 U))) ≫ F.obj.map V.hom.op at hn
      simpa only [Category.id_comp] using hn
    rw [← Category.assoc, hn', Category.assoc, Φ.toPresheafFiber_w, hp]
  rw [hc]
  exact hs

omit [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)] in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the constant model sections, before taking germs. -/
theorem constantSections_restrict {U W : Y.Etale} (f : W ⟶ U)
    (M : ModuleCat.{u + 1} R)
    (e : F.over U ≅ (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M) :
    (toSheafify (Y.smallEtaleTopology.over W) ((Functor.const (Over W)ᵒᵖ).obj M)).app
        (op (Over.mk (𝟙 W))) ≫
      (((Y.smallEtaleTopology.overMapPullback (ModuleCat.{u + 1} R) f).mapIso e ≪≫
        constantRestrictionIso R f M).inv.hom.app (op (Over.mk (𝟙 W)))) =
    (toSheafify (Y.smallEtaleTopology.over U) ((Functor.const (Over U)ᵒᵖ).obj M)).app
        (op (Over.mk (𝟙 U))) ≫ e.inv.hom.app (op (Over.mk (𝟙 U))) ≫ F.obj.map f.op := by
  let η := toSheafify (Y.smallEtaleTopology.over U) ((Functor.const (Over U)ᵒᵖ).obj M)
  have hc := congrArg (fun z ↦ z.app (op (Over.mk (𝟙 W))))
    ((Over.map f).toSheafify_pullbackSheafificationCompatibility
      (ModuleCat.{u + 1} R) (Y.smallEtaleTopology.over W)
      (Y.smallEtaleTopology.over U) ((Functor.const (Over U)ᵒᵖ).obj M))
  have hc' : (toSheafify (Y.smallEtaleTopology.over W)
      ((Functor.const (Over W)ᵒᵖ).obj M)).app (op (Over.mk (𝟙 W))) ≫
        (constantRestrictionIso R f M).inv.hom.app (op (Over.mk (𝟙 W))) =
      η.app (op (Over.mk f)) := hc
  have hn := (η ≫ e.inv.hom).naturality
    (Over.homMk f : Over.mk f ⟶ Over.mk (𝟙 U)).op
  change _ ≫ ((constantRestrictionIso R f M).inv.hom.app (op (Over.mk (𝟙 W))) ≫
      e.inv.hom.app (op (Over.mk f))) = _
  rw [← Category.assoc, hc']
  change 𝟙 M ≫ (η.app (op (Over.mk f)) ≫ e.inv.hom.app (op (Over.mk f))) =
    (η.app (op (Over.mk (𝟙 U))) ≫ e.inv.hom.app (op (Over.mk (𝟙 U)))) ≫ F.obj.map f.op at hn
  simpa only [Category.id_comp, Category.assoc] using hn

omit [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)] in
set_option backward.isDefEq.respectTransparency false in
/-- The constant-sheaf adjunction reads a map on its constant sections. -/
theorem constantSheafAdj_homEquiv (U : Y.Etale) (M : ModuleCat.{u + 1} R)
    (H : Sheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R))
    (a : (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M ⟶ H) :
    (constantSheafAdj (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)
        Over.mkIdTerminal).homEquiv M H a =
      (toSheafify (Y.smallEtaleTopology.over U) ((Functor.const (Over U)ᵒᵖ).obj M)).app
        (op (Over.mk (𝟙 U))) ≫ a.hom.app (op (Over.mk (𝟙 U))) := by
  let adj := constantSheafAdj (Y.smallEtaleTopology.over U)
    (ModuleCat.{u + 1} R) Over.mkIdTerminal
  have h := constantSheafAdj_fac R U M H (adj.homEquiv M H a)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

omit [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)] in
set_option backward.isDefEq.respectTransparency false in
/-- Constant model germs are unchanged when the pointed chart is restricted. -/
theorem modelToStalk_restrict {U W : Y.Etale} (f : W ⟶ U)
    (p : xbar.toSmallEtalePoint.fiber.obj U) (q : xbar.toSmallEtalePoint.fiber.obj W)
    (hp : xbar.toSmallEtalePoint.fiber.map f q = p) (M : ModuleCat.{u + 1} R)
    (e : F.over U ≅ (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M) :
    modelToStalk R xbar F W q M
        ((Y.smallEtaleTopology.overMapPullback (ModuleCat.{u + 1} R) f).mapIso e ≪≫
          constantRestrictionIso R f M) = modelToStalk R xbar F U p M e := by
  unfold modelToStalk
  rw [← Category.assoc, constantSections_restrict]
  simp only [Category.assoc]
  rw [xbar.toSmallEtalePoint.toPresheafFiber_w, hp]

/-- The finite linear lift used by the chart inverse, with its prescribed stalk map. -/
def inverseLiftOnChart [Finite R]
    (U : Y.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U)
    (M : ModuleCat.{u + 1} R) [Module.Finite R M]
    (e : F.over U ≅ (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M)
    (h : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F →ₗ[R]
      (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj G) :
    (xbar.toSmallEtalePoint.over p).LinearLift.{u, u, u + 1, u + 1, u + 1} (G.over U).obj M
      (modelToStalk R xbar F U p M e ≫ ModuleCat.ofHom h ≫
        (overFiberIso R G xbar.toSmallEtalePoint U p).inv) := by
  letI : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
      (CategoryTheory.forget (ModuleCat.{u + 1} R))
  exact (xbar.toSmallEtalePoint.over p).linearLift.{u, u, u + 1, u + 1, u + 1} (G.over U).obj M _

/-- Realize a stalk homomorphism on a smaller neighborhood of a supplied finite constant chart. -/
def inverseGermOnChart [Finite R]
    (U : Y.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U)
    (M : ModuleCat.{u + 1} R) [Module.Finite R M]
    (e : F.over U ≅ (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M)
    (h : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F →ₗ[R]
      (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj G) :
    (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
      (ActualLinearSheafHom.obj Y R F G) := by
  let Φ := xbar.toSmallEtalePoint
  let L := inverseLiftOnChart R xbar F G U p M e h
  let W := L.U.left
  let eW : F.over W ≅
      (constantSheaf (Y.smallEtaleTopology.over W) (ModuleCat.{u + 1} R)).obj M :=
    (Y.smallEtaleTopology.overMapPullback (ModuleCat.{u + 1} R) L.U.hom).mapIso e ≪≫
      constantRestrictionIso R L.U.hom M
  let a : F.over W ⟶ G.over W := eW.hom ≫
    ((constantSheafAdj (Y.smallEtaleTopology.over W) (ModuleCat.{u + 1} R)
      Over.mkIdTerminal).homEquiv M (G.over W)).symm L.map
  exact Φ.toPresheafFiber W L.point.val (ActualLinearSheafHom.obj Y R F G).obj a.hom

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The chart construction evaluates a local section germ by the specified stalk homomorphism. -/
theorem evaluate_inverseGermOnChart_germ [Finite R]
    (U : Y.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U)
    (M : ModuleCat.{u + 1} R) [Module.Finite R M]
    (e : F.over U ≅ (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M)
    (h : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F →ₗ[R]
      (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj G)
    (V : Y.Etale) (q : xbar.toSmallEtalePoint.fiber.obj V) (s : F.obj.obj (op V)) :
    evaluate R xbar F G (inverseGermOnChart R xbar F G U p M e h)
        (xbar.toSmallEtalePoint.toPresheafFiber V q F.obj s) =
      h (xbar.toSmallEtalePoint.toPresheafFiber V q F.obj s) := by
  let Φ := xbar.toSmallEtalePoint
  let Ψ := Φ.over p
  letI : HasColimitsOfSize.{u, u} (ModuleCat.{u + 1} R) :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} (ModuleCat.{u + 1} R)
  letI : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
      (CategoryTheory.forget (ModuleCat.{u + 1} R))
  let E := overFiberIso R G Φ U p
  let g : M ⟶ Ψ.sheafFiber.obj (G.over U) :=
    modelToStalk R xbar F U p M e ≫ ModuleCat.ofHom h ≫ E.inv
  let L := inverseLiftOnChart R xbar F G U p M e h
  let W := L.U.left
  let eW : F.over W ≅
      (constantSheaf (Y.smallEtaleTopology.over W) (ModuleCat.{u + 1} R)).obj M :=
    (Y.smallEtaleTopology.overMapPullback (ModuleCat.{u + 1} R) L.U.hom).mapIso e ≪≫
      constantRestrictionIso R L.U.hom M
  let b := ((constantSheafAdj (Y.smallEtaleTopology.over W) (ModuleCat.{u + 1} R)
    Over.mkIdTerminal).homEquiv M (G.over W)).symm L.map
  let a : F.over W ⟶ G.over W := eW.hom ≫ b
  let T : (Over W)ᵒᵖ := op (Over.mk (𝟙 W))
  let η := toSheafify (Y.smallEtaleTopology.over W) ((Functor.const (Over W)ᵒᵖ).obj M)
  have hp : Φ.fiber.map L.U.hom L.point.val = p :=
    (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber p (U := L.U) L.point.val).1
      L.point.property
  have hc : modelToStalk R xbar F W L.point.val M eW =
      modelToStalk R xbar F U p M e :=
    modelToStalk_restrict R xbar F L.U.hom p L.point.val hp M e
  have hL : L.map ≫ Φ.toPresheafFiber W L.point.val G.obj =
      modelToStalk R xbar F U p M e ≫ ModuleCat.ofHom h := by
    calc
      _ = (L.map ≫ Ψ.toPresheafFiber L.U L.point (G.over U).obj) ≫ E.hom := by
        rw [Category.assoc, overFiber_hom_fac]
      _ = g ≫ E.hom := congrArg (fun z ↦ z ≫ E.hom) L.map_germ
      _ = _ := by simp only [g, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have ea : η.app T ≫ eW.inv.hom.app T ≫ a.hom.app T = L.map := by
    have he := congrArg (fun z :
        (constantSheaf (Y.smallEtaleTopology.over W) (ModuleCat.{u + 1} R)).obj M ⟶
          (constantSheaf (Y.smallEtaleTopology.over W) (ModuleCat.{u + 1} R)).obj M ↦
        z.hom.app T) eW.inv_hom_id
    change eW.inv.hom.app T ≫ eW.hom.hom.app T = 𝟙 _ at he
    change η.app T ≫ eW.inv.hom.app T ≫ (eW.hom.hom.app T ≫ b.hom.app T) = _
    rw [← Category.assoc (eW.inv.hom.app T), he, Category.id_comp]
    exact constantSheafAdj_fac R W M (G.over W) L.map
  obtain ⟨m, hm⟩ := modelToStalk_surjective R xbar F W L.point.val M eW
    (Φ.toPresheafFiber V q F.obj s)
  refine (congrArg (evaluate R xbar F G (inverseGermOnChart R xbar F G U p M e h))
    hm.symm).trans ?_
  refine Eq.trans ?_ (congrArg h hm)
  change evaluate R xbar F G
      (Φ.toPresheafFiber W L.point.val (ActualLinearSheafHom.obj Y R F G).obj a.hom)
      (Φ.toPresheafFiber W L.point.val F.obj (eW.inv.hom.app T (η.app T m))) = _
  rw [evaluate_germ]
  change Φ.toPresheafFiber W L.point.val G.obj
      ((η.app T ≫ eW.inv.hom.app T ≫ a.hom.app T) m) = _
  rw [ea]
  change (L.map ≫ Φ.toPresheafFiber W L.point.val G.obj) m =
    (modelToStalk R xbar F W L.point.val M eW ≫ ModuleCat.ofHom h) m
  rw [hc, hL]
  rfl

/-- Evaluation of the supplied finite-chart construction is the original linear map.
This statement needs neither connectedness nor a globally chosen constant chart. -/
theorem map_inverseGermOnChart [Finite R]
    (U : Y.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U)
    (M : ModuleCat.{u + 1} R) [Module.Finite R M]
    (e : F.over U ≅ (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M)
    (h : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F →ₗ[R]
      (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj G) :
    map R xbar F G (inverseGermOnChart R xbar F G U p M e h) = h := by
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
      (CategoryTheory.forget (ModuleCat.{u + 1} R))
  ext s
  obtain ⟨V, q, t, rfl⟩ := xbar.toSmallEtalePoint.toPresheafFiber_jointly_surjective
    (P := F.obj) s
  exact evaluate_inverseGermOnChart_germ R xbar F G U p M e h V q t

set_option maxHeartbeats 2000000 in
omit [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)] in
set_option backward.isDefEq.respectTransparency false in
/-- Finitely many equal evaluations on the model give equality of local-Hom germs. -/
theorem germ_eq_onChart [Finite R]
    (U : Y.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U)
    (M : ModuleCat.{u + 1} R) [Module.Finite R M]
    (e : F.over U ≅ (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M)
    (a b : F.over U ⟶ G.over U)
    (hab : ∀ m : M,
      xbar.toSmallEtalePoint.toPresheafFiber U p G.obj
          (a.hom.app (op (Over.mk (𝟙 U)))
            (e.inv.hom.app (op (Over.mk (𝟙 U)))
              ((toSheafify (Y.smallEtaleTopology.over U)
                ((Functor.const (Over U)ᵒᵖ).obj M)).app (op (Over.mk (𝟙 U))) m))) =
        xbar.toSmallEtalePoint.toPresheafFiber U p G.obj
          (b.hom.app (op (Over.mk (𝟙 U)))
            (e.inv.hom.app (op (Over.mk (𝟙 U)))
              ((toSheafify (Y.smallEtaleTopology.over U)
                ((Functor.const (Over U)ᵒᵖ).obj M)).app (op (Over.mk (𝟙 U))) m)))) :
    xbar.toSmallEtalePoint.toPresheafFiber U p (ActualLinearSheafHom.obj Y R F G).obj a.hom =
      xbar.toSmallEtalePoint.toPresheafFiber U p (ActualLinearSheafHom.obj Y R F G).obj b.hom := by
  classical
  letI : HasColimitsOfSize.{u, u} (ModuleCat.{u + 1} R) :=
    hasColimitsOfSizeShrink.{u, u, u + 1, u + 1} (ModuleCat.{u + 1} R)
  letI : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} R)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
      (CategoryTheory.forget (ModuleCat.{u + 1} R))
  letI : Finite M := Module.finite_of_finite (R := R)
  let Φ := xbar.toSmallEtalePoint
  let N : Φ.fiber.Elements := ⟨U, p⟩
  let T : (Over U)ᵒᵖ := op (Over.mk (𝟙 U))
  let η := toSheafify (Y.smallEtaleTopology.over U) ((Functor.const (Over U)ᵒᵖ).obj M)
  let c (m : M) := Φ.equalityRefinement G.obj N
    (a.hom.app T (e.inv.hom.app T (η.app T m)))
    (b.hom.app T (e.inv.hom.app T (η.app T m))) (hab m)
  obtain ⟨W, g, k, hk⟩ := IsCofiltered.wideCospan (fun m : M ↦ (c m).map)
  have eqn (m : M) :
      G.obj.map g.val.op (a.hom.app T (e.inv.hom.app T (η.app T m))) =
        G.obj.map g.val.op (b.hom.app T (e.inv.hom.app T (η.app T m))) := by
    have he := congrArg (fun z ↦ G.obj.map (k m).val.op z) (c m).eq_map
    have hg : (k m).val ≫ (c m).map.val = g.val := congrArg Subtype.val (hk m)
    simpa only [← ModuleCat.comp_apply, ← G.obj.map_comp, ← op_comp, hg] using he
  let eW := (Y.smallEtaleTopology.overMapPullback (ModuleCat.{u + 1} R) g.val).mapIso e ≪≫
    constantRestrictionIso R g.val M
  let aW := (Y.smallEtaleTopology.overMapPullback (ModuleCat.{u + 1} R) g.val).map a
  let bW := (Y.smallEtaleTopology.overMapPullback (ModuleCat.{u + 1} R) g.val).map b
  let TW : (Over W.1)ᵒᵖ := op (Over.mk (𝟙 W.1))
  let ηW := toSheafify (Y.smallEtaleTopology.over W.1) ((Functor.const (Over W.1)ᵒᵖ).obj M)
  have fac (d : F.over U ⟶ G.over U) :
      ηW.app TW ≫ eW.inv.hom.app TW ≫ d.hom.app (op (Over.mk g.val)) =
        (η.app T ≫ e.inv.hom.app T ≫ d.hom.app T) ≫ G.obj.map g.val.op := by
    rw [← Category.assoc, constantSections_restrict]
    have hd := d.hom.naturality
      (Over.homMk g.val : Over.mk g.val ⟶ Over.mk (𝟙 U)).op
    change F.obj.map g.val.op ≫ d.hom.app (op (Over.mk g.val)) =
      d.hom.app T ≫ G.obj.map g.val.op at hd
    simp only [Category.assoc]
    rw [hd]
  have heq : aW = bW := by
    apply (cancel_epi eW.inv).1
    apply ((constantSheafAdj (Y.smallEtaleTopology.over W.1) (ModuleCat.{u + 1} R)
      Over.mkIdTerminal).homEquiv M (G.over W.1)).injective
    rw [constantSheafAdj_homEquiv, constantSheafAdj_homEquiv]
    change ηW.app TW ≫ eW.inv.hom.app TW ≫ a.hom.app (op (Over.mk g.val)) =
      ηW.app TW ≫ eW.inv.hom.app TW ≫ b.hom.app (op (Over.mk g.val))
    rw [fac, fac]
    ext m
    exact eqn m
  let H := ActualLinearSheafHom.obj Y R F G
  have heq' : H.obj.map g.val.op a.hom = H.obj.map g.val.op b.hom :=
    congrArg (fun z ↦ z.hom) heq
  have ha := Φ.toPresheafFiber_w_apply g.val W.2 H.obj a.hom
  have hb := Φ.toPresheafFiber_w_apply g.val W.2 H.obj b.hom
  rw [g.property] at ha hb
  exact ha.symm.trans ((congrArg (Φ.toPresheafFiber W.1 W.2 H.obj) heq').trans hb)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A supplied finite constant chart suffices for injectivity of germ evaluation. -/
theorem map_injective_onChart [Finite R]
    (U : Y.Etale) (p : xbar.toSmallEtalePoint.fiber.obj U)
    (M : ModuleCat.{u + 1} R) [Module.Finite R M]
    (e : F.over U ≅ (constantSheaf (Y.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)).obj M) :
    Function.Injective (map R xbar F G) := by
  intro α β h
  let Φ := xbar.toSmallEtalePoint
  let H := ActualLinearSheafHom.obj Y R F G
  let r := representative R xbar F G α 0
  let t := representative R xbar F G β 0
  let N : Φ.fiber.Elements := ⟨U, p⟩
  let A : Φ.fiber.Elements := ⟨r.U, r.point⟩
  let B : Φ.fiber.Elements := ⟨t.U, t.point⟩
  let W := IsCofiltered.min N (IsCofiltered.min A B)
  let g := IsCofiltered.minToLeft N (IsCofiltered.min A B)
  let f := IsCofiltered.minToRight N (IsCofiltered.min A B) ≫ IsCofiltered.minToLeft A B
  let l := IsCofiltered.minToRight N (IsCofiltered.min A B) ≫ IsCofiltered.minToRight A B
  let eW := (Y.smallEtaleTopology.overMapPullback (ModuleCat.{u + 1} R) g.val).mapIso e ≪≫
    constantRestrictionIso R g.val M
  let a : F.over W.1 ⟶ G.over W.1 := ObjectProperty.homMk (H.obj.map f.val.op r.morphism)
  let b : F.over W.1 ⟶ G.over W.1 := ObjectProperty.homMk (H.obj.map l.val.op t.morphism)
  have ha : Φ.toPresheafFiber W.1 W.2 H.obj a.hom = α := by
    have hh := Φ.toPresheafFiber_w_apply f.val W.2 H.obj r.morphism
    rw [f.property] at hh
    exact hh.trans r.morphism_germ
  have hb : Φ.toPresheafFiber W.1 W.2 H.obj b.hom = β := by
    have hh := Φ.toPresheafFiber_w_apply l.val W.2 H.obj t.morphism
    rw [l.property] at hh
    exact hh.trans t.morphism_germ
  rw [← ha, ← hb]
  apply germ_eq_onChart R xbar F G W.1 W.2 M eW a b
  intro m
  have hm := LinearMap.congr_fun h (modelToStalk R xbar F W.1 W.2 M eW m)
  change evaluate R xbar F G α (modelToStalk R xbar F W.1 W.2 M eW m) =
    evaluate R xbar F G β (modelToStalk R xbar F W.1 W.2 M eW m) at hm
  rw [← ha, ← hb] at hm
  exact (evaluate_germ R xbar F G W.1 W.2 a.hom _).symm.trans
    (hm.trans (evaluate_germ R xbar F G W.1 W.2 b.hom _))

variable [ConnectedSpace Y]
variable [hR : Finite R] [hF : Sheaf.IsFiniteTypeLocallyConstantModule F]

/-- Construct the inverse Hom germ on an actual finite constant chart containing the point. -/
def inverse
    (h : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F →ₗ[R]
      (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj G) :
    (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
      (ActualLinearSheafHom.obj Y R F G) := by
  let c := Sheaf.pointedConstantChart xbar.toSmallEtalePoint
    (fun M : ModuleCat.{u + 1} R ↦ Module.Finite R M) F
  letI : Module.Finite R c.model := c.property
  exact inverseGermOnChart R xbar F G c.U c.point c.model c.iso h

/-- Evaluation of the constructed inverse returns the given stalk homomorphism. -/
theorem map_inverse
    (h : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F →ₗ[R]
      (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj G) :
    map R xbar F G (inverse R xbar F G h) = h := by
  let c := Sheaf.pointedConstantChart xbar.toSmallEtalePoint
    (fun M : ModuleCat.{u + 1} R ↦ Module.Finite R M) F
  letI : Module.Finite R c.model := c.property
  exact map_inverseGermOnChart R xbar F G c.U c.point c.model c.iso h

/-- The constructed inverse returns the original local-Hom germ after evaluation. -/
theorem inverse_map
    (α : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
      (ActualLinearSheafHom.obj Y R F G)) :
    inverse R xbar F G (map R xbar F G α) = α := by
  let c := Sheaf.pointedConstantChart xbar.toSmallEtalePoint
    (fun M : ModuleCat.{u + 1} R ↦ Module.Finite R M) F
  letI : Module.Finite R c.model := c.property
  apply map_injective_onChart R xbar F G c.U c.point c.model c.iso
  exact map_inverse R xbar F G (map R xbar F G α)

include hR hF in
/-- Local finite presentation makes the specified Hom/stalk map bijective.
Finite local constancy is essential; no assertion is made for arbitrary F. -/
theorem map_bijective : Function.Bijective (map R xbar F G) :=
  ⟨Function.LeftInverse.injective (inverse_map R xbar F G),
    Function.RightInverse.surjective (map_inverse R xbar F G)⟩

def equiv : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
    (ActualLinearSheafHom.obj Y R F G) ≃ₗ[R]
    ((xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F →ₗ[R]
        (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj G) :=
  { map R xbar F G with
    invFun := inverse R xbar F G
    left_inv := inverse_map R xbar F G
    right_inv := map_inverse R xbar F G }

/-- The forward direction of the equivalence is the original germ-evaluation map. -/
@[simp]
theorem equiv_apply
    (α : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj
      (ActualLinearSheafHom.obj Y R F G)) :
    equiv R xbar F G α = map R xbar F G α := rfl

/-- The reverse direction is the actual finite-chart construction. -/
@[simp]
theorem equiv_symm_apply
    (h : (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj F →ₗ[R]
      (xbar.toSmallEtalePoint.sheafFiber (A := ModuleCat.{u + 1} R)).obj G) :
    (equiv R xbar F G).symm h = inverse R xbar F G h := rfl

end ActualLinearHomStalk
