module

public import ReasLib.CategoryTheory.Sites.Cofiltered.ColimitPullback

/-!
# Explicit sections on a cofiltered colimit site

For a sheaf on one stage of a cofiltered site diagram, this module gives an
explicit quotient model for sections on the colimit site.  A section is first
represented at a lower stage and then identified with another representative
when both lower to the same section.  The resulting quotient is functorial in
the colimit category and defines the auxiliary sheaf used in filtered-colimit
arguments. Its coefficient universe can be any common upper bound of the
index, object, and morphism universes, as in `ColimitPullback`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe uI uC vC w

noncomputable section

namespace CategoryTheory.CofilteredSiteDiagram.ColimitSection

variable (S : CofilteredSiteDiagram.{uI, uC, vC})

/-- The adjoint-transpose map which lowers a section of the pullback along
`a : j ⟶ i` further along `b : k ⟶ j`. -/
noncomputable def lowerMap {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {j k : S.I} (a : j ⟶ i) (b : k ⟶ j) :
    (ColimitPullback.stagePullback S a).obj F ⟶
      ((S.stageFunctor b).sheafPushforwardContinuous (Type (max uI uC vC w))
        (S.stageTopology j) (S.stageTopology k)).obj
        ((ColimitPullback.stagePullback S (b ≫ a)).obj F) :=
  (((S.stageFunctor b).sheafAdjunctionContinuous (Type (max uI uC vC w))
    (S.stageTopology j) (S.stageTopology k)).homEquiv _ _)
    ((S.stageSheafPullbackCompIso (Type (max uI uC vC w)) a b).hom.app F)

/-- The lowering map is characterized by the unit of the composite pullback.
The pushforward comparison uses the actual composition equality of transition functors. -/
theorem lowerMap_transpose {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {j k : S.I} (a : j ⟶ i) (b : k ⟶ j) :
    ((S.stageFunctor a).sheafAdjunctionContinuous (Type (max uI uC vC w))
      (S.stageTopology i) (S.stageTopology j)).homEquiv F _ (lowerMap S F a b) =
    ((S.stageFunctor (b ≫ a)).sheafAdjunctionContinuous (Type (max uI uC vC w))
      (S.stageTopology i) (S.stageTopology k)).unit.app F ≫
      (Functor.sheafPushforwardContinuousComp'
        (eqToIso (S.stageFunctor_comp_eq a b)).symm (Type (max uI uC vC w))
        (S.stageTopology i) (S.stageTopology j) (S.stageTopology k)).inv.app
          ((ColimitPullback.stagePullback S (b ≫ a)).obj F) :=
  ColimitPullback.homEquiv_leftAdjointCompIso_hom _ _ _ _ F

/-- The lowering map along an identity is the canonical pushforward unit
comparison, after transporting the composite base arrow. -/
theorem lowerMap_id (S : CofilteredSiteDiagram.{uI, uC, vC}) {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {j : S.I} (a : j ⟶ i) :
    lowerMap S F a (𝟙 j) ≫
      ((S.stageFunctor (𝟙 j)).sheafPushforwardContinuous (Type (max uI uC vC w))
        (S.stageTopology j) (S.stageTopology j)).map
        (eqToHom (congrArg (fun d : j ⟶ i => (ColimitPullback.stagePullback S d).obj F)
          (Category.id_comp a))) =
    (Functor.sheafPushforwardContinuousId' (eqToIso (S.stageFunctor_id_eq j))
      (Type (max uI uC vC w)) (S.stageTopology j)).inv.app
      ((ColimitPullback.stagePullback S a).obj F) :=
  ColimitPullback.pullbackTransition_id S F a (𝟙 j ≫ a) (Category.id_comp a) (S.stageFunctor_comp_eq a (𝟙 j))


/-- A concrete stage representative of a section over an object of the
cofiltered colimit category. -/
structure Representative {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    (V : S.ColimitCategory) where
  /-- The stage presenting the section. -/
  stage : S.I
  /-- The arrow from the presenting stage to the base stage of `F`. -/
  toBase : stage ⟶ i
  /-- The presenting object at that stage. -/
  obj : S.stage stage
  /-- The equality between the presented colimit object and `V`. -/
  eqToColimit : S.ιObj stage obj = V
  /-- The section of the pulled-back sheaf at the presenting object. -/
  value : ((ColimitPullback.stagePullback S toBase).obj F).obj.obj (op obj)

/-- The section obtained by lowering a representative along one index arrow. -/
noncomputable def Representative.lowerSection
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    (r : Representative S F V) {k : S.I} (b : k ⟶ r.stage) :
  ((ColimitPullback.stagePullback S (b ≫ r.toBase)).obj F).obj.obj
      (op ((S.stageFunctor b).obj r.obj)) :=
  ((lowerMap S F r.toBase b).1.app (op r.obj)) r.value

/-- Lower a representative along an arrow of the cofiltered indexing category. -/
noncomputable def Representative.lower
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    (r : Representative S F V) {k : S.I} (b : k ⟶ r.stage) : Representative S F V where
  stage := k
  toBase := b ≫ r.toBase
  obj := (S.stageFunctor b).obj r.obj
  eqToColimit := (S.ιObj_lower b r.obj).trans r.eqToColimit
  value := r.lowerSection b

/-- The section field of a lowered representative is its lowering map applied
to the original section. -/
theorem Representative.lower_section
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    (r : Representative S F V) {k : S.I} (b : k ⟶ r.stage) :
    (r.lower b).value = r.lowerSection b := rfl

/-- Lowering respects equality of representatives and the corresponding index arrows. -/
theorem Representative.lower_congr
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    {r₁ r₂ : Representative S F V} (h : r₁ = r₂) {k : S.I}
    {b₁ : k ⟶ r₁.stage} {b₂ : k ⟶ r₂.stage} (hb : HEq b₁ b₂) :
    r₁.lower b₁ = r₂.lower b₂ := by
  cases h
  cases eq_of_heq hb
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Identity lowering, including the transports of the base arrow, object, and section. -/
theorem Representative.lower_id
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    (r : Representative S F V) : r.lower (𝟙 r.stage) = r := by
  cases r with
  | mk j a W e s =>
    simp only [Representative.lower, Representative.mk.injEq, heq_eq_eq, true_and]
    refine ⟨Category.id_comp a, S.stageFunctor_obj_id W, ?_⟩
    have h := congrArg (fun f : (ColimitPullback.stagePullback S a).obj F ⟶
        ((S.stageFunctor (𝟙 j)).sheafPushforwardContinuous (Type (max uI uC vC w))
          (S.stageTopology j) (S.stageTopology j)).obj
          ((ColimitPullback.stagePullback S a).obj F) => (f.hom.app (op W)) s)
      (lowerMap_id S F a)
    have hL := ColimitPullback.sheaf_eqToHom_app_heq
      (congrArg (fun d : j ⟶ i => (ColimitPullback.stagePullback S d).obj F)
        (Category.id_comp a))
      (op ((S.stageFunctor (𝟙 j)).obj W))
      ((lowerMap S F a (𝟙 j)).hom.app (op W) s)
    have hR : HEq
        ((((Functor.sheafPushforwardContinuousId' (eqToIso (S.stageFunctor_id_eq j))
          (Type (max uI uC vC w)) (S.stageTopology j)).inv.app
            ((ColimitPullback.stagePullback S a).obj F)).hom.app (op W)) s) s := by
      have hR' :
          ((Functor.sheafPushforwardContinuousId' (eqToIso (S.stageFunctor_id_eq j))
            (Type (max uI uC vC w)) (S.stageTopology j)).inv.app
              ((ColimitPullback.stagePullback S a).obj F)).hom.app (op W) =
          ((ColimitPullback.stagePullback S a).obj F).obj.map
            (eqToHom (S.stageFunctor_obj_id W)).op := by
        simp [Functor.sheafPushforwardContinuousId', Functor.sheafPushforwardContinuousIso,
          Functor.sheafPushforwardContinuousNatTrans, Functor.sheafPushforwardContinuousId]
      rw [hR']
      exact ColimitPullback.presheaf_map_eqToHom_heq _ (S.stageFunctor_obj_id W) s
    exact hL.symm.trans ((heq_of_eq h).trans hR)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Successive lowerings agree with lowering along the composite, including all
transports of the presenting object and the section type. -/
theorem Representative.lower_comp
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    (r : Representative S F V) {k l : S.I} (b : k ⟶ r.stage) (c : l ⟶ k) :
    (r.lower b).lower c = r.lower (c ≫ b) := by
  cases r with
  | mk j a W e s =>
    simp only [Representative.lower, Representative.mk.injEq, heq_eq_eq, true_and]
    refine ⟨(Category.assoc c b a).symm, S.stageFunctor_obj_comp b c W, ?_⟩
    have h₀ := ColimitPullback.pullbackTransition_comp S F a b c
      ((c ≫ b) ≫ a) (c ≫ (b ≫ a)) (Category.assoc c b a).symm
      (S.stageFunctor_comp_eq a (c ≫ b)) (S.stageFunctor_comp_eq (b ≫ a) c)
    have h := congrArg (fun f : (ColimitPullback.stagePullback S a).obj F ⟶
        ((S.stageFunctor b).sheafPushforwardContinuous (Type (max uI uC vC w))
          (S.stageTopology j) (S.stageTopology k)).obj
          (((S.stageFunctor c).sheafPushforwardContinuous (Type (max uI uC vC w))
            (S.stageTopology k) (S.stageTopology l)).obj
            ((ColimitPullback.stagePullback S ((c ≫ b) ≫ a)).obj F)) =>
        (f.hom.app (op W)) s) h₀
    have hL := ColimitPullback.sheaf_eqToHom_app_heq
      (congrArg (fun d : l ⟶ i => (ColimitPullback.stagePullback S d).obj F)
        (Category.assoc c b a).symm)
      (op ((S.stageFunctor c).obj ((S.stageFunctor b).obj W)))
      ((lowerMap S F (b ≫ a) c).hom.app (op ((S.stageFunctor b).obj W))
        ((lowerMap S F a b).hom.app (op W) s))
    have hR' :
        ((Functor.sheafPushforwardContinuousComp'
          (eqToIso (S.stageFunctor_comp_eq b c)).symm (Type (max uI uC vC w))
          (S.stageTopology j) (S.stageTopology k) (S.stageTopology l)).inv.app
          ((ColimitPullback.stagePullback S ((c ≫ b) ≫ a)).obj F)).hom.app (op W) =
        ((ColimitPullback.stagePullback S ((c ≫ b) ≫ a)).obj F).obj.map
          (eqToHom (S.stageFunctor_obj_comp b c W)).op := by
      simp [Functor.sheafPushforwardContinuousComp', Functor.sheafPushforwardContinuousIso,
        Functor.sheafPushforwardContinuousNatTrans, Functor.sheafPushforwardContinuousComp]
    have hR := ColimitPullback.presheaf_map_eqToHom_heq
      ((ColimitPullback.stagePullback S ((c ≫ b) ≫ a)).obj F).obj
      (S.stageFunctor_obj_comp b c W) ((lowerMap S F a (c ≫ b)).hom.app (op W) s)
    rw [← hR'] at hR
    exact hL.symm.trans ((heq_of_eq h).trans hR)

/-- The section types agree after equalizing both the stage arrow and the
presenting stage object. -/
theorem sectionTypeCongr {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {k : S.I} {a a' : k ⟶ i} (ha : a = a') {W W' : S.stage k} (hW : W = W') :
    ((ColimitPullback.stagePullback S a).obj F).obj.obj (op W) =
      ((ColimitPullback.stagePullback S a').obj F).obj.obj (op W') := by
  cases ha
  cases hW
  rfl

/-- Equality after the explicit section-type transport is heterogeneous equality
of the original sections. This keeps both the base-arrow and object transports visible. -/
theorem sectionTypeCongr_apply_eq_iff {i : S.I}
    (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {k : S.I} {a a' : k ⟶ i} (ha : a = a') {W W' : S.stage k} (hW : W = W')
    (s : ((ColimitPullback.stagePullback S a).obj F).obj.obj (op W))
    (s' : ((ColimitPullback.stagePullback S a').obj F).obj.obj (op W')) :
    eqToHom (sectionTypeCongr S F ha hW) s = s' ↔ HEq s s' := by
  cases ha
  cases hW
  simp

/-- Two representatives are related when common lowerings have the same
base-stage arrow, object, and section. -/
def Representative.Rel
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    (r₁ r₂ : Representative S F V) : Prop :=
  ∃ (k : S.I) (b₁ : k ⟶ r₁.stage) (b₂ : k ⟶ r₂.stage)
    (hBase : b₁ ≫ r₁.toBase = b₂ ≫ r₂.toBase)
    (hObj : (S.stageFunctor b₁).obj r₁.obj = (S.stageFunctor b₂).obj r₂.obj),
    eqToHom (sectionTypeCongr S F hBase hObj) (r₁.lower b₁).value =
      (r₂.lower b₂).value

/-- The relation can equivalently be tested by equality of the whole lowered
representatives. Equality of proof fields introduces no additional condition. -/
theorem Representative.rel_iff_lower_eq
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    (r₁ r₂ : Representative S F V) :
    r₁.Rel r₂ ↔ ∃ (k : S.I) (b₁ : k ⟶ r₁.stage) (b₂ : k ⟶ r₂.stage),
      r₁.lower b₁ = r₂.lower b₂ := by
  constructor
  · rintro ⟨k, b₁, b₂, hBase, hObj, hs⟩
    refine ⟨k, b₁, b₂, ?_⟩
    simp only [Representative.lower, Representative.mk.injEq, heq_eq_eq, true_and]
    exact ⟨hBase, hObj, (sectionTypeCongr_apply_eq_iff S F hBase hObj _ _).mp hs⟩
  · rintro ⟨k, b₁, b₂, h⟩
    simp only [Representative.lower, Representative.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨hBase, hObj, hs⟩ := h
    exact ⟨k, b₁, b₂, hBase, hObj,
      (sectionTypeCongr_apply_eq_iff S F hBase hObj _ _).mpr hs⟩

/-- Common lowering relates every representative to itself. -/
theorem Representative.rel_refl
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    (r : Representative S F V) : r.Rel r :=
  ⟨r.stage, 𝟙 r.stage, 𝟙 r.stage, rfl, rfl, rfl⟩

/-- The common-lowering relation is symmetric. -/
theorem Representative.rel_symm
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    {r₁ r₂ : Representative S F V} (h : r₁.Rel r₂) : r₂.Rel r₁ := by
  obtain ⟨k, b₁, b₂, hBase, hObj, hs⟩ := h
  refine ⟨k, b₂, b₁, hBase.symm, hObj.symm, ?_⟩
  have transport_symm {A B : Type (max uI uC vC w)} (h : A = B)
      (a : A) (b : B) (hab : eqToHom h a = b) : eqToHom h.symm b = a := by
    cases h
    exact hab.symm
  exact transport_symm (sectionTypeCongr S F hBase hObj) _ _ hs

/-- The common-lowering relation is transitive. -/
theorem Representative.rel_trans
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    {r₁ r₂ r₃ : Representative S F V} (h₁₂ : r₁.Rel r₂) (h₂₃ : r₂.Rel r₃) :
    r₁.Rel r₃ := by
  obtain ⟨k₁, b₁, b₂, h₁₂⟩ := (rel_iff_lower_eq r₁ r₂).mp h₁₂
  obtain ⟨k₂, c₂, c₃, h₂₃⟩ := (rel_iff_lower_eq r₂ r₃).mp h₂₃
  obtain ⟨m, u, v, huv⟩ := S.exists_span b₂ c₂
  apply (rel_iff_lower_eq r₁ r₃).mpr
  refine ⟨m, u ≫ b₁, v ≫ c₃, ?_⟩
  calc
    r₁.lower (u ≫ b₁) = (r₁.lower b₁).lower u := (lower_comp r₁ b₁ u).symm
    _ = (r₂.lower b₂).lower u := lower_congr h₁₂ HEq.rfl
    _ = r₂.lower (u ≫ b₂) := lower_comp r₂ b₂ u
    _ = r₂.lower (v ≫ c₂) := congrArg (fun b => r₂.lower b) huv
    _ = (r₂.lower c₂).lower v := (lower_comp r₂ c₂ v).symm
    _ = (r₃.lower c₃).lower v := lower_congr h₂₃ HEq.rfl
    _ = r₃.lower (v ≫ c₃) := lower_comp r₃ c₃ v

/-- The setoid on representatives generated by equality after common
lowering. -/
def Representative.setoid {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    (V : S.ColimitCategory) : Setoid (Representative S F V) where
  r := Representative.Rel (S := S)
  iseqv := ⟨Representative.rel_refl, Representative.rel_symm, Representative.rel_trans⟩

/-- The quotient of stage section representatives by common lowering. -/
def Section {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) (V : S.ColimitCategory) :
    Type (max uI uC vC w) :=
  _root_.Quotient (Representative.setoid S F V)

/-- The class of one concrete section representative. -/
def Section.mk {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    (r : Representative S F V) : Section S F V :=
  _root_.Quotient.mk (Representative.setoid S F V) r

/-- Every quotient section has a representative. -/
theorem Section.mk_surjective
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    (s : Section S F V) : ∃ r : Representative S F V, Section.mk r = s :=
  _root_.Quotient.exists_rep s

/-- Equality of quotient classes is exactly the common-lowering relation. -/
theorem Section.mk_eq_mk
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    {r₁ r₂ : Representative S F V} :
    Section.mk r₁ = Section.mk r₂ ↔ r₁.Rel r₂ :=
  ⟨fun h => _root_.Quotient.exact h,
    fun h => @_root_.Quotient.sound _ (Representative.setoid S F V) _ _ h⟩

/-- A representative and each of its lowerings determine the same quotient
section. -/
theorem Representative.mk_lower_eq
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))} {V : S.ColimitCategory}
    (r : Representative S F V) {k : S.I} (b : k ⟶ r.stage) :
    Section.mk (r.lower b) = Section.mk r := by
  apply Section.mk_eq_mk.mpr
  exact (rel_iff_lower_eq (r.lower b) r).mpr ⟨k, 𝟙 k, b, lower_id (r.lower b)⟩

/-- Data which presents the action of a colimit-category morphism on a section
representative at one common lower stage. -/
structure RestrictionData {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {x y : S.ColimitCategory} (g : S.HomRep x y) (r : Representative S F y) where
  /-- The common lowering stage. -/
  stage : S.I
  /-- The lowering arrow for the morphism representative. -/
  toMorphism : stage ⟶ g.idx
  /-- The lowering arrow for the section representative. -/
  toRepresentative : stage ⟶ r.stage
  /-- The identification of the lowered target objects. -/
  glue : (S.stageFunctor toMorphism).obj g.tgt =
    (S.stageFunctor toRepresentative).obj r.obj

/-- A choice of restriction data, extracted directly from equality
of the two colimit-object presentations. -/
noncomputable def RestrictionData.some
    {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {x y : S.ColimitCategory} (g : S.HomRep x y) (r : Representative S F y) :
    RestrictionData S F g r :=
  let h : S.objRel ⟨g.idx, g.tgt⟩ ⟨r.stage, r.obj⟩ :=
    _root_.Quotient.exact (g.htgt.trans r.eqToColimit.symm)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec⟩

/-- The defining common-lowering equality of `RestrictionData.some`. -/
theorem RestrictionData.some_spec
    {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {x y : S.ColimitCategory} (g : S.HomRep x y) (r : Representative S F y) :
    (S.stageFunctor (RestrictionData.some S F g r).toMorphism).obj g.tgt =
      (S.stageFunctor (RestrictionData.some S F g r).toRepresentative).obj r.obj :=
  (RestrictionData.some S F g r).glue

/-- Restrict a representative along a concrete morphism representative using
chosen common-lowering data. -/
noncomputable def RestrictionData.restrict
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))}
    {x y : S.ColimitCategory} {g : S.HomRep x y} {r : Representative S F y}
    (d : RestrictionData S F g r) : Representative S F x where
  stage := d.stage
  toBase := d.toRepresentative ≫ r.toBase
  obj := (S.stageFunctor d.toMorphism).obj g.src
  eqToColimit := (S.ιObj_lower d.toMorphism g.src).trans g.hsrc
  value :=
    (((ColimitPullback.stagePullback S (d.toRepresentative ≫ r.toBase)).obj F).obj.map
      ((S.stageFunctor d.toMorphism).map g.hom ≫ eqToHom d.glue).op)
      ((r.lower d.toRepresentative).value)

/-- Restriction of representatives respects both morphism and section
common-lowering relations. -/
theorem RestrictionData.restrict_sound
    {S : CofilteredSiteDiagram.{uI, uC, vC}} {i : S.I}
    {F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))}
    {x y : S.ColimitCategory} {g₁ g₂ : S.HomRep x y}
    {r₁ r₂ : Representative S F y} (hg : S.homRel g₁ g₂) (hr : r₁.Rel r₂)
    (d₁ : RestrictionData S F g₁ r₁) (d₂ : RestrictionData S F g₂ r₂) :
    (d₁.restrict).Rel d₂.restrict := sorry

/-- Restrict a quotient section along a morphism of the colimit category. -/
noncomputable def restrict {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {x y : S.ColimitCategory} (f : x ⟶ y) (s : Section S F y) : Section S F x :=
  _root_.Quotient.lift₂
    (fun (g : S.HomRep x y) (r : Representative S F y) =>
      Section.mk ((RestrictionData.some S F g r).restrict))
    (fun _ _ _ _ hg hr => _root_.Quotient.sound
      (RestrictionData.restrict_sound hg hr
        (RestrictionData.some S F _ _) (RestrictionData.some S F _ _)))
    f s

/-- The quotient restriction map is computed by any choice of restriction
data on representative classes. -/
theorem restrict_mk_mk {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {x y : S.ColimitCategory} (g : S.HomRep x y) (r : Representative S F y)
    (d : RestrictionData S F g r) :
    restrict S F (_root_.Quotient.mk _ g : x ⟶ y) (Section.mk r) =
      Section.mk d.restrict :=
  _root_.Quotient.sound (RestrictionData.restrict_sound
    (S.homRel_refl g) (Representative.rel_refl r) (RestrictionData.some S F g r) d)

/-- Restriction along an identity morphism is the identity on quotient
sections. -/
theorem restrict_id {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {y : S.ColimitCategory} (s : Section S F y) :
    restrict S F (𝟙 y) s = s := sorry

/-- Restriction along a composite is the composite of quotient restrictions. -/
theorem restrict_comp {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {x y z : S.ColimitCategory} (f : x ⟶ y) (g : y ⟶ z) (s : Section S F z) :
    restrict S F (f ≫ g) s = restrict S F f (restrict S F g s) := sorry

/-- The identity law needed for the quotient-section presheaf. -/
theorem presheaf_map_id {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    (V : S.ColimitCategoryᵒᵖ) :
    TypeCat.ofHom (fun s : Section S F V.unop => restrict S F (𝟙 V).unop s) =
      𝟙 (Section S F V.unop) := by
  ext s
  exact restrict_id S F s

/-- The composition law needed for the quotient-section presheaf. -/
theorem presheaf_map_comp {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {V V' V'' : S.ColimitCategoryᵒᵖ} (f : V ⟶ V') (g : V' ⟶ V'') :
    TypeCat.ofHom (fun s : Section S F V.unop => restrict S F (f ≫ g).unop s) =
      TypeCat.ofHom (fun s => restrict S F f.unop s) ≫
        TypeCat.ofHom (fun s => restrict S F g.unop s) := by
  ext s
  exact restrict_comp S F g.unop f.unop s

/-- The presheaf on the colimit category represented by quotient sections. -/
noncomputable def presheaf {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) :
    S.ColimitCategoryᵒᵖ ⥤ Type (max uI uC vC w) where
  obj V := Section S F V.unop
  map := fun f => TypeCat.ofHom (restrict S F f.unop)
  map_id := presheaf_map_id S F
  map_comp := presheaf_map_comp S F

/-- The quotient-section presheaf satisfies the sheaf condition for the
colimit topology. -/
theorem presheaf_isSheaf {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) :
    Presieve.IsSheaf S.colimitTopology (presheaf S F) := sorry

/-- The auxiliary sheaf on the colimit site built from quotient sections. -/
noncomputable def sheaf {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) :
    Sheaf S.colimitTopology (Type (max uI uC vC w)) :=
  ⟨presheaf S F,
    (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).2 (presheaf_isSheaf S F)⟩

/-- The canonical map from a stage pullback to the pushforward of the
quotient-section sheaf along the corresponding colimit cocone functor. -/
noncomputable def stageMap {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {j : S.I} (a : j ⟶ i) :
    (ColimitPullback.stagePullback S a).obj F ⟶
      ((S.stageCoconeFunctor j).sheafPushforwardContinuous (Type (max uI uC vC w))
        (S.stageTopology j) S.colimitTopology).obj (sheaf S F) where
  hom :=
    { app := fun W => TypeCat.ofHom (fun s =>
        Section.mk
          ({ stage := j
             toBase := a
             obj := W.unop
             eqToColimit := rfl
             value := s } : Representative S F (S.ιObj j W.unop)))
      naturality := sorry }

/-- A stage-map component sends a section to its tautological representative
class. -/
theorem stageMap_app {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w)))
    {j : S.I} (a : j ⟶ i) (W : (S.stage j)ᵒᵖ)
    (s : ((ColimitPullback.stagePullback S a).obj F).obj.obj W) :
    ((stageMap S F a).hom.app W) s =
      Section.mk
        ({ stage := j
           toBase := a
           obj := W.unop
           eqToColimit := rfl
           value := s } : Representative S F (S.ιObj j W.unop)) := rfl

/-- The identity-stage map from a sheaf to the pushforward of its
quotient-section sheaf. -/
noncomputable def unit {i : S.I} (F : Sheaf (S.stageTopology i) (Type (max uI uC vC w))) :
    F ⟶ ((S.stageCoconeFunctor i).sheafPushforwardContinuous (Type (max uI uC vC w))
      (S.stageTopology i) S.colimitTopology).obj (sheaf S F) :=
  ((S.stageSheafPullbackIdIso (Type (max uI uC vC w)) i).inv.app F) ≫ stageMap S F (𝟙 i)

end CategoryTheory.CofilteredSiteDiagram.ColimitSection
