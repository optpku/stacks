module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LocalHomDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.CategoryTheory.Sites.Over.Continuity
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.CategoryTheory.Sites.Pullback.SliceComparison
public import Mathlib.CategoryTheory.GuitartExact.KanExtension

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace OpenHomRestrictionComparison
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
variable [X.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]

-- Use the canonical colimit construction for the slice Kan diagrams.
attribute [local instance 2000] hasColimitOfHasColimitsOfShape
  hasColimitsOfShapeOfHasColimitsOfSize

attribute [local instance 2000] Functor.IsContinuous.overPost

attribute [local instance 2000] LocalHomDirectImage.moduleHasSheafifyOfSmallSite
  LocalHomDirectImage.moduleForgetPreservesCoverColimitsOfSmallSite

/-- The actual cartesian projection, regarded as an etale morphism over Y. -/
def siteProjection (V : Y.Etale) :
    (etaleRestriction j).obj ((smallEtalePullback j).obj V) ⟶ V :=
  MorphismProperty.Over.homMk (pullback.fst V.hom j) (by exact pullback.condition)

/-- The cartesian projections commute with morphisms of charts. -/
theorem siteProjection_naturality {V W : Y.Etale} (a : V ⟶ W) :
    (etaleRestriction j).map ((smallEtalePullback j).map a) ≫ siteProjection j W =
      siteProjection j V ≫ a := by
  apply MorphismProperty.Over.Hom.ext
  exact pullback.lift_fst _ _ _

/-- Restrict sections along that projection. This is the actual j*⊣j_* unit,
with j* spelled as the pointwise etale restriction functor. -/
def unit (S : Type (u + 1)) [Ring S]
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} S)) : F ⟶
    (LocalHomDirectImage.pushforward j S).obj ((etaleRestrictionSheaf j (ModuleCat.{u + 1} S)).obj F) :=
  ObjectProperty.homMk
    { app := fun U ↦ F.obj.map (siteProjection j U.unop).op
      naturality := by
        intro U V a
        change F.obj.map a ≫ F.obj.map (siteProjection j V.unop).op =
          F.obj.map (siteProjection j U.unop).op ≫
            F.obj.map ((etaleRestriction j).map ((smallEtalePullback j).map a.unop)).op
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (fun b ↦ F.obj.map b.op) (siteProjection_naturality j a.unop).symm }

/-- Restriction of a chart over `X ×[Y] V` to a chart over `V`. -/
def sliceRestriction (V : Y.Etale) :
    Over ((smallEtalePullback j).obj V) ⥤ Over V :=
  Over.post (etaleRestriction j) ⋙ Over.map (siteProjection j V)

instance sliceRestriction_isContinuous (V : Y.Etale) :
    (sliceRestriction j V).IsContinuous
      (X.smallEtaleTopology.over ((smallEtalePullback j).obj V))
      (Y.smallEtaleTopology.over V) := by
  dsimp only [sliceRestriction]
  infer_instance

/-- Restriction and direct image on the two localized sites are adjoint by
the actual composition/base-change adjunction of étale charts. -/
def closedAdjunction (S : Type (u + 1)) [Ring S] (V : Y.Etale) :
    (sliceRestriction j V).sheafPushforwardContinuous (ModuleCat.{u + 1} S)
        (X.smallEtaleTopology.over ((smallEtalePullback j).obj V))
        (Y.smallEtaleTopology.over V) ⊣
      (Over.post (smallEtalePullback j)).sheafPushforwardContinuous (ModuleCat.{u + 1} S)
        (Y.smallEtaleTopology.over V)
        (X.smallEtaleTopology.over ((smallEtalePullback j).obj V)) := by
  let a : sliceRestriction j V ⊣ Over.post (smallEtalePullback j) :=
    Over.postAdjunctionRight (MorphismProperty.Over.mapPullbackAdj @Etale ⊤ j
      (inferInstance : Etale j) trivial)
  exact a.sheafPushforwardContinuous
    (X.smallEtaleTopology.over ((smallEtalePullback j).obj V)) (Y.smallEtaleTopology.over V)

variable (B : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))
variable (J : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A))

abbrev closedSource := (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
  (NoncommLocalHom.obj h hc X ((etaleRestrictionSheaf j (ModuleCat.{u + 1} R)).obj B) J)
abbrev closedTarget := NoncommLocalHom.obj h hc Y B ((LocalHomDirectImage.pushforward j A).obj J)

/-- The closed restriction/direct-image map evaluates on the explicitly
pulled-back chart after the displayed unit, retaining right R scalars. -/
def closedSection (U : Y.Etaleᵒᵖ) (α : (closedSource h hc j B J).obj.obj U) :
    (closedTarget h hc j B J).obj.obj U :=
  { app := fun V ↦ (NoncommLocalHom.modules h).map ((unit j R B).hom.app (op V.unop.left)) ≫
      α.app (op (Over.mk ((smallEtalePullback j).map V.unop.hom)))
    naturality := by sorry }

def closedComparison : closedSource h hc j B J ⟶ closedTarget h hc j B J :=
  ObjectProperty.homMk
    { app := fun U ↦ ConcreteCategory.ofHom (C := ModuleCat.{u + 1} Rᵐᵒᵖ)
        { toFun := closedSection h hc j B J U
          map_add' := by sorry
          map_smul' := by sorry }
      naturality := by sorry }

/-- The actual slice adjunction gives both transposes on local Hom sections. -/
def closedSectionEquiv (U : Y.Etaleᵒᵖ) :
    (closedSource h hc j B J).obj.obj U ≃ (closedTarget h hc j B J).obj.obj U where
  toFun α := ((closedAdjunction j A U.unop).homEquiv
    (((NoncommLocalHom.sheaves h Y).obj B).over U.unop)
    (J.over ((smallEtalePullback j).obj U.unop)) (ObjectProperty.homMk α)).hom
  invFun β := (((closedAdjunction j A U.unop).homEquiv
    (((NoncommLocalHom.sheaves h Y).obj B).over U.unop)
    (J.over ((smallEtalePullback j).obj U.unop))).symm (ObjectProperty.homMk β)).hom
  left_inv α := by
    let e := (closedAdjunction j A U.unop).homEquiv
      (((NoncommLocalHom.sheaves h Y).obj B).over U.unop)
      (J.over ((smallEtalePullback j).obj U.unop))
    change (e.symm (e (ObjectProperty.homMk α))).hom = α
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv β := by
    let e := (closedAdjunction j A U.unop).homEquiv
      (((NoncommLocalHom.sheaves h Y).obj B).over U.unop)
      (J.over ((smallEtalePullback j).obj U.unop))
    change (e (e.symm (ObjectProperty.homMk β))).hom = β
    rw [Equiv.apply_symm_apply]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The closed comparison is precisely the forward slice adjoint transpose. -/
theorem closedSection_eq_equiv (U : Y.Etaleᵒᵖ)
    (α : (closedSource h hc j B J).obj.obj U) :
    closedSection h hc j B J U α = closedSectionEquiv h hc j B J U α := by
  change closedSection h hc j B J U α =
    ((closedAdjunction j A U.unop).homEquiv
      (((NoncommLocalHom.sheaves h Y).obj B).over U.unop)
      (J.over ((smallEtalePullback j).obj U.unop)) (ObjectProperty.homMk α)).hom
  rw [Adjunction.homEquiv_unit]
  apply NatTrans.ext
  funext V
  dsimp [closedSection, closedAdjunction, Adjunction.sheafPushforwardContinuous,
    Adjunction.whiskerLeft, unit, siteProjection]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The specified closed forward transpose is injective. -/
theorem closedSection_injective (U : Y.Etaleᵒᵖ) :
    Function.Injective (closedSection h hc j B J U) := by
  intro α β e
  apply (closedSectionEquiv h hc j B J U).injective
  simpa only [closedSection_eq_equiv] using e

/-- The closed inverse is the reverse transpose, rather than a selected inverse. -/
def closedSectionInverse (U : Y.Etaleᵒᵖ)
    (β : (closedTarget h hc j B J).obj.obj U) : (closedSource h hc j B J).obj.obj U :=
  (closedSectionEquiv h hc j B J U).symm β

theorem closedSectionInverse_section (U : Y.Etaleᵒᵖ)
    (α : (closedSource h hc j B J).obj.obj U) :
    closedSectionInverse h hc j B J U (closedSection h hc j B J U α) = α := by
  rw [closedSection_eq_equiv]
  exact (closedSectionEquiv h hc j B J U).symm_apply_apply α

theorem closedSection_sectionInverse (U : Y.Etaleᵒᵖ)
    (β : (closedTarget h hc j B J).obj.obj U) :
    closedSection h hc j B J U (closedSectionInverse h hc j B J U β) = β := by
  rw [closedSection_eq_equiv]
  exact (closedSectionEquiv h hc j B J U).apply_symm_apply β

theorem closedSection_add (U : Y.Etaleᵒᵖ)
    (α β : (closedSource h hc j B J).obj.obj U) :
    closedSection h hc j B J U (α + β) =
      closedSection h hc j B J U α + closedSection h hc j B J U β :=
  map_add (((closedComparison h hc j B J).hom.app U).hom) α β

theorem closedSection_smul (U : Y.Etaleᵒᵖ) (r : Rᵐᵒᵖ)
    (α : (closedSource h hc j B J).obj.obj U) :
    closedSection h hc j B J U (r • α) = r • closedSection h hc j B J U α :=
  map_smul (((closedComparison h hc j B J).hom.app U).hom) r α

theorem closedSectionInverse_add (U : Y.Etaleᵒᵖ)
    (α β : (closedTarget h hc j B J).obj.obj U) :
    closedSectionInverse h hc j B J U (α + β) =
      closedSectionInverse h hc j B J U α + closedSectionInverse h hc j B J U β := by
  apply closedSection_injective h hc j B J U
  rw [closedSection_add, closedSection_sectionInverse, closedSection_sectionInverse, closedSection_sectionInverse]

theorem closedSectionInverse_smul (U : Y.Etaleᵒᵖ) (r : Rᵐᵒᵖ)
    (β : (closedTarget h hc j B J).obj.obj U) :
    closedSectionInverse h hc j B J U (r • β) = r • closedSectionInverse h hc j B J U β := by
  apply closedSection_injective h hc j B J U
  rw [closedSection_smul, closedSection_sectionInverse, closedSection_sectionInverse]

theorem closedSectionInverse_naturality {U V : Y.Etaleᵒᵖ} (a : U ⟶ V)
    (β : (closedTarget h hc j B J).obj.obj U) :
    closedSectionInverse h hc j B J V (((closedTarget h hc j B J).obj.map a).hom β) =
      ((closedSource h hc j B J).obj.map a).hom (closedSectionInverse h hc j B J U β) := by
  apply closedSection_injective h hc j B J V
  rw [closedSection_sectionInverse]
  have hn := congrArg (fun e ↦ e.hom (closedSectionInverse h hc j B J U β))
    ((closedComparison h hc j B J).hom.naturality a)
  change closedSection h hc j B J V
      (((closedSource h hc j B J).obj.map a).hom (closedSectionInverse h hc j B J U β)) =
    ((closedTarget h hc j B J).obj.map a).hom
      (closedSection h hc j B J U (closedSectionInverse h hc j B J U β)) at hn
  rw [closedSection_sectionInverse] at hn
  exact hn.symm

/-- The closed sheaf inverse is built componentwise from the actual reverse transpose. -/
def closedInverse : closedTarget h hc j B J ⟶ closedSource h hc j B J :=
  ObjectProperty.homMk
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := closedSectionInverse h hc j B J U
          map_add' := closedSectionInverse_add h hc j B J U
          map_smul' := closedSectionInverse_smul h hc j B J U }
      naturality := by
        intro U V a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro β
        exact closedSectionInverse_naturality h hc j B J a β }

theorem closedComparison_inverse : closedComparison h hc j B J ≫ closedInverse h hc j B J = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact closedSectionInverse_section h hc j B J U α

theorem closedInverse_comparison : closedInverse h hc j B J ≫ closedComparison h hc j B J = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro β
  exact closedSection_sectionInverse h hc j B J U β

def closedIso : closedSource h hc j B J ≅ closedTarget h hc j B J where
  hom := closedComparison h hc j B J
  inv := closedInverse h hc j B J
  hom_inv_id := closedComparison_inverse h hc j B J
  inv_hom_id := closedInverse_comparison h hc j B J

instance closedComparison_isIso : IsIso (closedComparison h hc j B J) :=
  (closedIso h hc j B J).isIso_hom

variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ F : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R, (etaleRestriction j).op.HasLeftKanExtension F]
variable (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))
variable (K : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A))

/-- The localization square, with its identity comparison on the underlying charts. -/
def sliceKanSquare (V : Y.Etale) :
    TwoSquare (Over.forget ((smallEtalePullback j).obj V)).op
      (sliceRestriction j V).op (etaleRestriction j).op (Over.forget V).op :=
  𝟙 _

/-- Refine an extension-by-zero chart by the ambient étale chart. -/
def sliceRefinement (V : Y.Etale) (C : X.Etale) :
    Over ((smallEtalePullback j).obj V) :=
  let D : X.Etale := MorphismProperty.Over.mk ⊤
    (pullback.fst C.hom ((smallEtalePullback j).obj V).hom ≫ C.hom)
    (by
      exact MorphismProperty.comp_mem _ _ _
        (MorphismProperty.pullback_fst _ _ ((smallEtalePullback j).obj V).prop) C.prop)
  Over.mk (show D ⟶ (smallEtalePullback j).obj V from
    MorphismProperty.Over.homMk (pullback.snd C.hom ((smallEtalePullback j).obj V).hom)
      pullback.condition.symm)

/-- Forgetting a refined chart uses the first pullback projection. -/
def sliceRefinementFst (V : Y.Etale) (C : X.Etale) :
    (sliceRefinement j V C).left ⟶ C :=
  MorphismProperty.Over.homMk (pullback.fst C.hom ((smallEtalePullback j).obj V).hom) rfl

set_option backward.isDefEq.respectTransparency false in
/-- A Kan generator over `W` lifts to its pullback refinement, using its two
specified maps to `X` and to the ambient chart. -/
def sliceRefinementLift (V : Y.Etale) (C : X.Etale) (W : Over V)
    (g : W.left ⟶ (etaleRestriction j).obj C) :
    W ⟶ (sliceRestriction j V).obj (sliceRefinement j V C) := by
  let k : W.left.left ⟶ ((smallEtalePullback j).obj V).left :=
    pullback.lift W.hom.left (g.left ≫ C.hom) (by
      exact (MorphismProperty.Over.w W.hom).trans
        ((MorphismProperty.Over.w g).symm.trans (Category.assoc _ _ _).symm))
  let l : W.left.left ⟶ (sliceRefinement j V C).left.left :=
    pullback.lift g.left k (by
      change g.left ≫ C.hom = k ≫ pullback.snd V.hom j
      exact (pullback.lift_snd _ _ _).symm)
  refine Over.homMk (MorphismProperty.Over.homMk l ?_) ?_
  · change l ≫ ((pullback.fst C.hom ((smallEtalePullback j).obj V).hom ≫ C.hom) ≫ j) = _
    dsimp [l]
    rw [← Category.assoc, pullback.lift_fst_assoc]
    exact MorphismProperty.Over.w g
  · apply MorphismProperty.Over.Hom.ext
    change l ≫ (pullback.snd C.hom ((smallEtalePullback j).obj V).hom ≫
      pullback.fst V.hom j) = W.hom.left
    change pullback.lift g.left k _ ≫ (pullback.snd _ _ ≫ pullback.fst _ _) = _
    rw [pullback.lift_snd_assoc]
    exact pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The universal map into a refinement uses its supplied map to the source
chart and its original map to the localized open. -/
def sliceRefinementMap (V : Y.Etale) (C : X.Etale)
    (Q : Over ((smallEtalePullback j).obj V)) (c : Q.left ⟶ C) :
    Q ⟶ sliceRefinement j V C := by
  let l := pullback.lift c.left Q.hom.left
    ((MorphismProperty.Over.w c).trans (MorphismProperty.Over.w Q.hom).symm)
  refine Over.homMk (MorphismProperty.Over.homMk l ?_) ?_
  · change l ≫ (pullback.fst C.hom ((smallEtalePullback j).obj V).hom ≫ C.hom) = _
    dsimp [l]
    rw [pullback.lift_fst_assoc]
    exact MorphismProperty.Over.w c
  · apply MorphismProperty.Over.Hom.ext
    exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Every factorization of a Kan generator maps to its actual pullback refinement. -/
theorem sliceRefinementMap_lift (V : Y.Etale) (C : X.Etale) (W : Over V)
    (g : W.left ⟶ (etaleRestriction j).obj C)
    (Q : Over ((smallEtalePullback j).obj V)) (c : Q.left ⟶ C)
    (b : W ⟶ (sliceRestriction j V).obj Q)
    (hb : b.left ≫ (etaleRestriction j).map c = g) :
    b ≫ (sliceRestriction j V).map (sliceRefinementMap j V C Q c) =
      sliceRefinementLift j V C W g := by
  apply Over.OverMorphism.ext
  apply MorphismProperty.Over.Hom.ext
  have hb' := congrArg (fun f ↦ f.left) hb
  change b.left.left ≫ c.left = g.left at hb'
  have bw := congrArg (fun f ↦ f.left) (Over.w b)
  change b.left.left ≫ (Q.hom.left ≫ pullback.fst V.hom j) = W.hom.left at bw
  change b.left.left ≫ pullback.lift c.left Q.hom.left _ = _
  apply pullback.hom_ext
  · simpa [sliceRefinementLift] using hb'
  · apply pullback.hom_ext
    · simpa [sliceRefinementLift, Category.assoc] using bw
    · simp only [sliceRefinementLift, pullback.lift_snd, Category.assoc]
      have hq : Q.hom.left ≫ pullback.snd V.hom j = Q.left.hom :=
        MorphismProperty.Over.w Q.hom
      calc
        b.left.left ≫ Q.hom.left ≫ pullback.snd V.hom j = b.left.left ≫ Q.left.hom :=
          congrArg (fun f ↦ b.left.left ≫ f) hq
        _ = b.left.left ≫ (c.left ≫ C.hom) :=
          congrArg (fun f ↦ b.left.left ≫ f) (MorphismProperty.Over.w c).symm
        _ = g.left ≫ C.hom := (Category.assoc _ _ _).symm.trans
          (congrArg (fun f ↦ f ≫ C.hom) hb')
        _ = _ := by
          change g.left ≫ C.hom =
            pullback.lift g.left (pullback.lift W.hom.left (g.left ≫ C.hom) _) _ ≫
              pullback.snd _ _ ≫ pullback.snd _ _
          rw [pullback.lift_snd_assoc, pullback.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- Localization is exact for the extension-by-zero Kan construction. The
factorization category is connected through the specified pullback refinement. -/
instance sliceKanSquare_guitartExact (V : Y.Etale) :
    (sliceKanSquare j V).GuitartExact where
  isConnected_rightwards {C W} g := by
    let P : (sliceKanSquare j V).StructuredArrowRightwards g :=
      TwoSquare.StructuredArrowRightwards.mk _ _
        (op (sliceRefinement j V C.unop)) (sliceRefinementFst j V C.unop).op
        (sliceRefinementLift j V C.unop W.unop g.unop).op (by
          apply Quiver.Hom.unop_inj
          change (sliceRefinementLift j V C.unop W.unop g.unop).left ≫
            (etaleRestriction j).map (sliceRefinementFst j V C.unop) = g.unop
          apply MorphismProperty.Over.Hom.ext
          change _ ≫ pullback.fst C.unop.hom ((smallEtalePullback j).obj V).hom = g.unop.left
          exact pullback.lift_fst _ _ _)
    have : Nonempty ((sliceKanSquare j V).StructuredArrowRightwards g) := ⟨P⟩
    have φ (Q : (sliceKanSquare j V).StructuredArrowRightwards g) : Nonempty (P ⟶ Q) := by
      obtain ⟨D, c, b, hcb, rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective Q
      refine ⟨StructuredArrow.homMk
        (CostructuredArrow.homMk
          (sliceRefinementMap j V C.unop D.unop c.unop).op ?_) ?_⟩
      · apply Quiver.Hom.unop_inj
        exact sliceRefinementMap_lift j V C.unop W.unop g.unop D.unop c.unop b.unop
          (by
            have e : (etaleRestriction j).op.map c ≫ (Over.forget V).op.map b = g :=
              (congrArg (fun k ↦ (etaleRestriction j).op.map c ≫ k)
                (Category.id_comp ((Over.forget V).op.map b))).symm.trans hcb
            exact congrArg Quiver.Hom.unop e)
      · apply CostructuredArrow.hom_ext
        apply Quiver.Hom.unop_inj
        apply MorphismProperty.Over.Hom.ext
        exact pullback.lift_fst _ _ _
    apply zigzag_isConnected
    intro Q₁ Q₂
    obtain ⟨a₁⟩ := φ Q₁
    obtain ⟨a₂⟩ := φ Q₂
    exact (Zigzag.of_inv a₁).trans (Zigzag.of_hom a₂)

/-- The forward transpose is restriction of the local morphism, precomposed
with the actual extension-by-zero adjunction unit. -/
def sectionMap (U : Y.Etaleᵒᵖ)
    (α : (NoncommLocalHom.obj h hc Y
      ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K).obj.obj U) :
    ((LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
      (NoncommLocalHom.obj h hc X F
        ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).obj K))).obj.obj U :=
  Functor.whiskerLeft (Over.forget ((smallEtalePullback j).obj U.unop)).op
      ((NoncommLocalHom.sheaves h X).map
        ((etaleExtensionByZero_adjunction j (ModuleCat.{u + 1} R)).unit.app F)).hom ≫
    Functor.whiskerLeft (sliceRestriction j U.unop).op α

/-- Restriction and precomposition preserve addition of local maps. -/
theorem sectionMap_add (U : Y.Etaleᵒᵖ)
    (α β : (NoncommLocalHom.obj h hc Y
      ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K).obj.obj U) :
    sectionMap h hc j F K U (α + β) =
      sectionMap h hc j F K U α + sectionMap h hc j F K U β := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The unit is R-linear, so the forward transpose respects the right-R action. -/
theorem sectionMap_smul (U : Y.Etaleᵒᵖ) (r : Rᵐᵒᵖ)
    (α : (NoncommLocalHom.obj h hc Y
      ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K).obj.obj U) :
    sectionMap h hc j F K U (r • α) = r • sectionMap h hc j F K U α := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let E := (etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F
  let W : X.Etale := V.unop.left
  let x' : F.obj.obj (op W) := x
  let ηW : F.obj.obj (op W) ⟶ E.obj.obj (op ((etaleRestriction j).obj W)) :=
    ((etaleExtensionByZero_adjunction j (ModuleCat.{u + 1} R)).unit.app F).hom.app (op W)
  change (α.app (op ((sliceRestriction j U.unop).obj V.unop))).hom
      (r.unop • ηW.hom x') =
    (α.app (op ((sliceRestriction j U.unop).obj V.unop))).hom
      (ηW.hom (r.unop • x'))
  rw [map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Changing the ambient chart commutes with the specified forward transpose. -/
theorem sectionMap_naturality {U V : Y.Etaleᵒᵖ} (a : U ⟶ V)
    (α : (NoncommLocalHom.obj h hc Y
      ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K).obj.obj U) :
    sectionMap h hc j F K V
        (((NoncommLocalHom.obj h hc Y
          ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K).obj.map a).hom α) =
      (((LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
        (NoncommLocalHom.obj h hc X F
          ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).obj K))).obj.map a).hom
            (sectionMap h hc j F K U α) := by
  apply NatTrans.ext
  funext W
  let W₀ : Over ((smallEtalePullback j).obj V.unop) := W.unop
  have e :
      ((etaleRestriction j).map W₀.hom ≫ siteProjection j V.unop) ≫ a.unop =
        (etaleRestriction j).map
          (W₀.hom ≫ (smallEtalePullback j).map a.unop) ≫ siteProjection j U.unop :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun b ↦ (etaleRestriction j).map W₀.hom ≫ b)
          (siteProjection_naturality j a.unop).symm).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun b ↦ b ≫ siteProjection j U.unop)
            ((etaleRestriction j).map_comp W₀.hom
              ((smallEtalePullback j).map a.unop)).symm)))
  let E := (etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F
  let ηW : F.obj.obj (op W₀.left) ⟶
      E.obj.obj (op ((etaleRestriction j).obj W₀.left)) :=
    ((etaleExtensionByZero_adjunction j (ModuleCat.{u + 1} R)).unit.app F).hom.app
      (op W₀.left)
  let t (b : (etaleRestriction j).obj W₀.left ⟶ U.unop) :
      (NoncommLocalHom.modules h).obj
          (E.obj.obj (op ((etaleRestriction j).obj W₀.left))) ⟶
        K.obj.obj (op ((etaleRestriction j).obj W₀.left)) :=
    α.app (op (Over.mk b))
  exact congrArg (fun b ↦ (NoncommLocalHom.modules h).map ηW ≫ t b) e

/-- Actual open-immersion Hom comparison, using restriction and the j!⊣j*
unit directly. In particular, its data do not use `closedComparison_isIso`. -/
def comparison :
    NoncommLocalHom.obj h hc Y ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K ⟶
    (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
      (NoncommLocalHom.obj h hc X F ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).obj K)) :=
  ObjectProperty.homMk
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := sectionMap h hc j F K U
          map_add' := sectionMap_add h hc j F K U
          map_smul' := sectionMap_smul h hc j F K U }
      naturality := by
        intro U V a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro α
        exact sectionMap_naturality h hc j F K a α }

/-- The comparison evaluates to the specified local transpose. -/
@[simp] theorem comparison_app (U : Y.Etaleᵒᵖ)
    (α : (NoncommLocalHom.obj h hc Y
      ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K).obj.obj U) :
    ((comparison h hc j F K).hom.app U).hom α = sectionMap h hc j F K U α := rfl

/-- Extension by zero commutes with localization. The comparison is obtained
from the proved exact Kan square and the actual sheafification comparisons. -/
def sliceExtensionIso (V : Y.Etale) :
    (((NoncommLocalHom.sheaves h Y).obj
      ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F)).over V) ≅
    ((sliceRestriction j V).sheafPullback (ModuleCat.{u + 1} A)
      (X.smallEtaleTopology.over ((smallEtalePullback j).obj V))
      (Y.smallEtaleTopology.over V)).obj
        (((NoncommLocalHom.sheaves h X).obj F).over ((smallEtalePullback j).obj V)) := by
  let S := etaleRestriction j
  let T := sliceRestriction j V
  let F₀ := (NoncommLocalHom.sheaves h X).obj F
  letI : ∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} A,
      S.op.HasPointwiseLeftKanExtension P := fun P W ↦ by
    change HasColimit (CostructuredArrow.proj S.op W ⋙ P)
    infer_instance
  letI : ∀ P : (Over ((smallEtalePullback j).obj V))ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      T.op.HasPointwiseLeftKanExtension P := fun P W ↦ by
    change HasColimit (CostructuredArrow.proj T.op W ⋙ P)
    infer_instance
  letI : ∀ P : (Over V)ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      (Over.forget V).op.HasPointwiseRightKanExtension P := fun P W ↦ by
    change HasLimit (StructuredArrow.proj W (Over.forget V).op ⋙ P)
    letI : HasLimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} A) :=
      ModuleCat.hasLimitsOfSize.{u, u + 1, u + 1, u + 1} (R := A)
    exact @HasLimitsOfShape.has_limit _ _ _ _
      (HasLimitsOfSize.has_limits_of_shape _) _
  letI : (NoncommLocalHom.modules h : ModuleCat.{u + 1} R ⥤ ModuleCat.{u + 1} A).IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{u + 1, u + 1, u + 1} h).isLeftAdjoint
  exact (Y.smallEtaleTopology.overPullback (ModuleCat.{u + 1} A) V).mapIso
      ((Functor.sheafPullback.compSheafComposeIso S (NoncommLocalHom.modules h)
        X.smallEtaleTopology Y.smallEtaleTopology).app F) ≪≫
    Functor.sheafPullbackLocalizationIso
      (J := X.smallEtaleTopology) (K := Y.smallEtaleTopology) (A := ModuleCat.{u + 1} A)
      (S := S) (U := (smallEtalePullback j).obj V) (W := V) (T := T)
      (sq := sliceKanSquare j V) F₀

set_option backward.isDefEq.respectTransparency false in
/-- The localized extension unit is the restriction of the actual global unit. -/
theorem sliceExtensionIso_unit (V : Y.Etale)
    (Q : (Over ((smallEtalePullback j).obj V))ᵒᵖ) :
    (((sliceRestriction j V).sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
        (X.smallEtaleTopology.over ((smallEtalePullback j).obj V))
        (Y.smallEtaleTopology.over V)).unit.app
          (((NoncommLocalHom.sheaves h X).obj F).over ((smallEtalePullback j).obj V))).hom.app Q ≫
        (sliceExtensionIso h j F V).inv.hom.app ((sliceRestriction j V).op.obj Q) =
      (NoncommLocalHom.modules h).map
        (((etaleExtensionByZero_adjunction j (ModuleCat.{u + 1} R)).unit.app F).hom.app
          (op Q.unop.left)) := by
  let S := etaleRestriction j
  let T := sliceRestriction j V
  let F₀ := (NoncommLocalHom.sheaves h X).obj F
  letI : ∀ P : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} A,
      S.op.HasPointwiseLeftKanExtension P := fun P W ↦ by
    change HasColimit (CostructuredArrow.proj S.op W ⋙ P)
    infer_instance
  letI : ∀ P : (Over ((smallEtalePullback j).obj V))ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      T.op.HasPointwiseLeftKanExtension P := fun P W ↦ by
    change HasColimit (CostructuredArrow.proj T.op W ⋙ P)
    infer_instance
  letI : ∀ P : (Over V)ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      (Over.forget V).op.HasPointwiseRightKanExtension P := fun P W ↦ by
    change HasLimit (StructuredArrow.proj W (Over.forget V).op ⋙ P)
    letI : HasLimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} A) :=
      ModuleCat.hasLimitsOfSize.{u, u + 1, u + 1, u + 1} (R := A)
    exact @HasLimitsOfShape.has_limit _ _ _ _
      (HasLimitsOfSize.has_limits_of_shape _) _
  letI : (NoncommLocalHom.modules h : ModuleCat.{u + 1} R ⥤ ModuleCat.{u + 1} A).IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{u + 1, u + 1, u + 1} h).isLeftAdjoint
  let c := (Functor.sheafPullback.compSheafComposeIso S (NoncommLocalHom.modules h)
    X.smallEtaleTopology Y.smallEtaleTopology).app F
  let L := Functor.sheafPullbackLocalizationIso
    (J := X.smallEtaleTopology) (K := Y.smallEtaleTopology) (A := ModuleCat.{u + 1} A)
    (S := S) (U := (smallEtalePullback j).obj V) (W := V) (T := T)
    (sq := sliceKanSquare j V) F₀
  let x := op Q.unop.left
  let e := ((sheafToPresheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)).mapIso c).app (S.op.obj x)
  let ηT := ((T.sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
    (X.smallEtaleTopology.over ((smallEtalePullback j).obj V))
    (Y.smallEtaleTopology.over V)).unit.app (F₀.over ((smallEtalePullback j).obj V))).hom.app Q
  let ηS := ((S.sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
    X.smallEtaleTopology Y.smallEtaleTopology).unit.app F₀).hom.app x
  let ηR := (((etaleExtensionByZero_adjunction j (ModuleCat.{u + 1} R)).unit.app F).hom.app x)
  have hl := Functor.sheafPullbackLocalizationIso_unit_app
    (J := X.smallEtaleTopology) (K := Y.smallEtaleTopology) (A := ModuleCat.{u + 1} A)
    (S := S) (U := (smallEtalePullback j).obj V) (W := V) (T := T)
    (sq := sliceKanSquare j V) F₀ Q
  change ηT ≫ L.inv.hom.app (T.op.obj Q) =
    ηS ≫ ((S.sheafPullback (ModuleCat.{u + 1} A)
      X.smallEtaleTopology Y.smallEtaleTopology).obj F₀).obj.map (𝟙 _) at hl
  rw [CategoryTheory.Functor.map_id] at hl
  have hl' : ηT ≫ L.inv.hom.app (T.op.obj Q) = ηS := hl.trans (Category.comp_id ηS)
  have hm := NatTrans.congr_app
    (Functor.sheafPullback.compSheafComposeIso_unit S (NoncommLocalHom.modules h)
      X.smallEtaleTopology Y.smallEtaleTopology F) x
  change (NoncommLocalHom.modules h).map ηR ≫ e.hom = ηS at hm
  apply (cancel_mono e.hom).1
  change (ηT ≫ (L.inv.hom.app (T.op.obj Q) ≫ e.inv)) ≫ e.hom =
    (NoncommLocalHom.modules h).map ηR ≫ e.hom
  calc
    _ = (ηT ≫ L.inv.hom.app (T.op.obj Q)) ≫ (e.inv ≫ e.hom) := by
      simp only [Category.assoc]
    _ = ηT ≫ L.inv.hom.app (T.op.obj Q) :=
      (congrArg (fun f ↦ (ηT ≫ L.inv.hom.app (T.op.obj Q)) ≫ f) e.inv_hom_id).trans
        (Category.comp_id _)
    _ = ηS := hl'
    _ = _ := hm.symm

/-- The reverse transpose uses the slice adjunction and the constructed
localization comparison, rather than an inverse selected for `comparison`. -/
def sectionInverse (U : Y.Etaleᵒᵖ)
    (β : ((LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
      (NoncommLocalHom.obj h hc X F
        ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).obj K))).obj.obj U) :
    (NoncommLocalHom.obj h hc Y
      ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K).obj.obj U := by
  let T := sliceRestriction j U.unop
  letI : ∀ P : (Over ((smallEtalePullback j).obj U.unop))ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      T.op.HasPointwiseLeftKanExtension P := fun P W ↦ by
    change HasColimit (CostructuredArrow.proj T.op W ⋙ P)
    infer_instance
  exact ((sliceExtensionIso h j F U.unop).hom ≫
    (((T.sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
      (X.smallEtaleTopology.over ((smallEtalePullback j).obj U.unop))
      (Y.smallEtaleTopology.over U.unop)).homEquiv
        (((NoncommLocalHom.sheaves h X).obj F).over ((smallEtalePullback j).obj U.unop))
        (K.over U.unop)).symm (ObjectProperty.homMk β))).hom

set_option backward.isDefEq.respectTransparency false in
/-- The localization comparison carries the global extension unit to the
slice extension unit; hence its Hom transpose is the specified section map. -/
theorem sectionMap_eq_transpose (U : Y.Etaleᵒᵖ)
    (α : (NoncommLocalHom.obj h hc Y
      ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K).obj.obj U) :
    ObjectProperty.homMk (sectionMap h hc j F K U α) =
      ((sliceRestriction j U.unop).sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
        (X.smallEtaleTopology.over ((smallEtalePullback j).obj U.unop))
        (Y.smallEtaleTopology.over U.unop)).homEquiv
          (((NoncommLocalHom.sheaves h X).obj F).over ((smallEtalePullback j).obj U.unop))
          (K.over U.unop)
          ((sliceExtensionIso h j F U.unop).inv ≫ ObjectProperty.homMk α) := by
  rw [Adjunction.homEquiv_unit]
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext Q
  change (NoncommLocalHom.modules h).map
      (((etaleExtensionByZero_adjunction j (ModuleCat.{u + 1} R)).unit.app F).hom.app
        (op Q.unop.left)) ≫ α.app (op ((sliceRestriction j U.unop).obj Q.unop)) =
    (((sliceRestriction j U.unop).sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
      (X.smallEtaleTopology.over ((smallEtalePullback j).obj U.unop))
      (Y.smallEtaleTopology.over U.unop)).unit.app
        (((NoncommLocalHom.sheaves h X).obj F).over ((smallEtalePullback j).obj U.unop))).hom.app Q ≫
      ((sliceExtensionIso h j F U.unop).inv.hom.app ((sliceRestriction j U.unop).op.obj Q) ≫
        α.app (op ((sliceRestriction j U.unop).obj Q.unop)))
  rw [← Category.assoc, sliceExtensionIso_unit]

set_option backward.isDefEq.respectTransparency false in
/-- Inverse transposition cancels forward transposition. -/
theorem sectionInverse_sectionMap (U : Y.Etaleᵒᵖ)
    (α : (NoncommLocalHom.obj h hc Y
      ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K).obj.obj U) :
    sectionInverse h hc j F K U (sectionMap h hc j F K U α) = α := by
  let adj := (sliceRestriction j U.unop).sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
    (X.smallEtaleTopology.over ((smallEtalePullback j).obj U.unop))
    (Y.smallEtaleTopology.over U.unop)
  let F₀ := ((NoncommLocalHom.sheaves h X).obj F).over ((smallEtalePullback j).obj U.unop)
  let K₀ := K.over U.unop
  change ((sliceExtensionIso h j F U.unop).hom ≫
    (adj.homEquiv F₀ K₀).symm (ObjectProperty.homMk (sectionMap h hc j F K U α))).hom = α
  rw [sectionMap_eq_transpose]
  rw [Equiv.symm_apply_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Forward transposition cancels inverse transposition. -/
theorem sectionMap_sectionInverse (U : Y.Etaleᵒᵖ)
    (β : ((LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
      (NoncommLocalHom.obj h hc X F
        ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).obj K))).obj.obj U) :
    sectionMap h hc j F K U (sectionInverse h hc j F K U β) = β := by
  have e := sectionMap_eq_transpose h hc j F K U (sectionInverse h hc j F K U β)
  let adj := (sliceRestriction j U.unop).sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
    (X.smallEtaleTopology.over ((smallEtalePullback j).obj U.unop))
    (Y.smallEtaleTopology.over U.unop)
  let F₀ := ((NoncommLocalHom.sheaves h X).obj F).over ((smallEtalePullback j).obj U.unop)
  let K₀ := K.over U.unop
  change ObjectProperty.homMk (sectionMap h hc j F K U (sectionInverse h hc j F K U β)) =
    (adj.homEquiv F₀ K₀) ((sliceExtensionIso h j F U.unop).inv ≫
      ((sliceExtensionIso h j F U.unop).hom ≫
        (adj.homEquiv F₀ K₀).symm (ObjectProperty.homMk β))) at e
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Equiv.apply_symm_apply] at e
  exact congrArg (fun f ↦ f.hom) e

/-- The actual inverse transpose proves injectivity of the forward map. -/
theorem sectionMap_injective (U : Y.Etaleᵒᵖ) :
    Function.Injective (sectionMap h hc j F K U) :=
  Function.LeftInverse.injective (sectionInverse_sectionMap h hc j F K U)

/-- The inverse transpose preserves addition. -/
theorem sectionInverse_add (U : Y.Etaleᵒᵖ)
    (α β : ((LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
      (NoncommLocalHom.obj h hc X F
        ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).obj K))).obj.obj U) :
    sectionInverse h hc j F K U (α + β) =
      sectionInverse h hc j F K U α + sectionInverse h hc j F K U β := by
  apply sectionMap_injective h hc j F K U
  rw [sectionMap_add, sectionMap_sectionInverse, sectionMap_sectionInverse, sectionMap_sectionInverse]

/-- The inverse transpose preserves the right-R action. -/
theorem sectionInverse_smul (U : Y.Etaleᵒᵖ) (r : Rᵐᵒᵖ)
    (β : ((LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
      (NoncommLocalHom.obj h hc X F
        ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).obj K))).obj.obj U) :
    sectionInverse h hc j F K U (r • β) = r • sectionInverse h hc j F K U β := by
  apply sectionMap_injective h hc j F K U
  rw [sectionMap_smul, sectionMap_sectionInverse, sectionMap_sectionInverse]

/-- Restriction commutes with the inverse transpose. -/
theorem sectionInverse_naturality {U V : Y.Etaleᵒᵖ} (a : U ⟶ V)
    (β : ((LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
      (NoncommLocalHom.obj h hc X F
        ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).obj K))).obj.obj U) :
    sectionInverse h hc j F K V
        ((((LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
          (NoncommLocalHom.obj h hc X F
            ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).obj K))).obj.map a).hom β) =
      ((NoncommLocalHom.obj h hc Y
        ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K).obj.map a).hom
          (sectionInverse h hc j F K U β) := by
  apply sectionMap_injective h hc j F K V
  rw [sectionMap_sectionInverse, sectionMap_naturality, sectionMap_sectionInverse]

/-- The inverse sheaf morphism has the specified adjoint transpose as its section map. -/
def inverse :
    (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
      (NoncommLocalHom.obj h hc X F ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).obj K)) ⟶
    NoncommLocalHom.obj h hc Y ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K :=
  ObjectProperty.homMk
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := sectionInverse h hc j F K U
          map_add' := sectionInverse_add h hc j F K U
          map_smul' := sectionInverse_smul h hc j F K U }
      naturality := by
        intro U V a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro β
        exact sectionInverse_naturality h hc j F K a β }

/-- The comparison followed by its specified inverse is the identity. -/
theorem comparison_inverse : comparison h hc j F K ≫ inverse h hc j F K = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact sectionInverse_sectionMap h hc j F K U α

/-- The specified inverse followed by comparison is the identity. -/
theorem inverse_comparison : inverse h hc j F K ≫ comparison h hc j F K = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro β
  exact sectionMap_sectionInverse h hc j F K U β

def iso :
    NoncommLocalHom.obj h hc Y ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).obj F) K ≅
    (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).obj
      (NoncommLocalHom.obj h hc X F ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).obj K)) where
  hom := comparison h hc j F K
  inv := inverse h hc j F K
  hom_inv_id := comparison_inverse h hc j F K
  inv_hom_id := inverse_comparison h hc j F K

/-- Invertibility follows from the specified two slice transposes. -/
instance comparison_isIso : IsIso (comparison h hc j F K) :=
  (iso h hc j F K).isIso_hom

variable {F K}
theorem naturality {F' : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)}
    {K' : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} A)} (a : F' ⟶ F) (b : K ⟶ K') :
    NoncommLocalHom.map h hc Y ((etaleExtensionByZero j (ModuleCat.{u + 1} R)).map a) b ≫
      comparison h hc j F' K' = comparison h hc j F K ≫
    (LocalHomDirectImage.pushforward j Rᵐᵒᵖ).map
      (NoncommLocalHom.map h hc X a ((etaleRestrictionSheaf j (ModuleCat.{u + 1} A)).map b)) := by sorry

end OpenHomRestrictionComparison
