module

public import ReasLib.Topology.Category.LCCat.SmallToSlice.Abelian
public import ReasLib.Topology.Category.LCCat.Covering
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Situation
public import ReasLib.Topology.Sheaf.BaseChange.Proper
import Mathlib.Tactic.CrossRefAttribute

/-!
# The concrete `LCCat` topology-comparison situation

This leaf owns the source-facing coefficient family for the comparison
`zarTopology ≤ qcTopology` on `LCCat`.  The primitive coefficient object is the essential image of
the canonical small-to-slice inverse image; the Situation structure is a derived package of the
five closure conditions.  No Chapter 21 declaration is imported here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open TopologicalSpace Opposite

noncomputable section

universe u

namespace LCCat.SmallToSlice

variable (X : LCCat.{u})

section ToposSquares

variable {X Y : LCCat.{u}}

/-- Lemma 21.31.8 (0D92): the inverse images from the small open sites to the Zariski
slice sites commute with pullback along `f`. -/
@[stacks 0D92 "small/Zariski inverse-image square"]
noncomputable def zarPullbackIso (f : X ⟶ Y) :
    TopCat.Sheaf.pullback (Type u) f.hom ⋙ typePullback X ≅
      typePullback Y ⋙ zarTopology.overMapPullback (Type u) f :=
  -- Local instance (search instability): use the named bridge `Functor.isContinuous_comp`
  -- with the small open topology on X as intermediate topology; it is a lemma, not a
  -- global instance, since composition search would have to infer that topology.
  letI : Functor.IsContinuous (Opens.map f.hom ⋙ opensOver X)
      (Opens.grothendieckTopology Y.obj) (zarTopology.over X) :=
    Functor.isContinuous_comp (Opens.map f.hom) (opensOver X)
      (Opens.grothendieckTopology Y.obj) (Opens.grothendieckTopology X.obj)
      (zarTopology.over X)
  -- Local instance (search instability): the same named composition bridge now uses
  -- `zarTopology.over Y` as intermediate topology for the other side of the square.
  letI : Functor.IsContinuous (opensOver Y ⋙ Over.pullback f)
      (Opens.grothendieckTopology Y.obj) (zarTopology.over X) :=
    Functor.isContinuous_comp (opensOver Y) (Over.pullback f)
      (Opens.grothendieckTopology Y.obj) (zarTopology.over Y) (zarTopology.over X)
  Adjunction.leftAdjointUniq
    ((Adjunction.comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f.hom)
      (typeAdjunction X)).ofNatIsoRight
      (Functor.sheafPushforwardContinuousComp'
        (F := Opens.map f.hom) (G := opensOver X)
        (FG := opensOver Y ⋙ Over.pullback f) (opensOver_compIso f).symm
        (Type u) (Opens.grothendieckTopology Y.obj)
        (Opens.grothendieckTopology X.obj) (zarTopology.over X) ≪≫
      (Functor.sheafPushforwardContinuousComp'
        (F := opensOver Y) (G := Over.pullback f)
        (FG := opensOver Y ⋙ Over.pullback f) (Iso.refl _)
        (Type u) (Opens.grothendieckTopology Y.obj)
        (zarTopology.over Y) (zarTopology.over X)).symm))
    (Adjunction.comp
      (typeAdjunction Y)
      (zarTopology.overMapPushforwardAdjunction (Type u) f))

/-- The standard plus construction on the small open site also sheafifies abelian groups
in the universe used by the LC slice. Cover indexing here is small enough. -/
instance smallOpen_hasSheafify_large (Z : LCCat.{u}) :
    HasSheafify (Opens.grothendieckTopology Z.obj) AddCommGrpCat.{u + 1} :=
  @CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    _ _ (Opens.grothendieckTopology Z.obj) AddCommGrpCat.{u + 1} inferInstance
    (fun _ _ _ => inferInstance) (fun _ => inferInstance)
    _ _ inferInstance inferInstance
    (fun U => @Limits.PreservesFilteredColimitsOfSize.preserves_filtered_colimits _ _ _ _
      (CategoryTheory.forget AddCommGrpCat.{u + 1})
      (Limits.preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1}
        (CategoryTheory.forget AddCommGrpCat.{u + 1}))
      ((Opens.grothendieckTopology Z.obj).Cover U)ᵒᵖ inferInstance
      (@isFiltered_op_of_isCofiltered _ _
        (@isCofiltered_of_semilatticeInf_nonempty _ inferInstance ⟨⊤⟩)))
    inferInstance (fun _ => inferInstance) inferInstance inferInstance (fun _ => inferInstance)

/-- The abelian inverse-image square on the canonical small and Zariski slice sites.
The coefficient universe `u + 1` admits the standard sheafification instances. -/
noncomputable def zarAbPullbackIso (f : X ⟶ Y) :
    smallPullback f ⋙ abPullback X ≅
      abPullback Y ⋙ zarTopology.overMapPullback AddCommGrpCat.{u + 1} f :=
  -- Local instance (search instability): use the named bridge `Functor.isContinuous_comp`
  -- with the small open topology on X as intermediate topology; it is a lemma, not a
  -- global instance, since composition search would have to infer that topology.
  letI : Functor.IsContinuous (Opens.map f.hom ⋙ opensOver X)
      (Opens.grothendieckTopology Y.obj) (zarTopology.over X) :=
    Functor.isContinuous_comp (Opens.map f.hom) (opensOver X)
      (Opens.grothendieckTopology Y.obj) (Opens.grothendieckTopology X.obj)
      (zarTopology.over X)
  -- Local instance (search instability): the same named composition bridge now uses
  -- `zarTopology.over Y` as intermediate topology for the other side of the square.
  letI : Functor.IsContinuous (opensOver Y ⋙ Over.pullback f)
      (Opens.grothendieckTopology Y.obj) (zarTopology.over X) :=
    Functor.isContinuous_comp (opensOver Y) (Over.pullback f)
      (Opens.grothendieckTopology Y.obj) (zarTopology.over Y) (zarTopology.over X)
  Adjunction.leftAdjointUniq
    ((Adjunction.comp
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
        (Opens.map f.hom) AddCommGrpCat.{u + 1}
        (Opens.grothendieckTopology Y.obj) (Opens.grothendieckTopology X.obj))
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (opensOver X) AddCommGrpCat.{u + 1}
        (Opens.grothendieckTopology X.obj) (zarTopology.over X))).ofNatIsoRight
      (Functor.sheafPushforwardContinuousComp'
        (F := Opens.map f.hom) (G := opensOver X)
        (FG := opensOver Y ⋙ Over.pullback f) (opensOver_compIso f).symm
        AddCommGrpCat.{u + 1} (Opens.grothendieckTopology Y.obj)
        (Opens.grothendieckTopology X.obj) (zarTopology.over X) ≪≫
      (Functor.sheafPushforwardContinuousComp'
        (F := opensOver Y) (G := Over.pullback f)
        (FG := opensOver Y ⋙ Over.pullback f) (Iso.refl _)
        AddCommGrpCat.{u + 1} (Opens.grothendieckTopology Y.obj)
        (zarTopology.over Y) (zarTopology.over X)).symm))
    (Adjunction.comp
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (opensOver Y) AddCommGrpCat.{u + 1}
        (Opens.grothendieckTopology Y.obj) (zarTopology.over Y))
      (zarTopology.overMapPushforwardAdjunction AddCommGrpCat.{u + 1} f))

/-- The composite `π_X⁻¹ ⋙ ε_X⁻¹` is canonically the inverse image induced directly by
`opensOver X` with the qc topology. -/
@[stacks 0D92 "small-to-qc comparison"]
noncomputable def qcTypePullbackComparisonIso (X : LCCat.{u})
    [HasWeakSheafify (qcTopology.over X) (Type u)] :
    typePullback X ⋙ comparisonTopologyPullback (Type u) zar_le_qc X ≅
      qcTypePullback X :=
  -- Local instance (defeq pin): use the named bridge `comparisonOver_id_isContinuous`
  -- for `zar_le_qc`, matching the witness in `comparisonTopologyAdjunction` when
  -- elaborating `sheafPushforwardContinuousComp'` for these two slice topologies.
  letI : Functor.IsContinuous (𝟭 (Over X)) (zarTopology.over X) (qcTopology.over X) :=
    comparisonOver_id_isContinuous zar_le_qc X
  Adjunction.leftAdjointUniq
    ((Adjunction.comp
      (typeAdjunction X)
      (comparisonTopologyAdjunction (Type u) zar_le_qc X)).ofNatIsoRight
      (Functor.sheafPushforwardContinuousComp'
        (F := opensOver X) (G := 𝟭 (Over X)) (FG := opensOver X)
        (Functor.rightUnitor (opensOver X)) (Type u)
        (Opens.grothendieckTopology X.obj) (zarTopology.over X)
        (qcTopology.over X)))
    (qcTypeAdjunction X)

/-- Lemma 21.31.8 (0D92): the inverse images from the small topoi to the qc slice topoi
commute with pullback along `f`. -/
@[stacks 0D92 "small/qc inverse-image square"]
noncomputable def qcPullbackIso (f : X ⟶ Y) :
    TopCat.Sheaf.pullback (Type u) f.hom ⋙ qcTypePullback X ≅
      qcTypePullback Y ⋙ qcTopology.overMapPullback (Type u) f :=
  -- Construct the qc square directly from its adjunctions and the site-functor square.
  -- Local instance (search instability): use the named bridge `Functor.isContinuous_comp`
  -- with the small open topology on X as intermediate topology; it is a lemma, not a
  -- global instance, since composition search would have to infer that topology.
  letI : Functor.IsContinuous (Opens.map f.hom ⋙ opensOver X)
      (Opens.grothendieckTopology Y.obj) (qcTopology.over X) :=
    Functor.isContinuous_comp (Opens.map f.hom) (opensOver X)
      (Opens.grothendieckTopology Y.obj) (Opens.grothendieckTopology X.obj)
      (qcTopology.over X)
  -- Local instance (search instability): the same named composition bridge now uses
  -- `qcTopology.over Y` as intermediate topology for the other side of the square.
  letI : Functor.IsContinuous (opensOver Y ⋙ Over.pullback f)
      (Opens.grothendieckTopology Y.obj) (qcTopology.over X) :=
    Functor.isContinuous_comp (opensOver Y) (Over.pullback f)
      (Opens.grothendieckTopology Y.obj) (qcTopology.over Y) (qcTopology.over X)
  Adjunction.leftAdjointUniq
    ((Adjunction.comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f.hom)
      (qcTypeAdjunction X)).ofNatIsoRight
      (Functor.sheafPushforwardContinuousComp'
        (F := Opens.map f.hom) (G := opensOver X)
        (FG := opensOver Y ⋙ Over.pullback f) (opensOver_compIso f).symm
        (Type u) (Opens.grothendieckTopology Y.obj)
        (Opens.grothendieckTopology X.obj) (qcTopology.over X) ≪≫
      (Functor.sheafPushforwardContinuousComp'
        (F := opensOver Y) (G := Over.pullback f)
        (FG := opensOver Y ⋙ Over.pullback f) (Iso.refl _)
        (Type u) (Opens.grothendieckTopology Y.obj)
        (qcTopology.over Y) (qcTopology.over X)).symm))
    (Adjunction.comp
      (qcTypeAdjunction Y)
      (qcTopology.overMapPushforwardAdjunction (Type u) f))

/-- The canonical direct-image comparison is the right mate of `qcPullbackIso`. It is
defined for every map; properness is used only to prove that it is invertible. -/
@[stacks 0D92 "small/qc direct-image comparison"]
noncomputable def qcPushforwardComparison (f : X ⟶ Y) :
    TopCat.Sheaf.pushforward (Type u) f.hom ⋙ qcTypePullback Y ⟶
      qcTypePullback X ⋙ qcTopology.overMapPushforward (Type u) f :=
  CategoryTheory.DerivedBaseChange.map
    (TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) f.hom)
    (qcTopology.overMapPushforwardAdjunction (Type u) f)
    (qcPullbackIso f).symm

/-- The topological square obtained by evaluating relocalization at a slice object. -/
theorem sectionPushforwardSquare (f : X ⟶ Y) (Z : Over Y) :
    CommSq (pullback.snd Z.hom f).hom (pullback.fst Z.hom f).hom f.hom Z.hom.hom :=
  ⟨congrArg (fun k ↦ k.hom) (pullback.condition (f := Z.hom) (g := f)).symm⟩

/-- Evaluate the canonical topological base-change map on global sections. Both transports
are the explicit `ruleObjIso`; no inverse is selected from proper base change. -/
noncomputable def rulePushforwardComparisonApp (f : X ⟶ Y)
    (F : X.obj.Sheaf (Type u)) (Z : Over Y) :
    ((rule Y).obj ((TopCat.Sheaf.pushforward (Type u) f.hom).obj F)).obj (op Z) ⟶
      ((rule X).obj F).obj (op ((Over.pullback f).obj Z)) :=
  (ruleObjIso Y _ Z).hom ≫
    ((TopCat.Sheaf.BaseChange.map (Type u) (sectionPushforwardSquare f Z)).app F).hom.app
      (op (⊤ : Opens Z.left.obj)) ≫
    eqToHom (congrArg
      (fun U ↦ (((TopCat.Sheaf.pullback (Type u) (pullback.snd Z.hom f).hom).obj F).presheaf.obj (op U)))
      (Opens.map_top (pullback.fst Z.hom f).hom)) ≫
    (ruleObjIso X F ((Over.pullback f).obj Z)).inv

/-- Naturality of the section comparison in the slice object. -/
theorem rulePushforwardComparisonApp_naturality (f : X ⟶ Y)
    (F : X.obj.Sheaf (Type u)) {Z W : (Over Y)ᵒᵖ} (i : Z ⟶ W) :
    ((rule Y).obj ((TopCat.Sheaf.pushforward (Type u) f.hom).obj F)).map i ≫
        rulePushforwardComparisonApp f F W.unop =
      rulePushforwardComparisonApp f F Z.unop ≫
        ((rule X).obj F).map ((Over.pullback f).op.map i) := sorry

/-- Naturality of the section comparison in the small-site sheaf. -/
theorem rulePushforwardComparisonApp_sheaf_naturality (f : X ⟶ Y)
    {F G : X.obj.Sheaf (Type u)} (a : F ⟶ G) (Z : Over Y) :
    ((rule Y).map ((TopCat.Sheaf.pushforward (Type u) f.hom).map a)).app (op Z) ≫
        rulePushforwardComparisonApp f G Z =
      rulePushforwardComparisonApp f F Z ≫
        ((rule X).map a).app (op ((Over.pullback f).obj Z)) := sorry

/-- The canonical comparison on the existing pullback-section presheaves. -/
noncomputable def rulePushforwardComparison (f : X ⟶ Y) :
    TopCat.Sheaf.pushforward (Type u) f.hom ⋙ rule Y ⟶
      rule X ⋙ (Functor.whiskeringLeft _ _ (Type u)).obj (Over.pullback f).op where
  app F :=
    { app Z := rulePushforwardComparisonApp f F Z.unop
      naturality _ _ i := rulePushforwardComparisonApp_naturality f F i }
  naturality _ _ a := NatTrans.ext (funext fun Z ↦
    rulePushforwardComparisonApp_sheaf_naturality f a Z.unop)

set_option backward.isDefEq.respectTransparency false in
/-- The section comparison is invertible for a proper map. This is proper base change,
evaluated at the top open, for each object of the actual LC slice. -/
theorem rulePushforwardComparisonApp_isIso_of_proper (f : X ⟶ Y)
    (hf : IsProperMap f.hom) (F : X.obj.Sheaf (Type u)) (Z : Over Y) :
    IsIso (rulePushforwardComparisonApp f F Z) := by
  have hcart := ((IsPullback.of_hasPullback Z.hom f).flip).map LCCat.toTopCat
  haveI : IsIso ((TopCat.Sheaf.BaseChange.map (Type u)
      (sectionPushforwardSquare f Z)).app F) :=
    TopCat.Sheaf.BaseChange.map_app_isIso_of_proper hcart hf
      (T2Space.isSeparatedMap f.hom) F
  haveI : IsIso ((TopCat.Sheaf.BaseChange.map (Type u)
      (sectionPushforwardSquare f Z)).app F).hom :=
    Functor.map_isIso (sheafToPresheaf (Opens.grothendieckTopology Z.left.obj) (Type u))
      ((TopCat.Sheaf.BaseChange.map (Type u) (sectionPushforwardSquare f Z)).app F)
  haveI : IsIso (((TopCat.Sheaf.BaseChange.map (Type u)
      (sectionPushforwardSquare f Z)).app F).hom.app (op (⊤ : Opens Z.left.obj))) :=
    Functor.map_isIso ((evaluation (Opens Z.left.obj)ᵒᵖ (Type u)).obj (op ⊤))
      ((TopCat.Sheaf.BaseChange.map (Type u) (sectionPushforwardSquare f Z)).app F).hom
  dsimp only [rulePushforwardComparisonApp]
  infer_instance

/-- The canonical Zariski direct-image comparison, using the existing explicit inverse-image
model `zar`. In particular it needs no ambient Type-valued sheafification. -/
@[stacks 0DCU "(7a), canonical section comparison"]
noncomputable def zarRulePushforwardComparison (f : X ⟶ Y) :
    TopCat.Sheaf.pushforward (Type u) f.hom ⋙ zar Y ⟶
      zar X ⋙ zarTopology.overMapPushforward (Type u) f where
  app F := ObjectProperty.homMk ((rulePushforwardComparison f).app F)
  naturality _ _ a := by
    apply ObjectProperty.hom_ext
    exact (rulePushforwardComparison f).naturality a

/-- Lemma 21.31.7 (7a) on the LC-Zariski slice, for the canonical section comparison. -/
@[stacks 0DCU "(7a)"]
theorem zarRulePushforwardComparison_isIso_of_proper (f : X ⟶ Y)
    (hf : IsProperMap f.hom) : IsIso (zarRulePushforwardComparison f) := by
  haveI (F : X.obj.Sheaf (Type u)) (Z : (Over Y)ᵒᵖ) :
      IsIso (((rulePushforwardComparison f).app F).app Z) :=
    rulePushforwardComparisonApp_isIso_of_proper f hf F Z.unop
  haveI (F : X.obj.Sheaf (Type u)) : IsIso ((rulePushforwardComparison f).app F) :=
    NatIso.isIso_of_isIso_app _
  haveI (F : X.obj.Sheaf (Type u)) : IsIso ((zarRulePushforwardComparison f).app F) :=
    by
      letI : IsIso ((sheafToPresheaf (zarTopology.over Y) (Type u)).map
          ((zarRulePushforwardComparison f).app F)) := by
        change IsIso ((rulePushforwardComparison f).app F)
        infer_instance
      exact isIso_of_reflects_iso _ (sheafToPresheaf (zarTopology.over Y) (Type u))
  exact NatIso.isIso_of_isIso_app _

/-- The same canonical comparison on the existing qc inverse-image model `qc`. -/
@[stacks 0D92 "canonical qc section comparison"]
noncomputable def qcRulePushforwardComparison (f : X ⟶ Y) :
    TopCat.Sheaf.pushforward (Type u) f.hom ⋙ qc Y ⟶
      qc X ⋙ qcTopology.overMapPushforward (Type u) f where
  app F := ObjectProperty.homMk ((rulePushforwardComparison f).app F)
  naturality _ _ a := by
    apply ObjectProperty.hom_ext
    exact (rulePushforwardComparison f).naturality a

/-- The unconditional form of the final assertion of 0D92 on the explicit section model. -/
@[stacks 0D92 "proper qc section comparison"]
theorem qcRulePushforwardComparison_isIso_of_proper (f : X ⟶ Y)
    (hf : IsProperMap f.hom) : IsIso (qcRulePushforwardComparison f) := by
  haveI (F : X.obj.Sheaf (Type u)) (Z : (Over Y)ᵒᵖ) :
      IsIso (((rulePushforwardComparison f).app F).app Z) :=
    rulePushforwardComparisonApp_isIso_of_proper f hf F Z.unop
  haveI (F : X.obj.Sheaf (Type u)) : IsIso ((rulePushforwardComparison f).app F) :=
    NatIso.isIso_of_isIso_app _
  haveI (F : X.obj.Sheaf (Type u)) : IsIso ((qcRulePushforwardComparison f).app F) :=
    by
      letI : IsIso ((sheafToPresheaf (qcTopology.over Y) (Type u)).map
          ((qcRulePushforwardComparison f).app F)) := by
        change IsIso ((rulePushforwardComparison f).app F)
        infer_instance
      exact isIso_of_reflects_iso _ (sheafToPresheaf (qcTopology.over Y) (Type u))
  exact NatIso.isIso_of_isIso_app _

/-- The public qc inverse image uses the section model, so its section comparison is identity. -/
noncomputable def qcSectionsComparison (Z : LCCat.{u})
    (F : Z.obj.Sheaf (Type u)) : (qcTypePullback Z).obj F ⟶ (qc Z).obj F := 𝟙 _

/-- The section-model comparison is invertible without sheafification assumptions. -/
theorem qcSectionsComparison_isIso (Z : LCCat.{u})
    (F : Z.obj.Sheaf (Type u)) : IsIso (qcSectionsComparison Z F) := by
  dsimp only [qcSectionsComparison]
  infer_instance

/-- The mate and the sectionwise base-change constructions give the same comparison. -/
theorem qcPushforwardComparison_sections (f : X ⟶ Y)
    (F : X.obj.Sheaf (Type u)) :
    qcSectionsComparison Y ((TopCat.Sheaf.pushforward (Type u) f.hom).obj F) ≫
        (qcRulePushforwardComparison f).app F =
      (qcPushforwardComparison f).app F ≫
        (qcTopology.overMapPushforward (Type u) f).map (qcSectionsComparison X F) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 21.31.8 (0D92): proper direct image commutes with the canonical qc inverse
image. Both the mate and its invertibility are unconditional on ambient sheafification. -/
@[stacks 0D92 "proper small/qc direct-image comparison"]
theorem qcPushforwardComparison_isIso_of_proper (f : X ⟶ Y)
    (hf : IsProperMap f.hom) : IsIso (qcPushforwardComparison f) := by
  haveI := qcRulePushforwardComparison_isIso_of_proper f hf
  haveI (F : X.obj.Sheaf (Type u)) : IsIso ((qcPushforwardComparison f).app F) := by
    haveI := qcSectionsComparison_isIso Y
      ((TopCat.Sheaf.pushforward (Type u) f.hom).obj F)
    haveI := qcSectionsComparison_isIso X F
    haveI : IsIso ((qcPushforwardComparison f).app F ≫
        (qcTopology.overMapPushforward (Type u) f).map (qcSectionsComparison X F)) := by
      rw [← qcPushforwardComparison_sections f F]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      ((qcTopology.overMapPushforward (Type u) f).map (qcSectionsComparison X F))
  exact NatIso.isIso_of_isIso_app _

end ToposSquares

/-- Lemma 21.31.9 (3): inverse image along a proper relocalization preserves `essImageAb`. -/
@[stacks 0EZI "(3) inverse-image closure"]
theorem essImageAb_inverseImage_mem
    {X Y : LCCat.{u}} (f : X ⟶ Y)
    {F : Sheaf (zarTopology.over Y) AddCommGrpCat.{u + 1}}
    (hF : essImageAb Y F) :
    essImageAb X ((zarTopology.overMapPullback AddCommGrpCat.{u + 1} f).obj F) := sorry

/-- Lemma 21.31.9 (4): an essential-image coefficient is a sheaf for the qc topology. -/
@[stacks 0EZI "(4) qc sheaf condition"]
theorem essImageAb_isSheafQc
    {F : Sheaf (zarTopology.over X) AddCommGrpCat.{u + 1}}
    (hF : essImageAb X F) :
    Presheaf.IsSheaf (qcTopology.over X) F.1 := sorry

/-- Lemma 21.31.9 (0EZI): the qc/Zariski comparison on `LCCat`, with coefficient family
`essImageAb`, satisfies the five conditions of `TopologyComparison.Situation`. -/
@[stacks 0EZI]
theorem comparisonSituation :
    TopologyComparison.Situation qcTopology zarTopology LCCat.proper
      (fun X : LCCat.{u} ↦ essImageAb X) := sorry

end LCCat.SmallToSlice
