module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.LowerShriek
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.Family.Localization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Injectivity under family localization

Localization inverse image at a semi-representable family preserves injective
abelian sheaves and K-injective cochain complexes of abelian sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite

noncomputable section

universe w u v

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

/-- The arrows into the members of a family give a final discrete diagram in the
pointwise left-Kan-extension index. -/
private def forgetLanIndex (K : FormalCoproduct.{w} C) (V : C) :
    Discrete (Σ i : K.I, V ⟶ K.obj i) ⥤ CostructuredArrow (forget K).op (op V) :=
  Discrete.functor fun a ↦
    CostructuredArrow.mk (Y := op (⟨a.1, CategoryTheory.Over.mk a.2⟩ : OverSite K))
      (𝟙 (op V))

set_option backward.isDefEq.respectTransparency false in
private theorem forgetLanIndex_final (K : FormalCoproduct.{w} C) (V : C) :
    (forgetLanIndex K V).Final where
  out d := by
    let a : Σ i : K.I, V ⟶ K.obj i :=
      ⟨d.left.unop.1, d.hom.unop ≫ d.left.unop.2.hom⟩
    let g : d ⟶ (forgetLanIndex K V).obj ⟨a⟩ :=
      CostructuredArrow.homMk
        (Quiver.Hom.op (show
          (⟨a.1, CategoryTheory.Over.mk a.2⟩ : OverSite K) ⟶ d.left.unop from
          CategoryTheory.Sigma.SigmaHom.mk (CategoryTheory.Over.homMk d.hom.unop)))
        (by
          apply Quiver.Hom.unop_inj
          change 𝟙 V ≫ d.hom.unop = d.hom.unop
          exact Category.id_comp _)
    let t : StructuredArrow d (forgetLanIndex K V) := StructuredArrow.mk g
    apply isConnected_of_isTerminal _ (x := t)
    refine IsTerminal.ofUniqueHom (fun s ↦ ?_) (fun s f ↦ ?_)
    · rcases d with ⟨⟨⟨⟩⟩, ⟨⟨i, U⟩⟩, h⟩
      rcases s with ⟨⟨⟨⟩⟩, ⟨⟨j, b⟩⟩, f⟩
      have hf := CostructuredArrow.w f
      cases hfk : f.left.unop with
      | @mk j X Y k =>
        change CategoryTheory.Over (K.obj j) at Y
        change CategoryTheory.Over.mk b ⟶ Y at k
        change op Y.left ⟶ op V at h
        rw [← Quiver.Hom.op_unop f.left, hfk] at hf
        have hk : k.left = h.unop := by
          have e := congrArg Quiver.Hom.unop hf
          change 𝟙 V ≫ k.left = h.unop at e
          simpa only [Category.id_comp] using e
        have hb : b = h.unop ≫ Y.hom := by
          have e := CategoryTheory.Over.w k
          change k.left ≫ Y.hom = b at e
          rw [hk] at e
          exact e.symm
        subst b
        refine StructuredArrow.homMk (𝟙 _) ?_
        rw [Functor.map_id, Category.comp_id]
        apply CostructuredArrow.hom_ext
        apply Quiver.Hom.unop_inj
        rw [hfk]
        dsimp [t, g, a]
        congr 1
        apply CategoryTheory.Over.OverMorphism.ext
        exact hk
    · apply StructuredArrow.hom_ext
      exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of family lower shriek is a direct sum over arrows into its members.
The isomorphism uses only the proved finality of the displayed discrete diagram. -/
private def forgetLanEvaluationIso (K : FormalCoproduct.{w} C) (V : C) :
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{max w u v}).obj
        (forgetLanIndex K V ⋙ CostructuredArrow.proj (forget K).op (op V)) ⋙ colim ≅
      (forget K).op.lan ⋙ (evaluation _ AddCommGrpCat.{max w u v}).obj (op V) := by
  letI := forgetLanIndex_final K V
  refine NatIso.ofComponents
    (fun P ↦ Functor.Final.colimitIso (forgetLanIndex K V)
        (CostructuredArrow.proj (forget K).op (op V) ⋙ P) ≪≫
      ((forget K).op.leftKanExtensionObjIsoColimit P (op V)).symm) ?_
  intro P Q α
  apply colimit.hom_ext
  intro a
  change (colimit.ι
      (forgetLanIndex K V ⋙ CostructuredArrow.proj (forget K).op (op V) ⋙ P) a ≫
      colimMap (Functor.whiskerLeft
        (forgetLanIndex K V ⋙ CostructuredArrow.proj (forget K).op (op V)) α)) ≫
      ((Functor.Final.colimitIso (forgetLanIndex K V)
        (CostructuredArrow.proj (forget K).op (op V) ⋙ Q)).hom ≫
        ((forget K).op.leftKanExtensionObjIsoColimit Q (op V)).inv) =
    (colimit.ι
      (forgetLanIndex K V ⋙ CostructuredArrow.proj (forget K).op (op V) ⋙ P) a ≫
      ((Functor.Final.colimitIso (forgetLanIndex K V)
        (CostructuredArrow.proj (forget K).op (op V) ⋙ P)).hom ≫
        ((forget K).op.leftKanExtensionObjIsoColimit P (op V)).inv)) ≫
      ((forget K).op.lan.map α).app (op V)
  rw [Category.assoc, ι_colimMap_assoc]
  change α.app (op (⟨a.as.1, CategoryTheory.Over.mk a.as.2⟩ : OverSite K)) ≫
      colimit.ι (forgetLanIndex K V ⋙ CostructuredArrow.proj (forget K).op (op V) ⋙ Q) a ≫
      (Functor.Final.colimitIso (forgetLanIndex K V)
        (CostructuredArrow.proj (forget K).op (op V) ⋙ Q)).hom ≫
      ((forget K).op.leftKanExtensionObjIsoColimit Q (op V)).inv =
    (colimit.ι (forgetLanIndex K V ⋙ CostructuredArrow.proj (forget K).op (op V) ⋙ P) a ≫
      (Functor.Final.colimitIso (forgetLanIndex K V)
        (CostructuredArrow.proj (forget K).op (op V) ⋙ P)).hom ≫
      ((forget K).op.leftKanExtensionObjIsoColimit P (op V)).inv) ≫
      ((forget K).op.lan.map α).app (op V)
  erw [Functor.Final.ι_colimitIso_hom_assoc,
    (forget K).op.ι_leftKanExtensionObjIsoColimit_inv]
  simp only [Category.assoc]
  erw [Functor.Final.ι_colimitIso_hom_assoc,
    (forget K).op.ι_leftKanExtensionObjIsoColimit_inv_assoc]
  change α.app (op (⟨a.as.1, CategoryTheory.Over.mk a.as.2⟩ : OverSite K)) ≫
      ((forget K).op.leftKanExtensionUnit Q).app
        (op (⟨a.as.1, CategoryTheory.Over.mk a.as.2⟩ : OverSite K)) ≫
      ((forget K).op.leftKanExtension Q).map (𝟙 (op V)) =
    ((forget K).op.leftKanExtensionUnit P).app
        (op (⟨a.as.1, CategoryTheory.Over.mk a.as.2⟩ : OverSite K)) ≫
      ((forget K).op.leftKanExtension P).map (𝟙 (op V)) ≫
      ((forget K).op.lan.map α).app (op V)
  erw [Functor.map_id, Functor.map_id, Category.comp_id, Category.id_comp]
  exact congr_app ((forget K).op.lanUnit.naturality α)
    (op (⟨a.as.1, CategoryTheory.Over.mk a.as.2⟩ : OverSite K))

/-- Presheaf lower shriek for a family preserves finite limits: its evaluations
are exact direct sums of evaluations on the component slices. -/
theorem forget_lan_preservesFiniteLimits (K : FormalCoproduct.{w} C) :
    PreservesFiniteLimits
      ((forget K).op.lan : ((OverSite K)ᵒᵖ ⥤ AddCommGrpCat.{max w u v}) ⥤
        (Cᵒᵖ ⥤ AddCommGrpCat.{max w u v})) := by
  letI : AB4OfSize.{max w v} AddCommGrpCat.{max w u v} :=
    AB4OfSize_shrink.{max w v, u} _
  constructor
  intro A _ _
  apply preservesLimitsOfShape_of_evaluation
  intro V
  haveI : PreservesFiniteLimits
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{max w u v}).obj
        (forgetLanIndex K V.unop ⋙ CostructuredArrow.proj (forget K).op V) ⋙ colim) :=
    comp_preservesFiniteLimits _ _
  exact preservesLimitsOfShape_of_natIso (forgetLanEvaluationIso K V.unop)

/-- Abelian sheafification is available in any universe containing the site
and the index set of the family. -/
private theorem familyAmbient_hasSheafify (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{max w u v} :=
  @CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    _ _ J AddCommGrpCat.{max w u v} inferInstance
    (fun _ _ _ ↦ inferInstance) (fun _ ↦ inferInstance)
    _ _ inferInstance inferInstance
    (fun U ↦ @Limits.PreservesFilteredColimitsOfSize.preserves_filtered_colimits _ _ _ _
      (CategoryTheory.forget AddCommGrpCat.{max w u v})
      (by
        letI : Limits.PreservesFilteredColimits
            (CategoryTheory.forget AddCommGrpCat.{max w u v}) :=
          AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
        exact Limits.preservesFilteredColimitsOfSize_shrink
          (CategoryTheory.forget AddCommGrpCat.{max w u v}))
      (J.Cover U)ᵒᵖ inferInstance
      (@isFiltered_op_of_isCofiltered _ _
        (@isCofiltered_of_semilatticeInf_nonempty _ inferInstance ⟨⊤⟩)))
    inferInstance
    (fun _ ↦ inferInstance) inferInstance inferInstance (fun _ ↦ small_max _)

/-- Abelian lower shriek for family localization is exact without finite-limit
assumptions on the underlying site. -/
theorem forget_lowerShriek_exact (J : GrothendieckTopology C)
    (K : FormalCoproduct.{w} C) [HasSheafify J AddCommGrpCat.{max w u v}] :
    exactFunctor (Sheaf (overTopology J K) AddCommGrpCat.{max w u v})
      (Sheaf J AddCommGrpCat.{max w u v})
      ((forget K).sheafPullback AddCommGrpCat.{max w u v} (overTopology J K) J) := by
  letI := forget_lan_preservesFiniteLimits K
  haveI : PreservesFiniteLimits
      (Functor.sheafPullbackConstruction.sheafPullback (forget K)
        AddCommGrpCat.{max w u v} (overTopology J K) J) := by
    unfold Functor.sheafPullbackConstruction.sheafPullback
    haveI : PreservesFiniteLimits
        ((forget K).op.lan ⋙ presheafToSheaf J AddCommGrpCat.{max w u v}) :=
      comp_preservesFiniteLimits _ _
    exact comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteLimits
      ((forget K).sheafPullback AddCommGrpCat.{max w u v} (overTopology J K) J) :=
    preservesFiniteLimits_of_natIso
      (Functor.sheafPullbackConstruction.sheafPullbackIso (forget K)
        AddCommGrpCat.{max w u v} (overTopology J K) J).symm
  letI := ((forget K).sheafAdjunctionContinuous
    AddCommGrpCat.{max w u v} (overTopology J K) J).isLeftAdjoint
  change PreservesFiniteLimits _ ∧ PreservesFiniteColimits _
  exact ⟨inferInstance, inferInstance⟩

/-- Inverse image along localization at a semi-representable family preserves
injective abelian sheaves. -/
@[stacks 0D88, instance]
instance forget_preservesInjectiveObjects (J : GrothendieckTopology C)
    (K : FormalCoproduct.{w} C) :
    ((forget K).sheafPushforwardContinuous AddCommGrpCat.{max w u v}
      (overTopology J K) J).PreservesInjectiveObjects := by
  letI : HasSheafify J AddCommGrpCat.{max w u v} := familyAmbient_hasSheafify J
  letI : PreservesFiniteLimits
      ((forget K).sheafPullback AddCommGrpCat.{max w u v} (overTopology J K) J) :=
    (forget_lowerShriek_exact J K).1
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((forget K).sheafAdjunctionContinuous AddCommGrpCat.{max w u v} (overTopology J K) J)

/-- Inverse image along localization at a semi-representable family preserves
K-injective cochain complexes of abelian sheaves. -/
@[stacks 0D88, instance]
instance forget_isKInjective (J : GrothendieckTopology C) (K : FormalCoproduct.{w} C)
    [HasSheafify J AddCommGrpCat.{max w u v}]
    [HasSheafify (overTopology J K) AddCommGrpCat.{max w u v}]
    (I : CochainComplex (Sheaf J AddCommGrpCat.{max w u v}) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      ((((forget K).sheafPushforwardContinuous AddCommGrpCat.{max w u v}
          (overTopology J K) J).mapHomologicalComplex (up ℤ)).obj I) := by
  exact CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I
    ((forget K).sheafAdjunctionContinuous AddCommGrpCat.{max w u v} (overTopology J K) J)
    (forget_lowerShriek_exact J K)

end CategoryTheory.SemiRepresentableFamily
