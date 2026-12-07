module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SchemeComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.RingedComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Represented
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientEquivalence
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Hom
public import ReasLib.AlgebraicGeometry.RingedSite.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.SmallInjectiveResolution
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.UniverseComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.HigherDirectImage

/-! # Small étale modules on represented schemes -/

@[expose] public section

set_option backward.privateInPublic true
set_option maxHeartbeats 1600000

open CategoryTheory Opposite Functor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SchemeEtaleModules

variable {S : Scheme.{u}} (U : Over S)

/-- Recovery of a represented chart leaves its underlying scheme unchanged. -/
private def inverseProjection : siteInverse U ⋙ Scheme.smallEtaleToScheme U.left ⟶
    smallEtaleToScheme (ofOver U) where
  app _ := 𝟙 _
  naturality _ _ a := (Category.comp_id a.left.left).trans
    (Category.id_comp a.left.left).symm

/-- The reverse ringed-site comparison is induced by the actual recovered chart maps. -/
private def inverseRingedHom :
    RingedSite.Hom (Scheme.Etale.Small.ringedSite U.left) (ringedSite (ofOver U)) :=
  Scheme.Site.ringedHom (smallEtaleTopology (ofOver U)) U.left.smallEtaleTopology
    (smallEtaleToScheme (ofOver U)) (Scheme.smallEtaleToScheme U.left)
    (siteInverse U) (inverseProjection U)
    (structurePresheaf_isSheaf (ofOver U))
    (Scheme.Etale.Small.structurePresheaf_isSheaf U.left)

/-- Restriction to scheme charts, with its actual scalar comparison. -/
def toScheme : Modules (ofOver U) ⥤
    RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite U.left) :=
  (schemeEtaleRingedHom U).modulePushforward

/-- Extension from the scheme small étale site evaluates on the recovered chart,
with scalars transported along the identity of its underlying scheme. -/
def fromScheme : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite U.left) ⥤
    Modules (ofOver U) :=
  (inverseRingedHom U).modulePushforward

/-- The structure-sheaf squares for the chart-recovery adjunction. -/
private def forwardCoefficients : Prop :=
  whiskerRight (NatTrans.op (siteEquivalence U).toAdjunction.counit)
      (structureSheaf (ofOver U)).obj =
    (inverseRingedHom U).structureSheafMap.hom ≫
      (siteInverse U).op.whiskerLeft (schemeEtaleRingedHom U).structureSheafMap.hom ∧
    (schemeEtaleRingedHom U).structureSheafMap.hom ≫
        (schemeEtaleToSmallEtale U).op.whiskerLeft
          (inverseRingedHom U).structureSheafMap.hom ≫
        whiskerRight (NatTrans.op (siteEquivalence U).toAdjunction.unit)
          (Scheme.Etale.Small.structureSheaf U.left).obj = 𝟙 _

/-- The structure-sheaf squares for the inverse chart-recovery adjunction. -/
private def reverseCoefficients : Prop :=
  whiskerRight (NatTrans.op (siteEquivalence U).symm.toAdjunction.counit)
      (Scheme.Etale.Small.structureSheaf U.left).obj =
    (schemeEtaleRingedHom U).structureSheafMap.hom ≫
      (schemeEtaleToSmallEtale U).op.whiskerLeft
        (inverseRingedHom U).structureSheafMap.hom ∧
    (inverseRingedHom U).structureSheafMap.hom ≫
        (siteInverse U).op.whiskerLeft (schemeEtaleRingedHom U).structureSheafMap.hom ≫
        whiskerRight (NatTrans.op (siteEquivalence U).symm.toAdjunction.unit)
          (structureSheaf (ofOver U)).obj = 𝟙 _

/-- Restriction and recovered-chart extension are adjoint through the actual
site unit, counit, and compatible scalar maps. -/
private def forwardAdjunction (h : forwardCoefficients U) : toScheme U ⊣ fromScheme U :=
  SheafOfModules.pushforwardPushforwardAdj
    (F := schemeEtaleToSmallEtale U) (G := siteInverse U) (siteEquivalence U).toAdjunction
    (schemeEtaleRingedHom U).structureSheafMap
    (inverseRingedHom U).structureSheafMap h.1 h.2

/-- Recovered-chart extension and restriction are adjoint in the reverse direction. -/
private def reverseAdjunction (h : reverseCoefficients U) : fromScheme U ⊣ toScheme U :=
  SheafOfModules.pushforwardPushforwardAdj
    (F := siteInverse U) (G := schemeEtaleToSmallEtale U) (siteEquivalence U).symm.toAdjunction
    (inverseRingedHom U).structureSheafMap
    (schemeEtaleRingedHom U).structureSheafMap h.1 h.2

set_option backward.isDefEq.respectTransparency false in
/-- Chart recovery respects the structure sheaf, and the two induced
module adjunctions have mutually inverse units and counits. -/
private theorem equivalence_laws :
    (forwardCoefficients U ∧ reverseCoefficients U) ∧
      ∀ (hf : forwardCoefficients U) (hr : reverseCoefficients U),
        (forwardAdjunction U hf).unit ≫ (reverseAdjunction U hr).counit = 𝟙 _ ∧
        (reverseAdjunction U hr).counit ≫ (forwardAdjunction U hf).unit = 𝟙 _ ∧
        (forwardAdjunction U hf).counit ≫ (reverseAdjunction U hr).unit = 𝟙 _ ∧
        (reverseAdjunction U hr).unit ≫ (forwardAdjunction U hf).counit = 𝟙 _ := by
  constructor
  · constructor
    · constructor
      · apply NatTrans.ext
        funext W
        change (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op =
          (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op ≫
            (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op
        rfl
      · apply NatTrans.ext
        funext W
        change (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op ≫
            (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op ≫
            (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op = 𝟙 _
        rfl
    · constructor
      · apply NatTrans.ext
        funext W
        change (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op =
          (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op ≫
            (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op
        rfl
      · apply NatTrans.ext
        funext W
        change (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op ≫
            (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op ≫
            (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map (𝟙 _).op = 𝟙 _
        rfl
  · intro hf hr
    letI : (siteEquivalence U).functor.IsContinuous U.left.smallEtaleTopology
        (smallEtaleTopology (ofOver U)) := by
      change (schemeEtaleToSmallEtale U).IsContinuous _ _
      infer_instance
    letI : (siteEquivalence U).inverse.IsContinuous (smallEtaleTopology (ofOver U))
        U.left.smallEtaleTopology := by
      change (siteInverse U).IsContinuous _ _
      infer_instance
    let E := SheafOfModules.pushforwardPushforwardEquivalence
      (siteEquivalence U) (schemeEtaleRingedHom U).structureSheafMap
      (inverseRingedHom U).structureSheafMap hf.1 hf.2
    have hu : (forwardAdjunction U hf).unit = E.unitIso.hom := by
      ext M W m
      rfl
    have hv : (reverseAdjunction U hr).counit = E.unitIso.inv := by
      ext M W m
      rfl
    have hc : (forwardAdjunction U hf).counit = E.counitIso.hom := by
      ext M W m
      rfl
    have hd : (reverseAdjunction U hr).unit = E.counitIso.inv := by
      ext M W m
      rfl
    rw [hu, hv, hc, hd]
    exact ⟨E.unitIso.hom_inv_id, E.unitIso.inv_hom_id,
      E.counitIso.hom_inv_id, E.counitIso.inv_hom_id⟩

/-- Small étale modules on the represented algebraic space are equivalent to
scheme small étale modules, with explicit recovered-chart extension as inverse. -/
def equivalence : Modules (ofOver U) ≌
    RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite U.left) :=
  let af := forwardAdjunction U (equivalence_laws U).1.1
  let ar := reverseAdjunction U (equivalence_laws U).1.2
  let h := (equivalence_laws U).2 (equivalence_laws U).1.1 (equivalence_laws U).1.2
  { functor := toScheme U
    inverse := fromScheme U
    unitIso := { hom := af.unit, inv := ar.counit, hom_inv_id := h.1, inv_hom_id := h.2.1 }
    counitIso :=
      { hom := af.counit, inv := ar.unit, hom_inv_id := h.2.2.1, inv_hom_id := h.2.2.2 }
    functor_unitIso_comp := af.left_triangle_components }

/-- The recovered-chart scalar map is the identity, and extension restrictions
are the original scheme-module restrictions on the recovered chart maps. -/
theorem evaluation_laws :
    (∀ A : smallEtaleSite (ofOver U),
      ((inverseRingedHom U).structureSheafMap.hom.app (op A)).hom = RingHom.id _) ∧
      (∀ (M : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite U.left))
        {A B : smallEtaleSite (ofOver U)} (a : A ⟶ B)
        (s : ((fromScheme U).obj M).val.obj (op B)),
        ((fromScheme U).obj M).val.map a.op s =
          M.val.map ((siteInverse U).map a).op s) := by
  constructor
  · intro A
    rfl
  · intro M A B a s
    rfl

/-- Evaluation of represented-scheme extension is the original module on the
recovered chart, through the identity scalar comparison. -/
def evaluation (M : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite U.left))
    (A : smallEtaleSite (ofOver U)) :
    ((fromScheme U).obj M).val.obj (op A) ≅ M.val.obj (op ((siteInverse U).obj A)) :=
  (_root_.ModuleCat.restrictScalarsId'
    ((inverseRingedHom U).structureSheafMap.hom.app (op A)).hom
    ((evaluation_laws U).1 A)).app (M.val.obj (op ((siteInverse U).obj A)))

variable {U} {V : Over S}

open DerivedQCoh.SchemeRestriction CategoryTheory.Limits

/-- The chart-restriction composite following the explicit scheme pullback. -/
private def leftRinged (h : U ⟶ V) :=
  RingedSite.Hom.comp (ofOverRingedHom h) (schemeEtaleRingedHom V)

/-- The scheme pullback following restriction to scheme charts. -/
private def rightRinged (h : U ⟶ V) :=
  RingedSite.Hom.comp (schemeEtaleRingedHom U) (Scheme.Etale.Small.ringedHom h.left)

/-- The two scheme pullbacks in the comparison square are related by the
canonical symmetry and recovery of the original chart map. -/
private def pullbackChartIso (h : U ⟶ V) (W : V.left.Etale) :
    (((leftRinged h).base.obj W).left.left) ≅
      (((rightRinged h).base.obj W).left.left) :=
  pullback.congrHom rfl
      ((Category.id_comp _).symm.trans ((siteEquivalence_laws V).1 W)) ≪≫
    pullbackSymmetry h.left W.hom

/-- The canonical chart comparison commutes with the maps to the fixed base scheme. -/
private def pullbackOverConditions (h : U ⟶ V) : Prop :=
  ∀ W : V.left.Etale, (pullbackChartIso h W).hom ≫
    ((rightRinged h).base.obj W).left.hom = ((leftRinged h).base.obj W).left.hom

/-- The chart comparison over the fixed base, using the actual scheme pullback symmetry. -/
private def pullbackOverIso (h : U ⟶ V) (ho : pullbackOverConditions h)
    (W : V.left.Etale) :
    ((leftRinged h).base.obj W).left ≅ ((rightRinged h).base.obj W).left :=
  Over.isoMk (pullbackChartIso h W) (ho W)

/-- The chart comparison commutes with the structural map to the represented source. -/
private def pullbackChartConditions (h : U ⟶ V) (ho : pullbackOverConditions h) : Prop :=
  ∀ W : V.left.Etale, (ofOverFunctor S).map (pullbackOverIso h ho W).hom ≫
    ((rightRinged h).base.obj W).hom = ((leftRinged h).base.obj W).hom

/-- The fibre-product symmetry is an isomorphism of represented-source étale charts. -/
private def pullbackSiteIso (h : U ⟶ V) (ho : pullbackOverConditions h)
    (hc : pullbackChartConditions h ho) (W : V.left.Etale) :
    (leftRinged h).base.obj W ≅ (rightRinged h).base.obj W :=
  MorphismProperty.CostructuredArrow.isoMk (pullbackOverIso h ho W)
    trivial trivial (hc W)

/-- Naturality of the canonical fibre-product chart isomorphisms. -/
private def pullbackBaseNaturality (h : U ⟶ V) (ho : pullbackOverConditions h)
    (hc : pullbackChartConditions h ho) : Prop :=
  ∀ {W Z : V.left.Etale} (a : W ⟶ Z),
    (leftRinged h).base.map a ≫ (pullbackSiteIso h ho hc Z).hom =
      (pullbackSiteIso h ho hc W).hom ≫ (rightRinged h).base.map a

/-- The canonical comparison between the two base functors in the ringed-site square. -/
private def pullbackBaseIso (h : U ⟶ V) (ho : pullbackOverConditions h)
    (hc : pullbackChartConditions h ho) (hn : pullbackBaseNaturality h ho hc) :
    (leftRinged h).base ≅ (rightRinged h).base :=
  NatIso.ofComponents (pullbackSiteIso h ho hc) hn

/-- The explicit direct-image section comparisons are mutually inverse and natural. -/
private def comparisonLaws (h : U ⟶ V) : Prop :=
  (∀ M : Modules (ofOver U),
    ofOverPushforwardHom h M ≫ ofOverPushforwardInv h M = 𝟙 _ ∧
      ofOverPushforwardInv h M ≫ ofOverPushforwardHom h M = 𝟙 _) ∧
    (∀ {M N : Modules (ofOver U)} (a : M ⟶ N),
      (Modules.pushforward (ofOverMap h)).map a ≫ ofOverPushforwardHom h N =
        ofOverPushforwardHom h M ≫ (ofOverRingedHom h).modulePushforward.{u}.map a)

/-- Algebraic-space direct image agrees with the explicit represented scheme pullback
through evaluation and the right-Kan counit on the actual fibre product. -/
private def comparisonIso (h : U ⟶ V) (hl : comparisonLaws h) :
    Modules.pushforward (ofOverMap h) ≅ (ofOverRingedHom h).modulePushforward.{u} :=
  NatIso.ofComponents (fun M ↦
    { hom := ofOverPushforwardHom h M
      inv := ofOverPushforwardInv h M
      hom_inv_id := (hl.1 M).1
      inv_hom_id := (hl.1 M).2 }) hl.2

set_option backward.isDefEq.respectTransparency false in
/-- The represented-chart module comparison uses the actual extension evaluation. -/
private theorem comparisonHom_app (h : U ⟶ V) (M : Modules (ofOver U))
    (A : smallEtaleSite (ofOver V))
    (s : ((Modules.pushforward (ofOverMap h)).obj M).val.obj (op A)) :
    ((ofOverPushforwardHom h M).val.app (op A)) s =
      EtaleTopos.extensionEvaluation (ofOver U)
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf (ofOver U))).obj M)
        (smallPullbackSpaceIso h A).hom s := by
  change EtaleTopos.extensionEvaluation (ofOver U)
      ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf (ofOver U))).obj M)
      (smallPullbackSpaceIso h A).hom
      ((((RingedSite.ToposHom.ModulePushforward.forgetIso
        (ringedToposHom (ofOverMap h))).hom.app M).hom.app (op A)) s) = _
  rw [Modules.pullbackComparison_forget_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting an evaluated extended section is evaluation on the composite chart. -/
private theorem extensionEvaluation_restrict (X : AlgebraicSpace S)
    (Q : Sheaf (smallEtaleTopology X) (Type u))
    {W : spacesEtaleSite X} {P R : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj P ⟶ W) (b : R ⟶ P) :
    EtaleTopos.extensionEvaluation X Q a ≫ Q.obj.map b.op =
      EtaleTopos.extensionEvaluation X Q ((smallEtaleToSpaces X).map b ≫ a) := by
  let E := ((EtaleTopos.extension X).obj Q).obj
  let c := ((EtaleTopos.extensionRestrictionIso X).hom.app Q).hom
  change (E.map a.op ≫ c.app (op P)) ≫ Q.obj.map b.op =
    E.map ((smallEtaleToSpaces X).map b ≫ a).op ≫ c.app (op R)
  have hc : E.map ((smallEtaleToSpaces X).map b).op ≫ c.app (op R) =
      c.app (op P) ≫ Q.obj.map b.op := c.naturality b.op
  calc
    _ = E.map a.op ≫ (c.app (op P) ≫ Q.obj.map b.op) := Category.assoc _ _ _
    _ = E.map a.op ≫ (E.map ((smallEtaleToSpaces X).map b).op ≫ c.app (op R)) :=
      congrArg (fun t ↦ E.map a.op ≫ t) hc.symm
    _ = (E.map a.op ≫ E.map ((smallEtaleToSpaces X).map b).op) ≫ c.app (op R) :=
      (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun t ↦ t ≫ c.app (op R))
      (E.map_comp a.op ((smallEtaleToSpaces X).map b).op).symm

set_option backward.isDefEq.respectTransparency false in
/-- The represented direct-image maps already have inverse and naturality
proofs at their canonical owner. -/
private theorem comparisonLaws_spec (h : U ⟶ V) : comparisonLaws h :=
  ⟨ofOverPushforward_inverse h, fun a ↦ ofOverPushforwardHom_naturality h a⟩

set_option backward.isDefEq.respectTransparency false in
/-- The fibre-product chart comparisons are natural over the source, respect
regular-function restriction, and give inverse direct-image section maps. -/
private theorem pushforwardIso_laws (h : U ⟶ V) :
    pullbackOverConditions h ∧ ∀ ho : pullbackOverConditions h,
      pullbackChartConditions h ho ∧ ∀ hc : pullbackChartConditions h ho,
        pullbackBaseNaturality h ho hc ∧ ∀ hn : pullbackBaseNaturality h ho hc,
          (rightRinged h).structureSheafMap ≫
              (@Functor.sheafPushforwardContinuousNatTrans _ _ _ _
                (leftRinged h).base (rightRinged h).base
                (pullbackBaseIso h ho hc hn).hom RingCat.{u} inferInstance
                V.left.smallEtaleTopology (smallEtaleTopology (ofOver U))
                (RingedSite.Hom.base_isContinuous (leftRinged h))
                (RingedSite.Hom.base_isContinuous (rightRinged h))).app
                  (structureSheaf (ofOver U)) = (leftRinged h).structureSheafMap ∧
            comparisonLaws h := by
  refine ⟨?_, fun ho ↦ ⟨?_, fun hc ↦ ⟨?_, fun hn ↦ ⟨?_, comparisonLaws_spec h⟩⟩⟩⟩
  · intro W
    change (pullbackChartIso h W).hom ≫
        (pullback.snd W.hom h.left ≫ U.hom) =
      pullback.fst h.left (overHomOf ((schemeEtaleToSmallEtale V).obj W).hom).left ≫ U.hom
    simp [pullbackChartIso, Category.assoc, pullback.map, schemeEtaleRingedHom_base] <;> rfl
  · intro W
    change yoneda.map (pullbackOverIso h ho W).hom ≫
        yoneda.map (schemeEtaleOverHom U ((Scheme.smallEtalePullback h.left).obj W)) =
      yoneda.map (ofOverSmallEtalePullbackHom h ((schemeEtaleToSmallEtale V).obj W))
    rw [← yoneda.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    change (pullbackChartIso h W).hom ≫ pullback.snd W.hom h.left =
      pullback.fst h.left (overHomOf ((schemeEtaleToSmallEtale V).obj W).hom).left
    simp [pullbackChartIso, Category.assoc, pullback.map, schemeEtaleRingedHom_base] <;> rfl
  · intro W Z a
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Over.OverMorphism.ext
    change (ofOverSmallEtalePullbackMap h ((schemeEtaleToSmallEtale V).map a)).left.left ≫
        (pullbackChartIso h Z).hom =
      (pullbackChartIso h W).hom ≫ ((Scheme.smallEtalePullback h.left).map a).left
    apply pullback.hom_ext
    · simp [pullbackChartIso, ofOverSmallEtalePullbackMap, Category.assoc,
        pullback.map, Scheme.smallEtalePullback, schemeEtaleRingedHom_base,
        schemeEtaleToSmallEtale, schemeEtaleOverMap]
      exact pullback.lift_snd _ _ _
    · simp [pullbackChartIso, ofOverSmallEtalePullbackMap, Category.assoc,
        pullback.map, Scheme.smallEtalePullback, schemeEtaleRingedHom_base,
        schemeEtaleToSmallEtale, schemeEtaleOverMap]
      exact pullback.lift_fst _ _ _
  · apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    change (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map
        (pullback.fst W.unop.hom h.left).op ≫
        (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map
          (pullbackChartIso h W.unop).hom.op =
      (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map
        (pullback.snd h.left
          (overHomOf ((schemeEtaleToSmallEtale V).obj W.unop).hom).left).op
    rw [← Functor.map_comp, ← op_comp]
    congr 2
    simp [pullbackChartIso, Category.assoc, pullback.map, schemeEtaleRingedHom_base] <;> rfl

/-- Restriction to scheme charts commutes with module direct image, using the
actual fibre-product comparison and its coefficient compatibility. -/
def pushforwardIso (h : U ⟶ V) :
    Modules.pushforward (ofOverMap h) ⋙ toScheme V ≅
      toScheme U ⋙ (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u} :=
  let ho := (pushforwardIso_laws h).1
  let hc := ((pushforwardIso_laws h).2 ho).1
  let hn : pullbackBaseNaturality h ho hc := (((pushforwardIso_laws h).2 ho).2 hc).1
  let hs := (((pushforwardIso_laws h).2 ho).2 hc).2 hn
  isoWhiskerRight (comparisonIso h hs.2) (toScheme V) ≪≫
    RingedSite.Hom.modulePushforwardCompIso (ofOverRingedHom h) (schemeEtaleRingedHom V) ≪≫
    (@SheafOfModules.pushforwardCongr₂ _ _ _ _
      V.left.smallEtaleTopology (smallEtaleTopology (ofOver U))
      (leftRinged h).base (rightRinged h).base
      (Scheme.Etale.Small.structureSheaf V.left) (structureSheaf (ofOver U))
      (RingedSite.Hom.base_isContinuous (leftRinged h))
      (RingedSite.Hom.base_isContinuous (rightRinged h))
      (rightRinged h).structureSheafMap (leftRinged h).structureSheafMap
      (pullbackBaseIso h ho hc hn) hs.1).symm ≪≫
    (RingedSite.Hom.modulePushforwardCompIso (schemeEtaleRingedHom U)
      (Scheme.Etale.Small.ringedHom h.left)).symm

section DerivedComparison

-- Match the abelian-induced additive structures used by native higher images.
attribute [local instance 2000] Abelian.toPreadditive
  Preadditive.preadditiveHasZeroMorphisms

/-- The chart equivalence is the specified restriction functor. -/
instance toScheme_isEquivalence (U : Over S) : (toScheme U).IsEquivalence :=
  (equivalence U).isEquivalence_functor

/-- Additivity follows from the specified chart equivalence preserving products. -/
instance toScheme_additive (U : Over S) : (toScheme U).Additive :=
  Functor.additive_of_preserves_binary_products (toScheme U)

/-- Exact chart restriction preserves homology, including degree zero. -/
instance toScheme_preservesHomology (U : Over S) : (toScheme U).PreservesHomology := by
  infer_instance

instance schemePushforward_additive (h : U ⟶ V) :
    (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}.Additive := by
  dsimp [RingedSite.Hom.modulePushforward]
  infer_instance

/-- Derive the specified chart comparison, without selecting an isomorphism
from an existence proposition. -/
def pushforwardDerivedIso (h : U ⟶ V) (i : ℕ) :
    (Modules.pushforward (ofOverMap h) ⋙ toScheme V).rightDerived i ≅
      (toScheme U ⋙ (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived i where
  hom := NatTrans.rightDerived (pushforwardIso h).hom i
  inv := NatTrans.rightDerived (pushforwardIso h).inv i
  hom_inv_id := by
    rw [← NatTrans.rightDerived_comp, Iso.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by
    rw [← NatTrans.rightDerived_comp, Iso.inv_hom_id, NatTrans.rightDerived_id]

/-- Naturality in the input module of the derived chart comparison. -/
theorem pushforwardDerivedIso_hom_naturality (h : U ⟶ V) (i : ℕ)
    {M N : Modules (ofOver U)} (f : M ⟶ N) :
    ((Modules.pushforward (ofOverMap h) ⋙ toScheme V).rightDerived i).map f ≫
        (pushforwardDerivedIso h i).hom.app N =
      (pushforwardDerivedIso h i).hom.app M ≫
        ((toScheme U ⋙ (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived i).map f :=
  (pushforwardDerivedIso h i).hom.naturality f

/-- The derived chart comparison is computed on any given injective resolution
by applying the original chart comparison degree by degree, then homology. -/
theorem pushforwardDerivedIso_hom_app_resolution (h : U ⟶ V) (i : ℕ)
    (M : Modules (ofOver U)) (I : InjectiveResolution M) :
    (pushforwardDerivedIso h i).hom.app M =
      (I.isoRightDerivedObj (Modules.pushforward (ofOverMap h) ⋙ toScheme V) i).hom ≫
        (HomologicalComplex.homologyFunctor
          (RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite V.left))
          (ComplexShape.up ℕ) i).map
          ((NatTrans.mapHomologicalComplex (pushforwardIso h).hom _).app I.cocomplex) ≫
        (I.isoRightDerivedObj
          (toScheme U ⋙ (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}) i).inv :=
  I.rightDerived_app_eq (pushforwardIso h).hom i

/-- Injective resolutions in the native section universe of scheme charts.
This follows from the existing native algebraic-space Grothendieck category. -/
theorem nativeSchemeResolutions (U : Over S) :
    HasInjectiveResolutions
      (RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite U.left)) := by
  letI : EnoughInjectives (Modules (ofOver U)) :=
    IsGrothendieckAbelian.enoughInjectives
  letI := (equivalence U).enoughInjectives_iff.mp inferInstance
  infer_instance

attribute [local instance] nativeSchemeResolutions

set_option backward.isDefEq.respectTransparency false in
/-- Transport the given resolution by exact chart restriction, retaining its
complex and augmentation rather than choosing a scheme resolution. -/
def toSchemeResolution (U : Over S) {M : Modules (ofOver U)}
    (I : InjectiveResolution M) : InjectiveResolution ((toScheme U).obj M) where
  cocomplex := ((toScheme U).mapHomologicalComplex _).obj I.cocomplex
  injective n := (toScheme U).injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex (toScheme U) _ 0).inv.app M ≫
    ((toScheme U).mapHomologicalComplex _).map I.ι
  quasiIso := by
    haveI := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι (toScheme U)
    exact _root_.quasiIso_comp _ _

/-- Homology commutes with the exact chart equivalence; the map is the
canonical kernel/cokernel comparison of short complexes. -/
def toSchemeHomologyIso (U : Over S)
    (K : CochainComplex (Modules (ofOver U)) ℕ) (i : ℕ) :
    (toScheme U).obj (K.homology i) ≅
      (((toScheme U).mapHomologicalComplex _).obj K).homology i :=
  ((K.sc i).mapHomologyIso (toScheme U)).symm

/-- Split postcomposition with exact chart restriction off the derived functor,
using the specified resolution and the canonical homology comparison. -/
def pushforwardDerivedPostcompIso (h : U ⟶ V) (i : ℕ)
    (M : Modules (ofOver U)) (I : InjectiveResolution M) :
    (toScheme V).obj (((Modules.pushforward (ofOverMap h)).rightDerived i).obj M) ≅
      ((Modules.pushforward (ofOverMap h) ⋙ toScheme V).rightDerived i).obj M :=
  (toScheme V).mapIso (I.isoRightDerivedObj (Modules.pushforward (ofOverMap h)) i) ≪≫
    toSchemeHomologyIso V
      (((Modules.pushforward (ofOverMap h)).mapHomologicalComplex _).obj I.cocomplex) i ≪≫
    (I.isoRightDerivedObj (Modules.pushforward (ofOverMap h) ⋙ toScheme V) i).symm

/-- Split precomposition with the exact chart equivalence off the derived
functor, using the transported injective resolution. -/
def pushforwardDerivedPrecompIso (h : U ⟶ V) (i : ℕ)
    (M : Modules (ofOver U)) (I : InjectiveResolution M) :
    ((toScheme U ⋙ (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived i).obj M ≅
      (((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived i).obj
        ((toScheme U).obj M) :=
  I.isoRightDerivedObj
      (toScheme U ⋙ (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}) i ≪≫
    ((toSchemeResolution U I).isoRightDerivedObj
      (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u} i).symm

/-- Comparison with the native scheme right-derived direct image, computed
using the given resolution and its exact transport to scheme charts. -/
def nativeHigherDirectImageIsoResolution (h : U ⟶ V) (i : ℕ)
    (M : Modules (ofOver U)) (I : InjectiveResolution M) :
    (toScheme V).obj (((Modules.pushforward (ofOverMap h)).rightDerived i).obj M) ≅
      (((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived i).obj
        ((toScheme U).obj M) :=
  pushforwardDerivedPostcompIso h i M I ≪≫
    (pushforwardDerivedIso h i).app M ≪≫
    pushforwardDerivedPrecompIso h i M I

/-- Pasting two naturality squares, without unfolding their component maps. -/
private theorem comparison_naturality_comp {C : Type*} [Category* C]
    {A B A' B' A'' B'' : C}
    {a : A ⟶ A'} {a' : B ⟶ B'} {b : A' ⟶ A''} {b' : B' ⟶ B''}
    {f : A ⟶ B} {g : A' ⟶ B'} {k : A'' ⟶ B''}
    (ha : f ≫ a' = a ≫ g) (hb : g ≫ b' = b ≫ k) :
    f ≫ (a' ≫ b') = (a ≫ b) ≫ k := by
  rw [← Category.assoc, ha, Category.assoc, hb, ← Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The exact postcomposition comparison is natural for arbitrary supplied
resolutions, hence does not depend on a selected resolution. -/
theorem pushforwardDerivedPostcompIso_naturality (h : U ⟶ V) (i : ℕ)
    {M N : Modules (ofOver U)} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) :
    (toScheme V).map (((Modules.pushforward (ofOverMap h)).rightDerived i).map f) ≫
        (pushforwardDerivedPostcompIso h i N J).hom =
      (pushforwardDerivedPostcompIso h i M I).hom ≫
        ((Modules.pushforward (ofOverMap h) ⋙ toScheme V).rightDerived i).map f := by
  let F := Modules.pushforward (ofOverMap h)
  let E := toScheme V
  let φ := InjectiveResolution.desc f J I
  have comm := InjectiveResolution.desc_commutes_zero f J I
  have hn := I.isoRightDerivedObj_hom_naturality f J φ comm F i
  have hc := I.isoRightDerivedObj_inv_naturality f J φ comm (F ⋙ E) i
  have he := ShortComplex.mapHomologyIso_inv_naturality
    (HomologicalComplex.shortComplexFunctor _ _ i |>.map
      ((F.mapHomologicalComplex _).map φ)) E
  let cI := toSchemeHomologyIso V ((F.mapHomologicalComplex _).obj I.cocomplex) i
  let cJ := toSchemeHomologyIso V ((F.mapHomologicalComplex _).obj J.cocomplex) i
  let aI := I.isoRightDerivedObj F i
  let aJ := J.isoRightDerivedObj F i
  let bI := I.isoRightDerivedObj (F ⋙ E) i
  let bJ := J.isoRightDerivedObj (F ⋙ E) i
  change E.map ((F.rightDerived i).map f) ≫
      (E.map aJ.hom ≫ cJ.hom ≫ bJ.inv) =
    (E.map aI.hom ≫ cI.hom ≫ bI.inv) ≫ ((F ⋙ E).rightDerived i).map f
  change E.map ((F.mapHomologicalComplex _ ⋙
      HomologicalComplex.homologyFunctor _ _ i).map φ) ≫ cJ.hom =
    cI.hom ≫ ((F ⋙ E).mapHomologicalComplex _ ⋙
      HomologicalComplex.homologyFunctor _ _ i).map φ at he
  erw [← E.map_comp_assoc, hn, E.map_comp]
  simp only [Category.assoc]
  erw [reassoc_of% he, ← hc]

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a resolution map along the exact chart equivalence, preserving
its compatibility with the augmentations in degree zero. -/
theorem toSchemeResolution_comm (U : Over S)
    {M N : Modules (ofOver U)} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (comm : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0) :
    (toSchemeResolution U I).ι.f 0 ≫
        (((toScheme U).mapHomologicalComplex _).map φ).f 0 =
      (toScheme U).map f ≫ (toSchemeResolution U J).ι.f 0 := by
  let E := toScheme U
  let e := HomologicalComplex.singleMapHomologicalComplex E (ComplexShape.up ℕ) 0
  change (e.inv.app M).f 0 ≫ E.map (I.ι.f 0) ≫ E.map (φ.f 0) =
    E.map f ≫ (e.inv.app N).f 0 ≫ E.map (J.ι.f 0)
  erw [← E.map_comp, comm, E.map_comp]
  have hn := HomologicalComplex.congr_hom (e.inv.naturality f) 0
  change E.map f ≫ (e.inv.app N).f 0 = (e.inv.app M).f 0 ≫ E.map f at hn
  calc
    _ = ((e.inv.app M).f 0 ≫ E.map f) ≫ E.map (J.ι.f 0) :=
      (Category.assoc _ _ _).symm
    _ = (E.map f ≫ (e.inv.app N).f 0) ≫ E.map (J.ι.f 0) :=
      congrArg (fun k ↦ k ≫ E.map (J.ι.f 0)) hn.symm
    _ = _ := Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition comparison is natural on any two supplied resolutions. -/
theorem pushforwardDerivedPrecompIso_naturality (h : U ⟶ V) (i : ℕ)
    {M N : Modules (ofOver U)} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) :
    ((toScheme U ⋙ (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived i).map f ≫
        (pushforwardDerivedPrecompIso h i N J).hom =
      (pushforwardDerivedPrecompIso h i M I).hom ≫
        (((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived i).map
          ((toScheme U).map f) := by
  let φ := InjectiveResolution.desc f J I
  have comm := InjectiveResolution.desc_commutes_zero f J I
  have hn := I.isoRightDerivedObj_hom_naturality f J φ comm
    (toScheme U ⋙ (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}) i
  have hc := (toSchemeResolution U I).isoRightDerivedObj_inv_naturality
    ((toScheme U).map f) (toSchemeResolution U J)
    (((toScheme U).mapHomologicalComplex _).map φ)
    (toSchemeResolution_comm U f I J φ comm)
    (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u} i
  let F := toScheme U ⋙ (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}
  let G := (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}
  let aI := I.isoRightDerivedObj F i
  let aJ := J.isoRightDerivedObj F i
  let bI := (toSchemeResolution U I).isoRightDerivedObj G i
  let bJ := (toSchemeResolution U J).isoRightDerivedObj G i
  change (F.rightDerived i).map f ≫ (aJ.hom ≫ bJ.inv) =
    (aI.hom ≫ bI.inv) ≫ (G.rightDerived i).map ((toScheme U).map f)
  change bI.inv ≫ (G.rightDerived i).map ((toScheme U).map f) =
    (F.mapHomologicalComplex _ ⋙ HomologicalComplex.homologyFunctor _ _ i).map φ ≫
      bJ.inv at hc
  erw [← Category.assoc, hn]
  calc
    _ = aI.hom ≫ ((F.mapHomologicalComplex _ ⋙
        HomologicalComplex.homologyFunctor _ _ i).map φ ≫ bJ.inv) :=
      Category.assoc _ _ _
    _ = aI.hom ≫ (bI.inv ≫ (G.rightDerived i).map ((toScheme U).map f)) :=
      congrArg (fun k ↦ aI.hom ≫ k) hc.symm
    _ = _ := (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the native comparison, with no common resolution required. -/
theorem nativeHigherDirectImageIsoResolution_naturality (h : U ⟶ V) (i : ℕ)
    {M N : Modules (ofOver U)} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) :
    (toScheme V).map (((Modules.pushforward (ofOverMap h)).rightDerived i).map f) ≫
        (nativeHigherDirectImageIsoResolution h i N J).hom =
      (nativeHigherDirectImageIsoResolution h i M I).hom ≫
        (((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived i).map
          ((toScheme U).map f) := by
  exact comparison_naturality_comp
    (pushforwardDerivedPostcompIso_naturality h i f I J)
    (comparison_naturality_comp (pushforwardDerivedIso_hom_naturality h i f)
      (pushforwardDerivedPrecompIso_naturality h i f I J))

set_option backward.isDefEq.respectTransparency false in
/-- Changing the supplied resolution leaves the specified native comparison
unchanged, including its inverse. -/
theorem nativeHigherDirectImageIsoResolution_independent (h : U ⟶ V) (i : ℕ)
    (M : Modules (ofOver U)) (I J : InjectiveResolution M) :
    nativeHigherDirectImageIsoResolution h i M I =
      nativeHigherDirectImageIsoResolution h i M J := by
  apply Iso.ext
  have hn := (nativeHigherDirectImageIsoResolution_naturality h i (𝟙 M) I J).symm
  erw [(toScheme U).map_id,
    (((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived i).map_id,
    ((Modules.pushforward (ofOverMap h)).rightDerived i).map_id,
    (toScheme V).map_id, Category.id_comp, Category.comp_id] at hn
  exact hn

/-- Native comparison with its canonical injective resolution. All comparison
maps still come from the chart isomorphism and homology. -/
def nativeHigherDirectImageIso (h : U ⟶ V) (i : ℕ) (M : Modules (ofOver U)) :=
  nativeHigherDirectImageIsoResolution h i M (injectiveResolution M)

/-- Naturality of the canonical native comparison in its coefficient module. -/
theorem nativeHigherDirectImageIso_naturality (h : U ⟶ V) (i : ℕ)
    {M N : Modules (ofOver U)} (f : M ⟶ N) :
    (toScheme V).map (((Modules.pushforward (ofOverMap h)).rightDerived i).map f) ≫
        (nativeHigherDirectImageIso h i N).hom =
      (nativeHigherDirectImageIso h i M).hom ≫
        (((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived i).map
          ((toScheme U).map f) :=
  nativeHigherDirectImageIsoResolution_naturality h i f _ _

/-- The native comparison as a natural isomorphism of the existing derived
functors. Its components are the specified chart and homology comparisons. -/
def nativeHigherDirectImageNatIso (h : U ⟶ V) (i : ℕ) :
    (Modules.pushforward (ofOverMap h)).rightDerived i ⋙ toScheme V ≅
      toScheme U ⋙ ((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived i :=
  NatIso.ofComponents (nativeHigherDirectImageIso h i)
    (fun f ↦ nativeHigherDirectImageIso_naturality h i f)

/-- The default resolution can be replaced by any supplied resolution. -/
theorem nativeHigherDirectImageIso_eq_resolution (h : U ⟶ V) (i : ℕ)
    (M : Modules (ofOver U)) (I : InjectiveResolution M) :
    nativeHigherDirectImageIso h i M = nativeHigherDirectImageIsoResolution h i M I :=
  nativeHigherDirectImageIsoResolution_independent h i M _ I

/-- Chart restriction identifies the structure module with the scheme
structure module by the identity on every section and scalar. -/
def structureModuleIso (U : Over S) :
    (toScheme U).obj (SheafOfModules.unit (structureSheaf (ofOver U))) ≅
      SheafOfModules.unit (Scheme.Etale.Small.structureSheaf U.left) := Iso.refl _

@[simp]
theorem structureModuleIso_hom_app (U : Over S) (A : U.left.Etaleᵒᵖ)
    (x : ((toScheme U).obj (SheafOfModules.unit (structureSheaf (ofOver U)))).val.obj A) :
    (structureModuleIso U).hom.val.app A x = x := rfl

/-- The native algebraic-space `R¹` in scheme-chart coordinates. The scheme
input is displayed explicitly as restriction of the native structure module. -/
def nativeHigherDirectImageOneChartIso (h : U ⟶ V) :
    (toScheme V).obj (AlgebraicSpace.higherDirectImageOne (ofOverMap h)) ≅
      (((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived 1).obj
        ((toScheme U).obj (SheafOfModules.unit (structureSheaf (ofOver U)))) :=
  nativeHigherDirectImageIso h 1 (SheafOfModules.unit (structureSheaf (ofOver U)))

/-- Native `R¹` compared with the right-derived direct image of the actual
scheme structure module, in the native section universe. -/
def nativeHigherDirectImageOneSchemeIso (h : U ⟶ V) :
    (toScheme V).obj (AlgebraicSpace.higherDirectImageOne (ofOverMap h)) ≅
      (((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived 1).obj
        (SheafOfModules.unit (Scheme.Etale.Small.structureSheaf U.left)) :=
  nativeHigherDirectImageOneChartIso h ≪≫
    (((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}).rightDerived 1).mapIso
      (structureModuleIso U)

/-- Carrier enlargement of the native comparison, computed on the supplied
resolution and its actual restriction to the scheme charts. -/
def nativeCarrierHigherDirectImageIsoResolution (h : U ⟶ V) (i : ℕ)
    (M : Modules (ofOver U)) (I : InjectiveResolution M) :
    (Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).obj
      ((toScheme V).obj (((Modules.pushforward (ofOverMap h)).rightDerived i).obj M)) ≅
    Scheme.Etale.Small.higherDirectImageModule h.left
      ((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift U.left).obj
        ((toScheme U).obj M)) i :=
  (Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).mapIso
      (nativeHigherDirectImageIsoResolution h i M I) ≪≫
    Scheme.Etale.Small.ModuleUniverseComparison.carrierHigherDirectImageIsoResolution
      h.left ((toScheme U).obj M) (toSchemeResolution U I) i

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the public-universe comparison, for any two supplied
resolutions and the actual map on scheme higher direct images. -/
theorem nativeCarrierHigherDirectImageIsoResolution_naturality (h : U ⟶ V) (i : ℕ)
    {M N : Modules (ofOver U)} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) :
    (Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).map
        ((toScheme V).map (((Modules.pushforward (ofOverMap h)).rightDerived i).map f)) ≫
        (nativeCarrierHigherDirectImageIsoResolution h i N J).hom =
      (nativeCarrierHigherDirectImageIsoResolution h i M I).hom ≫
        Scheme.Etale.Small.higherDirectImageModuleMap h.left
          ((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift U.left).map
            ((toScheme U).map f)) i := by
  let E := Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left
  have hn := congrArg E.map (nativeHigherDirectImageIsoResolution_naturality h i f I J)
  simp only [Functor.map_comp] at hn
  exact comparison_naturality_comp hn
    (Scheme.Etale.Small.ModuleUniverseComparison.carrierHigherDirectImageIsoResolution_naturality
      h.left ((toScheme U).map f) (toSchemeResolution U I) (toSchemeResolution U J) i)

/-- The native structure-module R¹ enters the fixed-coefficient carrier model.
This does not identify that model with the coefficient-lifted ringed site. -/
def nativeCarrierHigherDirectImageOneSchemeIso (h : U ⟶ V) :
    (Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).obj
      ((toScheme V).obj (AlgebraicSpace.higherDirectImageOne (ofOverMap h))) ≅
    Scheme.Etale.Small.higherDirectImageModule h.left
      ((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift U.left).obj
        (SheafOfModules.unit (Scheme.Etale.Small.structureSheaf U.left))) 1 :=
  (Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).mapIso
      (nativeHigherDirectImageOneSchemeIso h) ≪≫
    Scheme.Etale.Small.ModuleUniverseComparison.carrierHigherDirectImageIsoResolution
      h.left _ (injectiveResolution _) 1

/-- For quasi-coherent associated input, the native comparison reaches the
higher image of the carrier-lifted input. This is the input side of 071N;
comparison with the associated module of the scheme higher image is separate.
The counit is the fixed chart equivalence. -/
def nativeAssociatedCarrierHigherDirectImageIsoResolution (h : U ⟶ V) (i : ℕ)
    (F : U.left.Modules) [F.IsQuasicoherent]
    (I : InjectiveResolution ((fromScheme U).obj
      (Scheme.AssociatedModule.small .etale U.left F))) :
    (Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).obj
      ((toScheme V).obj (((Modules.pushforward (ofOverMap h)).rightDerived i).obj
        ((fromScheme U).obj (Scheme.AssociatedModule.small .etale U.left F)))) ≅
    Scheme.Etale.Small.higherDirectImageModule h.left
      (Scheme.AssociatedModule.smallCarrierUniverseLift .etale U.left F) i := by
  letI := Scheme.Etale.Small.moduleCatHasInjectiveResolutions U.left
  exact nativeCarrierHigherDirectImageIsoResolution h i _ I ≪≫
    ((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u + 1}.rightDerived i).mapIso
      ((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift U.left).mapIso
          ((equivalence U).counitIso.app (Scheme.AssociatedModule.small .etale U.left F)) ≪≫
        Scheme.Etale.Small.ModuleUniverseComparison.associatedCarrierIso U.left F)

/-- The native structure-module R¹ reaches the carrier-lifted associated
structure-module input of 071N. The output-side 071N comparison is separate. -/
def nativeCarrierHigherDirectImageOneAssociatedIso (h : U ⟶ V) :
    (Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).obj
      ((toScheme V).obj (AlgebraicSpace.higherDirectImageOne (ofOverMap h))) ≅
    Scheme.Etale.Small.higherDirectImageModule h.left
      (Scheme.AssociatedModule.smallCarrierUniverseLift .etale U.left
        (SheafOfModules.unit U.left.ringCatSheaf)) 1 := by
  letI := Scheme.Etale.Small.moduleCatHasInjectiveResolutions U.left
  exact nativeCarrierHigherDirectImageOneSchemeIso h ≪≫
    ((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u + 1}.rightDerived 1).mapIso
      (Scheme.Etale.Small.ModuleUniverseComparison.carrierUnitIso U.left)

/-- The same input comparison, calculated using a supplied resolution of the
native algebraic-space structure module and its transported chart resolution. -/
def nativeCarrierHigherDirectImageOneAssociatedIsoResolution (h : U ⟶ V)
    (I : InjectiveResolution (SheafOfModules.unit (structureSheaf (ofOver U)))) :
    (Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).obj
      ((toScheme V).obj (AlgebraicSpace.higherDirectImageOne (ofOverMap h))) ≅
    Scheme.Etale.Small.higherDirectImageModule h.left
      (Scheme.AssociatedModule.smallCarrierUniverseLift .etale U.left
        (SheafOfModules.unit U.left.ringCatSheaf)) 1 := by
  letI := Scheme.Etale.Small.moduleCatHasInjectiveResolutions U.left
  exact nativeCarrierHigherDirectImageIsoResolution h 1 _ I ≪≫
    ((Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u + 1}.rightDerived 1).mapIso
      ((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift U.left).mapIso
          (structureModuleIso U) ≪≫
        Scheme.Etale.Small.ModuleUniverseComparison.carrierUnitIso U.left)

/-! The following propositions expose the actual 071N output endpoint without
choosing an isomorphism from an `IsIsomorphic` witness.  The two coordinate
changes on the legacy side are supplied by the associated-module owner; the
native input coordinate is the explicit comparison immediately above. -/

/-- The native carrier `R¹` is isomorphic to the carrier lift of the native
scheme `R¹` on the target chart.  This is the output endpoint of 071N. -/
theorem nativeCarrierHigherDirectImageOneAssociatedTerminal_isomorphic
    (h : U ⟶ V) [AlgebraicGeometry.QuasiCompact h.left]
    [AlgebraicGeometry.QuasiSeparated h.left] :
    IsIsomorphic
      ((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).obj
        ((toScheme V).obj (AlgebraicSpace.higherDirectImageOne (ofOverMap h))))
      (Scheme.AssociatedModule.smallCarrierUniverseLift .etale V.left
        (RingedSpace.Hom.higherDirectImageModule h.left.toShHom
          (SheafOfModules.unit U.left.ringCatSheaf) 1)) := by
  obtain ⟨e⟩ :=
    Scheme.AssociatedModule.higherDirectImage_isomorphic_smallEtale
      h.left (SheafOfModules.unit U.left.ringCatSheaf) 1
  exact ⟨nativeCarrierHigherDirectImageOneAssociatedIso h ≪≫ e⟩

/-- The same 071N endpoint, with the supplied native injective resolution
exposed in the coordinate calculation. -/
theorem nativeCarrierHigherDirectImageOneAssociatedTerminalResolution_isomorphic
    (h : U ⟶ V)
    (I : InjectiveResolution (SheafOfModules.unit (structureSheaf (ofOver U))))
    [AlgebraicGeometry.QuasiCompact h.left]
    [AlgebraicGeometry.QuasiSeparated h.left] :
    IsIsomorphic
      ((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).obj
        ((toScheme V).obj (AlgebraicSpace.higherDirectImageOne (ofOverMap h))))
      (Scheme.AssociatedModule.smallCarrierUniverseLift .etale V.left
        (RingedSpace.Hom.higherDirectImageModule h.left.toShHom
          (SheafOfModules.unit U.left.ringCatSheaf) 1)) := by
  obtain ⟨e⟩ :=
    Scheme.AssociatedModule.higherDirectImage_isomorphic_smallEtale
      h.left (SheafOfModules.unit U.left.ringCatSheaf) 1
  exact ⟨nativeCarrierHigherDirectImageOneAssociatedIsoResolution h I ≪≫ e⟩

/-- The comparison morphism is the existing carrier R¹ comparison followed
by the derived image of the specified unit comparison. -/
@[simp] theorem nativeCarrierHigherDirectImageOneAssociatedIso_hom (h : U ⟶ V) :
    (nativeCarrierHigherDirectImageOneAssociatedIso h).hom =
      (nativeCarrierHigherDirectImageOneSchemeIso h).hom ≫
        Scheme.Etale.Small.higherDirectImageModuleMap h.left
          (Scheme.Etale.Small.ModuleUniverseComparison.carrierUnitIso U.left).hom 1 := rfl

/-- The R¹ comparison is compatible with restriction on the target charts. -/
theorem nativeCarrierHigherDirectImageOneAssociatedIso_hom_restrict (h : U ⟶ V)
    {A B : V.left.Etaleᵒᵖ} (a : A ⟶ B)
    (x : ((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).obj
      ((toScheme V).obj (AlgebraicSpace.higherDirectImageOne (ofOverMap h)))).val.obj A) :
    (nativeCarrierHigherDirectImageOneAssociatedIso h).hom.val.app B
        (((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift V.left).obj
          ((toScheme V).obj (AlgebraicSpace.higherDirectImageOne (ofOverMap h)))).val.map a x) =
      (Scheme.Etale.Small.higherDirectImageModule h.left
        (Scheme.AssociatedModule.smallCarrierUniverseLift .etale U.left
          (SheafOfModules.unit U.left.ringCatSheaf)) 1).val.map a
            ((nativeCarrierHigherDirectImageOneAssociatedIso h).hom.val.app A x) :=
  PresheafOfModules.naturality_apply
    (nativeCarrierHigherDirectImageOneAssociatedIso h).hom.val a x

/-- Supplied-resolution computation: no resolution or coordinate isomorphism
is selected from an existence proposition. -/
@[simp] theorem nativeCarrierHigherDirectImageOneAssociatedIsoResolution_hom (h : U ⟶ V)
    (I : InjectiveResolution (SheafOfModules.unit (structureSheaf (ofOver U)))) :
    (nativeCarrierHigherDirectImageOneAssociatedIsoResolution h I).hom =
      (nativeCarrierHigherDirectImageIsoResolution h 1 _ I).hom ≫
        Scheme.Etale.Small.higherDirectImageModuleMap h.left
          (((Scheme.Etale.Small.ModuleUniverseComparison.carrierLift U.left).mapIso
            (structureModuleIso U)).hom ≫
            (Scheme.Etale.Small.ModuleUniverseComparison.carrierUnitIso U.left).hom) 1 := rfl

end DerivedComparison

section PushforwardComposition

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

abbrev schemeChart (U : Over S) (A : U.left.Etale) := (schemeEtaleToSmallEtale U).obj A
abbrev pulledChart (h : U ⟶ V) (A : V.left.Etale) := schemeChart U ((Scheme.smallEtalePullback h.left).obj A)
/-- The actual scheme fibre-product projection, as a morphism over the fixed base. -/
def chartProjection (h : U ⟶ V) (A : V.left.Etale) : (pulledChart h A).left ⟶ (schemeChart V A).left :=
  Over.homMk (pullback.fst A.hom h.left) (by
    change pullback.fst A.hom h.left ≫ (A.hom ≫ V.hom) =
      pullback.snd A.hom h.left ≫ U.hom
    calc
      _ = (pullback.fst A.hom h.left ≫ A.hom) ≫ V.hom := (Category.assoc _ _ _).symm
      _ = (pullback.snd A.hom h.left ≫ h.left) ≫ V.hom :=
        congrArg (fun t ↦ t ≫ V.hom) (pullback.condition (f := A.hom) (g := h.left))
      _ = pullback.snd A.hom h.left ≫ (h.left ≫ V.hom) := Category.assoc _ _ _
      _ = _ := congrArg (fun t ↦ pullback.snd A.hom h.left ≫ t) h.w)
private theorem chartSquare (h : U ⟶ V) (A : V.left.Etale) :
    (pulledChart h A).hom ≫ ofOverMap h = ofOverMap (chartProjection h A) ≫ (schemeChart V A).hom := by
  change yoneda.map (schemeEtaleOverHom U ((Scheme.smallEtalePullback h.left).obj A)) ≫
      yoneda.map h = yoneda.map (chartProjection h A) ≫ yoneda.map (schemeEtaleOverHom V A)
  have hw : schemeEtaleOverHom U ((Scheme.smallEtalePullback h.left).obj A) ≫ h =
      chartProjection h A ≫ schemeEtaleOverHom V A := by
    apply Over.OverMorphism.ext
    exact (pullback.condition (f := A.hom) (g := h.left)).symm
  exact (yoneda.map_comp _ _).symm.trans
    ((congrArg yoneda.map hw).trans (yoneda.map_comp _ _))
/-- The chart map into the space fibre product is the lift of its two actual projections. -/
def chartArrow (h : U ⟶ V) (A : V.left.Etale) :
    (smallEtaleToSpaces (ofOver U)).obj (pulledChart h A) ⟶
      (etaleBaseChange (ofOverMap h)).obj (schemeChart V A) :=
  MorphismProperty.Over.homMk
    (pullback.lift (C := (Over S)ᵒᵖ ⥤ Type u)
      (f := homFunctor (ofOverMap h)) (g := homFunctor (schemeChart V A).hom)
      (pulledChart h A).hom (ofOverMap (chartProjection h A)) (chartSquare h A))
    (by
      change pullback.lift (C := (Over S)ᵒᵖ ⥤ Type u)
        (f := homFunctor (ofOverMap h)) (g := homFunctor (schemeChart V A).hom) _ _ _ ≫
          pullback.fst (homFunctor (ofOverMap h)) (homFunctor (schemeChart V A).hom) = _
      exact pullback.lift_fst _ _ _)
theorem chartArrow_snd (h : U ⟶ V) (A : V.left.Etale) :
    (chartArrow h A).left ≫ etaleBaseChangeSndNat (ofOverMap h) (schemeChart V A) =
      ofOverMap (chartProjection h A) := by
  change pullback.lift (C := (Over S)ᵒᵖ ⥤ Type u)
    (f := homFunctor (ofOverMap h)) (g := homFunctor (schemeChart V A).hom) _ _ _ ≫
      pullback.snd (homFunctor (ofOverMap h)) (homFunctor (schemeChart V A).hom) = _
  exact pullback.lift_snd _ _ _
private theorem chartProjection_comp {W : Over S} (h : U ⟶ V) (k : V ⟶ W) (A : W.left.Etale) :
    ((schemeEtaleToSmallEtale U).map
      ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
        h.left k.left).hom.app A)).left ≫
      chartProjection h ((Scheme.smallEtalePullback k.left).obj A) ≫ chartProjection k A =
    chartProjection (h ≫ k) A := by
  apply Over.OverMorphism.ext
  exact MorphismProperty.Over.pullbackComp_left_fst_fst
    (P := @AlgebraicGeometry.Etale) (Q := ⊤) h.left k.left A

private theorem baseInverse_fst {X Y : AlgebraicSpace S} (f : X ⟶ Y) (A : smallEtaleSite Y) :
    ((smallEtaleInclusion_comp_spacesEtalePullback f).inv.app A).left ≫
      pullback.fst A.hom f = etaleBaseChangeSndNat f A := by
  change pullback.lift (f := A.hom) (g := f) _ _ _ ≫ pullback.fst A.hom f = _
  exact pullback.lift_fst _ _ _
private theorem baseHom_snd {X Y : AlgebraicSpace S} (f : X ⟶ Y) (A : smallEtaleSite Y) :
    ((smallEtaleInclusion_comp_spacesEtalePullback f).hom.app A).left ≫
      etaleBaseChangeSndNat f A = homFunctor (pullback.fst A.hom f) := by
  change pullback.lift _ _ _ ≫ pullback.snd (homFunctor f) (homFunctor A.hom) = _
  exact pullback.lift_snd _ _ _
private theorem spacesPullback_map_fst {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {A B : spacesEtaleSite Y} (a : A ⟶ B) :
    ((spacesEtalePullback f).map a).left ≫ pullback.fst B.hom f =
      pullback.fst A.hom f ≫ a.left := by
  change pullback.lift (C := AlgebraicSpace S) (f := B.hom) (g := f) _ _ _ ≫
    pullback.fst B.hom f = _
  exact pullback.lift_fst _ _ _

private theorem compositionBase_snd {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (A : smallEtaleSite Z) :
    let G := (etaleBaseChange g).obj A
    let Φ := (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app A ≫
      (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj A) ≫
      (spacesEtalePullback f).map ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app A)
    Φ.left ≫ pullback.fst G.hom f ≫ etaleBaseChangeSndNat g A =
      etaleBaseChangeSndNat (f ≫ g) A := by
  let G := (etaleBaseChange g).obj A
  let J := (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app A
  let B := (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces Z).obj A)
  let K := (smallEtaleInclusion_comp_spacesEtalePullback g).hom.app A
  change J.left ≫ B.left ≫ ((spacesEtalePullback f).map K).left ≫
    pullback.fst G.hom f ≫ etaleBaseChangeSndNat g A = _
  have h1 := congrArg (fun t ↦ J.left ≫ B.left ≫ t ≫ etaleBaseChangeSndNat g A)
    (spacesPullback_map_fst f K)
  have h2 := congrArg (fun t ↦ J.left ≫ B.left ≫
    pullback.fst (pullback.snd A.hom g) f ≫ t) (baseHom_snd g A)
  have h3 := congrArg (fun t ↦ J.left ≫ t)
    (MorphismProperty.Over.pullbackComp_left_fst_fst
      (P := @AlgebraicSpace.Etale S) (Q := ⊤) f g ((smallEtaleToSpaces Z).obj A))
  exact h1.trans (h2.trans (h3.trans (baseInverse_fst (f ≫ g) A)))

private theorem chartArrow_comp {W : Over S} (h : U ⟶ V) (k : V ⟶ W) (A : W.left.Etale) :
    let f := ofOverMap h
    let g := ofOverMap k
    let D := (schemeEtaleToSmallEtale U).map
      ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
        h.left k.left).hom.app A)
    chartArrow (h ≫ k) A ≫ (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app (schemeChart W A) ≫
        (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces (ofOver W)).obj (schemeChart W A)) ≫
        (spacesEtalePullback f).map
          ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app (schemeChart W A)) =
      (smallEtaleToSpaces (ofOver U)).map D ≫
        chartArrow h ((Scheme.smallEtalePullback k.left).obj A) ≫
        (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app (pulledChart k A) ≫
        (spacesEtalePullback f).map (chartArrow k A) := by
  let f := ofOverMap h
  let g := ofOverMap k
  let G := (etaleBaseChange g).obj (schemeChart W A)
  let D := (schemeEtaleToSmallEtale U).map
    ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
      h.left k.left).hom.app A)
  let I := (smallEtaleToSpaces (ofOver U)).map D
  let B := chartArrow h ((Scheme.smallEtalePullback k.left).obj A)
  let K := chartArrow k A
  let J := (smallEtaleInclusion_comp_spacesEtalePullback f).inv.app (pulledChart k A)
  let aL := chartArrow (h ≫ k) A ≫
    (smallEtaleInclusion_comp_spacesEtalePullback (f ≫ g)).inv.app (schemeChart W A) ≫
      (spacesEtalePullbackComp f g).hom.app ((smallEtaleToSpaces (ofOver W)).obj (schemeChart W A)) ≫
      (spacesEtalePullback f).map
        ((smallEtaleInclusion_comp_spacesEtalePullback g).hom.app (schemeChart W A))
  let aR := I ≫ B ≫ J ≫ (spacesEtalePullback f).map K
  change aL = aR
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext (C := AlgebraicSpace S) (f := G.hom) (g := f)
  · apply pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
      (f := homFunctor g) (g := homFunctor (schemeChart W A).hom)
    · change (aL.left ≫ pullback.fst G.hom f) ≫ G.hom =
        (aR.left ≫ pullback.fst G.hom f) ≫ G.hom
      have hc := pullback.condition (C := AlgebraicSpace S) (f := G.hom) (g := f)
      calc
        _ = aL.left ≫ (pullback.fst G.hom f ≫ G.hom) := Category.assoc _ _ _
        _ = aL.left ≫ (pullback.snd G.hom f ≫ f) := congrArg (fun t ↦ aL.left ≫ t) hc
        _ = (aL.left ≫ pullback.snd G.hom f) ≫ f := (Category.assoc _ _ _).symm
        _ = (aR.left ≫ pullback.snd G.hom f) ≫ f :=
          congrArg (fun t ↦ t ≫ f) (aL.w.trans aR.w.symm)
        _ = aR.left ≫ (pullback.snd G.hom f ≫ f) := Category.assoc _ _ _
        _ = aR.left ≫ (pullback.fst G.hom f ≫ G.hom) :=
          congrArg (fun t ↦ aR.left ≫ t) hc.symm
        _ = _ := (Category.assoc _ _ _).symm
    · have hl : aL.left ≫ pullback.fst G.hom f ≫ etaleBaseChangeSndNat g (schemeChart W A) =
          ofOverMap (chartProjection (h ≫ k) A) := by
        have h1 := congrArg (fun t ↦ (chartArrow (h ≫ k) A).left ≫ t)
          (compositionBase_snd f g (schemeChart W A))
        exact h1.trans (chartArrow_snd (h ≫ k) A)
      have hr : aR.left ≫ pullback.fst G.hom f ≫ etaleBaseChangeSndNat g (schemeChart W A) =
          ofOverMap (chartProjection (h ≫ k) A) := by
        have h1 := congrArg (fun t ↦ I.left ≫ B.left ≫ J.left ≫ t ≫
          etaleBaseChangeSndNat g (schemeChart W A)) (spacesPullback_map_fst f K)
        have h2 := congrArg (fun t ↦ I.left ≫ B.left ≫ t ≫ K.left ≫
          etaleBaseChangeSndNat g (schemeChart W A)) (baseInverse_fst f (pulledChart k A))
        have h3 := congrArg (fun t ↦ I.left ≫ B.left ≫
          etaleBaseChangeSndNat f (pulledChart k A) ≫ t) (chartArrow_snd k A)
        have h4 := congrArg (fun t ↦ I.left ≫ t ≫ ofOverMap (chartProjection k A))
          (chartArrow_snd h ((Scheme.smallEtalePullback k.left).obj A))
        have h5 : I.left ≫ ofOverMap (chartProjection h ((Scheme.smallEtalePullback k.left).obj A)) ≫
            ofOverMap (chartProjection k A) = ofOverMap (chartProjection (h ≫ k) A) := by
          change yoneda.map D.left ≫
            yoneda.map (chartProjection h ((Scheme.smallEtalePullback k.left).obj A)) ≫
            yoneda.map (chartProjection k A) = _
          calc
            _ = yoneda.map D.left ≫
                yoneda.map (chartProjection h ((Scheme.smallEtalePullback k.left).obj A) ≫ chartProjection k A) :=
              congrArg (fun t ↦ yoneda.map D.left ≫ t)
                (yoneda.map_comp (chartProjection h ((Scheme.smallEtalePullback k.left).obj A))
                  (chartProjection k A)).symm
            _ = yoneda.map (D.left ≫
                chartProjection h ((Scheme.smallEtalePullback k.left).obj A) ≫ chartProjection k A) :=
              (yoneda.map_comp _ _).symm
            _ = _ := congrArg yoneda.map (chartProjection_comp h k A)
        exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
      exact hl.trans hr.symm
  · exact aL.w.trans aR.w.symm

/-- The prescribed module comparison evaluates on the actual scheme fibre-product chart. -/
theorem pushforwardIso_hom_app (h : U ⟶ V) (M : Modules (ofOver U))
    (A : V.left.Etale)
    (s : ((Modules.pushforward (ofOverMap h) ⋙ toScheme V).obj M).val.obj (op A)) :
    (((pushforwardIso h).hom.app M).val.app (op A)) s =
      EtaleTopos.extensionEvaluation (ofOver U)
        ((Sheaf.InternalModule.ToInternal.underlying (structureSheaf (ofOver U))).obj M)
        (chartArrow h A) s := by
  let ho := (pushforwardIso_laws h).1
  let hc := ((pushforwardIso_laws h).2 ho).1
  let hn : pullbackBaseNaturality h ho hc := (((pushforwardIso_laws h).2 ho).2 hc).1
  let d := (pullbackBaseIso h ho hc hn).inv.app A
  let i := smallPullbackSpaceIso h (schemeChart V A)
  change M.val.map d.op
    (((ofOverPushforwardHom h M).val.app (op (schemeChart V A))) s) = _
  rw [comparisonHom_app]
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf (ofOver U))).obj M
  change Q.obj.map d.op (EtaleTopos.extensionEvaluation (ofOver U) Q i.hom s) = _
  have hdata : d.left ≫ smallPullbackSndOver h (schemeChart V A) = chartProjection h A := by
    apply Over.OverMorphism.ext
    change (pullbackChartIso h A).inv ≫
      pullback.snd h.left (overHomOf (schemeChart V A).hom).left = pullback.fst A.hom h.left
    simp [pullbackChartIso, Category.assoc, pullback.map]
    erw [pullback.lift_snd, pullbackSymmetry_inv_comp_snd]
  have hi : (smallEtaleToSpaces (ofOver U)).map d ≫ i.hom = chartArrow h A := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
      (f := homFunctor (ofOverMap h)) (g := homFunctor (schemeChart V A).hom)
    · exact (((smallEtaleToSpaces (ofOver U)).map d ≫ i.hom).w).trans (chartArrow h A).w.symm
    · change ofOverMap d.left ≫ (smallPullbackToSpace h (schemeChart V A) ≫
        etaleBaseChangeSndNat (ofOverMap h) (schemeChart V A)) = _
      calc
        _ = ofOverMap d.left ≫ ofOverMap (smallPullbackSndOver h (schemeChart V A)) :=
          congrArg (fun t ↦ ofOverMap d.left ≫ t) (smallPullbackToSpace_snd h (schemeChart V A))
        _ = ofOverMap (d.left ≫ smallPullbackSndOver h (schemeChart V A)) :=
          (yoneda.map_comp _ _).symm
        _ = ofOverMap (chartProjection h A) := congrArg ofOverMap hdata
        _ = _ := (chartArrow_snd h A).symm
  exact (congrArg (fun t ↦ t s) (extensionEvaluation_restrict (ofOver U) Q i.hom d)).trans
    (congrArg (fun t ↦ EtaleTopos.extensionEvaluation (ofOver U) Q t s) hi)

end PushforwardComposition

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Direct-image chart comparison respects the canonical composition comparisons. -/
theorem pushforwardIso_comp {W : Over S} (h : U ⟶ V) (k : V ⟶ W) :
    (Functor.associator (Modules.pushforward (ofOverMap h))
        (Modules.pushforward (ofOverMap k)) (toScheme W)).symm ≪≫
      isoWhiskerRight
        (Modules.pushforwardComp (ofOverMap h) (ofOverMap k) ≪≫
          eqToIso (congrArg Modules.pushforward ((ofOverFunctor S).map_comp h k).symm))
        (toScheme W) ≪≫ pushforwardIso (h ≫ k) =
    isoWhiskerLeft (Modules.pushforward (ofOverMap h)) (pushforwardIso k) ≪≫
      (Functor.associator (Modules.pushforward (ofOverMap h)) (toScheme V)
        (Scheme.Etale.Small.ringedHom k.left).modulePushforward.{u}).symm ≪≫
      isoWhiskerRight (pushforwardIso h)
        (Scheme.Etale.Small.ringedHom k.left).modulePushforward.{u} ≪≫
      Functor.associator (toScheme U)
        (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u}
        (Scheme.Etale.Small.ringedHom k.left).modulePushforward.{u} ≪≫
      isoWhiskerLeft (toScheme U) (Scheme.Etale.Small.modulePushforwardCompIso h.left k.left) := by
  ext M A s
  let f := ofOverMap h
  let g := ofOverMap k
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf (ofOver U))).obj M
  let D := (schemeEtaleToSmallEtale U).map
    ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤)
      h.left k.left).hom.app A.unop)
  change (((pushforwardIso (h ≫ k)).hom.app M).val.app A)
      ((((Modules.pushforwardComp f g).hom.app M).val.app (op (schemeChart W A.unop))) s) =
    M.val.map D.op
      ((((pushforwardIso h).hom.app M).val.app
          (op ((Scheme.smallEtalePullback k.left).obj A.unop)))
        ((((pushforwardIso k).hom.app ((Modules.pushforward f).obj M)).val.app A) s))
  rw [Modules.pushforwardComp_hom_app, pushforwardIso_hom_app,
    pushforwardIso_hom_app, pushforwardIso_hom_app]
  change EtaleTopos.extensionEvaluation (ofOver U) Q (chartArrow (h ≫ k) A.unop)
      (((Modules.typePushforwardComp f g).hom.app Q).hom.app (op (schemeChart W A.unop)) s) =
    Q.obj.map D.op
      (EtaleTopos.extensionEvaluation (ofOver U) Q
        (chartArrow h ((Scheme.smallEtalePullback k.left).obj A.unop))
        (EtaleTopos.extensionEvaluation (ofOver V) ((typePushforward f).obj Q)
          (chartArrow k A.unop) s))
  have he := Modules.typePushforwardComp_evaluation f g Q (schemeChart W A.unop)
    (chartArrow k A.unop)
    ((smallEtaleToSpaces (ofOver U)).map D ≫
      chartArrow h ((Scheme.smallEtalePullback k.left).obj A.unop))
    (chartArrow (h ≫ k) A.unop) (chartArrow_comp h k A.unop)
  exact (congrArg (fun t ↦ t s) he).trans
    (congrArg (fun t ↦ t
      (EtaleTopos.extensionEvaluation (ofOver V) ((typePushforward f).obj Q)
        (chartArrow k A.unop) s))
      (extensionEvaluation_restrict (ofOver U) Q
        (chartArrow h ((Scheme.smallEtalePullback k.left).obj A.unop)) D)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Direct-image chart comparison respects the canonical identity comparisons. -/
theorem pushforwardIso_id :
    pushforwardIso (𝟙 U) ≪≫
      isoWhiskerLeft (toScheme U) (Scheme.Etale.Small.modulePushforwardIdIso U.left) ≪≫
      Functor.rightUnitor (toScheme U) =
    isoWhiskerRight
      (eqToIso (congrArg Modules.pushforward ((ofOverFunctor S).map_id U)) ≪≫
        Modules.pushforwardId (ofOver U)) (toScheme U) ≪≫
      Functor.leftUnitor (toScheme U) := by
  ext M A s
  let ho := (pushforwardIso_laws (𝟙 U)).1
  let hc := ((pushforwardIso_laws (𝟙 U)).2 ho).1
  let hn : pullbackBaseNaturality (𝟙 U) ho hc :=
    (((pushforwardIso_laws (𝟙 U)).2 ho).2 hc).1
  change M.val.map (((schemeEtaleToSmallEtale U).map
      ((Scheme.Etale.Small.ringedBaseIdIso U.left).inv.app A.unop))).op
    (M.val.map ((pullbackBaseIso (𝟙 U) ho hc hn).inv.app A.unop).op
      (((ofOverPushforwardHom (𝟙 U) M).val.app
        (op ((schemeEtaleToSmallEtale U).obj A.unop))) s)) =
    (((Modules.pushforwardId (ofOver U)).hom.app M).val.app
      (op ((schemeEtaleToSmallEtale U).obj A.unop))) s
  rw [Modules.pushforwardId_hom_app, Modules.typePushforwardId_hom_app, comparisonHom_app]
  let X := ofOver U
  let Q := (Sheaf.InternalModule.ToInternal.underlying (structureSheaf X)).obj M
  let b : (schemeEtaleToSmallEtale U).obj A.unop ⟶ (rightRinged (𝟙 U)).base.obj A.unop :=
    (schemeEtaleToSmallEtale U).map
      ((Scheme.Etale.Small.ringedBaseIdIso U.left).inv.app A.unop)
  let d := (pullbackBaseIso (𝟙 U) ho hc hn).inv.app A.unop
  let i := smallPullbackSpaceIso (𝟙 U) ((schemeEtaleToSmallEtale U).obj A.unop)
  change Q.obj.map b.op (Q.obj.map d.op
      (EtaleTopos.extensionEvaluation X Q i.hom s)) =
    EtaleTopos.extensionEvaluation X Q
      ((Modules.spacesEtalePullbackId X).inv.app
          ((smallEtaleToSpaces X).obj ((schemeEtaleToSmallEtale U).obj A.unop)) ≫
        (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X)).hom.app
          ((schemeEtaleToSmallEtale U).obj A.unop)) s
  calc
    _ = Q.obj.map b.op (EtaleTopos.extensionEvaluation X Q
        ((smallEtaleToSpaces X).map d ≫ i.hom) s) :=
      congrArg (Q.obj.map b.op)
        (congrArg (fun t ↦ t s) (extensionEvaluation_restrict X Q i.hom d))
    _ = EtaleTopos.extensionEvaluation X Q
        ((smallEtaleToSpaces X).map b ≫ (smallEtaleToSpaces X).map d ≫ i.hom) s :=
      congrArg (fun t ↦ t s)
        (extensionEvaluation_restrict X Q ((smallEtaleToSpaces X).map d ≫ i.hom) b)
    _ = _ := by
      let C := (schemeEtaleToSmallEtale U).obj A.unop
      let aL : (smallEtaleToSpaces X).obj C ⟶ (etaleBaseChange (𝟙 X)).obj C :=
        (smallEtaleToSpaces X).map b ≫ (smallEtaleToSpaces X).map d ≫ i.hom
      let aR : (smallEtaleToSpaces X).obj C ⟶ (etaleBaseChange (𝟙 X)).obj C :=
        (Modules.spacesEtalePullbackId X).inv.app ((smallEtaleToSpaces X).obj C) ≫
          (smallEtaleInclusion_comp_spacesEtalePullback (𝟙 X)).hom.app C
      change EtaleTopos.extensionEvaluation X Q aL s =
        EtaleTopos.extensionEvaluation X Q aR s
      apply congrArg (fun a ↦ EtaleTopos.extensionEvaluation X Q a s)
      apply MorphismProperty.Over.Hom.ext
      apply pullback.hom_ext (f := homFunctor (𝟙 X)) (g := homFunctor C.hom)
      · exact aL.w.trans aR.w.symm
      · have hr : aR.left ≫ etaleBaseChangeSndNat (𝟙 X) C = 𝟙 _ := by
          change homFunctor (pullback.lift (f := C.hom) (g := 𝟙 X)
              (𝟙 (ofOver C.left)) C.hom _) ≫
            pullback.lift (f := homFunctor (𝟙 X)) (g := homFunctor C.hom)
              (homFunctor (pullback.snd C.hom (𝟙 X)))
              (homFunctor (pullback.fst C.hom (𝟙 X))) _ ≫
                pullback.snd (homFunctor (𝟙 X)) (homFunctor C.hom) = _
          erw [pullback.lift_snd]
          change pullback.lift (f := C.hom) (g := 𝟙 X)
            (𝟙 (ofOver C.left)) C.hom _ ≫ pullback.fst C.hom (𝟙 X) = 𝟙 _
          exact pullback.lift_fst _ _ _
        have hdata : b.left ≫ d.left ≫ smallPullbackSndOver (𝟙 U) C = 𝟙 C.left := by
          apply Over.OverMorphism.ext
          change pullback.lift (𝟙 A.unop.left) A.unop.hom _ ≫
            (pullbackChartIso (𝟙 U) A.unop).inv ≫
              pullback.snd (𝟙 U.left) (overHomOf C.hom).left = 𝟙 _
          simp [pullbackChartIso, Category.assoc, pullback.map,
            pullback.lift_fst, pullback.lift_snd]
          erw [pullback.lift_snd, pullbackSymmetry_inv_comp_snd]
          exact pullback.lift_fst _ _ _
        have hl : aL.left ≫ etaleBaseChangeSndNat (𝟙 X) C = 𝟙 _ := by
          change homFunctor (ofOverMap b.left) ≫ homFunctor (ofOverMap d.left) ≫
            (smallPullbackToSpace (𝟙 U) C ≫
              etaleBaseChangeSndNat (ofOverMap (𝟙 U)) C) = _
          calc
            _ = yoneda.map b.left ≫ yoneda.map d.left ≫
                yoneda.map (smallPullbackSndOver (𝟙 U) C) :=
              congrArg (fun t ↦ homFunctor (ofOverMap b.left) ≫
                homFunctor (ofOverMap d.left) ≫ t) (smallPullbackToSpace_snd (𝟙 U) C)
            _ = yoneda.map b.left ≫
                yoneda.map (d.left ≫ smallPullbackSndOver (𝟙 U) C) :=
              congrArg (fun t ↦ yoneda.map b.left ≫ t)
                (yoneda.map_comp d.left (smallPullbackSndOver (𝟙 U) C)).symm
            _ = yoneda.map (b.left ≫ d.left ≫ smallPullbackSndOver (𝟙 U) C) :=
              (yoneda.map_comp b.left (d.left ≫ smallPullbackSndOver (𝟙 U) C)).symm
            _ = yoneda.map (𝟙 C.left) := congrArg yoneda.map hdata
            _ = _ := yoneda.map_id C.left
        exact hl.trans hr.symm

/-- The adjunction for extension to represented schemes followed by algebraic-space pullback. -/
def spacePullbackAdjunction (h : U ⟶ V) :
    fromScheme V ⋙ Modules.pullback (ofOverMap h) ⊣
      Modules.pushforward (ofOverMap h) ⋙ toScheme V :=
  (equivalence V).symm.toAdjunction.comp (Modules.pullbackPushforwardAdjunction (ofOverMap h))

/-- The adjunction for scheme pullback followed by recovered-chart extension. -/
def schemePullbackAdjunction (h : U ⟶ V) :
    (Scheme.Etale.Small.ringedHom h.left).modulePullback.{u} ⋙ fromScheme U ⊣
      toScheme U ⋙ (Scheme.Etale.Small.ringedHom h.left).modulePushforward.{u} :=
  (RingedSite.Hom.modulePullbackPushforwardAdjunction
    (Scheme.Etale.Small.ringedHom h.left)).comp (equivalence U).symm.toAdjunction

/-- Recovered-chart extension commutes with module pullback by the unique
left-adjoint comparison induced by the actual direct-image square. -/
def pullbackIso (h : U ⟶ V) :
    fromScheme V ⋙ Modules.pullback (ofOverMap h) ≅
      (Scheme.Etale.Small.ringedHom h.left).modulePullback.{u} ⋙ fromScheme U :=
  Adjunction.leftAdjointUniq
    ((spacePullbackAdjunction h).ofNatIsoRight (pushforwardIso h))
    (schemePullbackAdjunction h)

/-- The inverse-image comparison is the adjoint mate of the specified
direct-image comparison, on every module morphism. -/
theorem pullbackIso_laws (h : U ⟶ V)
    (M : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite V.left))
    (N : Modules (ofOver U))
    (a : ((Scheme.Etale.Small.ringedHom h.left).modulePullback.{u} ⋙
      fromScheme U).obj M ⟶ N) :
    (spacePullbackAdjunction h).homEquiv M N ((pullbackIso h).hom.app M ≫ a) =
      (schemePullbackAdjunction h).homEquiv M N a ≫ (pushforwardIso h).inv.app N := by
  let adj := (spacePullbackAdjunction h).ofNatIsoRight (pushforwardIso h)
  have hm : adj.homEquiv M N ((pullbackIso h).hom.app M ≫ a) =
      (schemePullbackAdjunction h).homEquiv M N a := by
    rw [adj.homEquiv_naturality_right]
    change adj.homEquiv M _ ((adj.leftAdjointUniq
      (schemePullbackAdjunction h)).hom.app M) ≫ _ = _
    rw [adj.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
    rfl
  rw [Adjunction.homEquiv_ofNatIsoRight_apply] at hm
  apply (cancel_mono ((pushforwardIso h).hom.app N)).1
  simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using hm

set_option backward.isDefEq.respectTransparency false in
/-- The specified comparison is the transpose of the scheme unit followed by
inverse direct-image comparison. This also determines its section maps. -/
theorem pullbackIso_hom_app (h : U ⟶ V)
    (M : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite V.left)) :
    (pullbackIso h).hom.app M =
      ((spacePullbackAdjunction h).homEquiv M _).symm
        ((schemePullbackAdjunction h).unit.app M ≫
          (pushforwardIso h).inv.app _) := by
  have hm := pullbackIso_laws h M _ (𝟙 _)
  rw [Category.comp_id, Adjunction.homEquiv_id] at hm
  simpa only [Equiv.symm_apply_apply] using
    congrArg ((spacePullbackAdjunction h).homEquiv M _).symm hm

/-- Recovered-chart extension acts on sections by the original scheme module map. -/
@[simp]
theorem fromScheme_map_app
    {M N : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite U.left)}
    (a : M ⟶ N) (A : smallEtaleSite (ofOver U))
    (s : ((fromScheme U).obj M).val.obj (op A)) :
    (((fromScheme U).map a).val.app (op A)) s =
      (a.val.app (op ((siteInverse U).obj A))) s := rfl

/-- Transposing after the comparison is computed using the two ordinary
pullback adjunctions and the represented-scheme equivalences. -/
theorem pullbackIso_homEquiv (h : U ⟶ V)
    (M : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite V.left))
    (N : Modules (ofOver U))
    (a : ((Scheme.Etale.Small.ringedHom h.left).modulePullback.{u} ⋙
      fromScheme U).obj M ⟶ N) :
    (equivalence V).symm.toAdjunction.homEquiv _ _
        ((Modules.pullbackPushforwardAdjunction (ofOverMap h)).homEquiv _ _
          ((pullbackIso h).hom.app M ≫ a)) =
      (RingedSite.Hom.modulePullbackPushforwardAdjunction
        (Scheme.Etale.Small.ringedHom h.left)).homEquiv _ _
          ((equivalence U).symm.toAdjunction.homEquiv _ _ a) ≫
        (pushforwardIso h).inv.app N :=
  pullbackIso_laws h M N a

set_option backward.isDefEq.respectTransparency false in
/-- Transposing through the inverse represented-scheme comparison uses the
space pullback transpose followed by the specified direct-image comparison. -/
theorem pullbackIso_inv_homEquiv (h : U ⟶ V)
    (M : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite V.left))
    (N : Modules (ofOver U))
    (b : (fromScheme V ⋙ Modules.pullback (ofOverMap h)).obj M ⟶ N) :
    (schemePullbackAdjunction h).homEquiv M N
        ((pullbackIso h).inv.app M ≫ b) =
      (spacePullbackAdjunction h).homEquiv M N b ≫
        (pushforwardIso h).hom.app N := by
  have hb := pullbackIso_laws h M N ((pullbackIso h).inv.app M ≫ b)
  have hc := congrArg (fun q ↦ q ≫ (pushforwardIso h).hom.app N) hb
  simpa only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app,
    Category.id_comp, Category.comp_id] using hc.symm

/-- Evaluating the transpose of the represented-scheme pullback comparison
uses the scheme transpose followed by the specified inverse pushforward map. -/
theorem pullbackIso_homEquiv_app (h : U ⟶ V)
    (M : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite V.left))
    (N : Modules (ofOver U))
    (a : ((Scheme.Etale.Small.ringedHom h.left).modulePullback.{u} ⋙
      fromScheme U).obj M ⟶ N)
    (W : V.left.Etale) (m : M.val.obj (op W)) :
    ((equivalence V).symm.toAdjunction.homEquiv _ _
      ((Modules.pullbackPushforwardAdjunction (ofOverMap h)).homEquiv _ _
        ((pullbackIso h).hom.app M ≫ a))).val.app (op W) m =
      ((pushforwardIso h).inv.app N).val.app (op W)
        (((RingedSite.Hom.modulePullbackPushforwardAdjunction
          (Scheme.Etale.Small.ringedHom h.left)).homEquiv _ _
            ((equivalence U).symm.toAdjunction.homEquiv _ _ a)).val.app (op W) m) :=
  congrArg (fun (k : M ⟶ _) => k.val.app (op W) m) (pullbackIso_homEquiv h M N a)

/-- The section formula for the represented-scheme mate, with both
adjunction units exposed. The chart-recovery unit is applied before the
scheme direct image, followed by the prescribed inverse pushforward map. -/
theorem pullbackIso_homEquiv_unit_app (h : U ⟶ V)
    (M : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite V.left))
    (N : Modules (ofOver U))
    (a : ((Scheme.Etale.Small.ringedHom h.left).modulePullback.{u} ⋙
      fromScheme U).obj M ⟶ N)
    (W : V.left.Etale) (m : M.val.obj (op W)) :
    ((equivalence V).symm.toAdjunction.homEquiv _ _
      ((Modules.pullbackPushforwardAdjunction (ofOverMap h)).homEquiv _ _
        ((pullbackIso h).hom.app M ≫ a))).val.app (op W) m =
      ((pushforwardIso h).inv.app N).val.app (op W)
        (((Scheme.Etale.Small.ringedHom h.left).modulePushforward.map
          (((equivalence U).symm.toAdjunction.unit.app
            ((Scheme.Etale.Small.ringedHom h.left).modulePullback.obj M)) ≫
              (toScheme U).map a)).val.app (op W)
                (((RingedSite.Hom.modulePullbackPushforwardAdjunction
                  (Scheme.Etale.Small.ringedHom h.left)).unit.app M).val.app (op W) m)) := by
  rw [pullbackIso_homEquiv_app]
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  rfl

/-- On sections, a scheme comparison following the pullback mate acts by
its original scheme-module map on the recovered chart. -/
theorem pullbackIso_comp_fromScheme_map_app (h : U ⟶ V)
    (M : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite V.left))
    {N : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite U.left)}
    (a : (Scheme.Etale.Small.ringedHom h.left).modulePullback.obj M ⟶ N)
    (A : smallEtaleSite (ofOver U))
    (s : ((fromScheme V ⋙ Modules.pullback (ofOverMap h)).obj M).val.obj (op A)) :
    (((pullbackIso h).hom.app M ≫ (fromScheme U).map a).val.app (op A)) s =
      (a.val.app (op ((siteInverse U).obj A)))
        ((((pullbackIso h).hom.app M).val.app (op A)) s) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A composite space pullback is transposed by the two ordinary Hom
equivalences and the inverse of the specified pushforward composition map.
No coherence of the represented-scheme comparison is needed for this rule. -/
theorem spacePullbackComp_homEquiv {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (N : X.Modules)
    (a : (Modules.pullback (f ≫ g)).obj M ⟶ N) :
    (Modules.pullbackPushforwardAdjunction g).homEquiv _ _
        ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          ((Modules.pullbackCompIso f g).hom.app M ≫ a)) =
      (Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv M N a ≫
        (Modules.pushforwardComp f g).inv.app N := by
  let adj := (Modules.pullbackPushforwardAdjunction g).comp
    (Modules.pullbackPushforwardAdjunction f)
  let adj' := Modules.pullbackPushforwardAdjunction (f ≫ g)
  have hu := CategoryTheory.unit_conjugateEquiv_symm adj' adj
    (Modules.pushforwardComp f g).inv M
  have hm : adj.homEquiv M _ ((Modules.pullbackCompIso f g).hom.app M) =
      adj'.unit.app M ≫ (Modules.pushforwardComp f g).inv.app _ := by
    rw [Adjunction.homEquiv_unit]
    exact hu.symm
  have hh : adj.homEquiv M N ((Modules.pullbackCompIso f g).hom.app M ≫ a) =
      adj'.homEquiv M N a ≫ (Modules.pushforwardComp f g).inv.app N := by
    rw [adj.homEquiv_naturality_right, hm, Category.assoc,
      ← (Modules.pushforwardComp f g).inv.naturality a,
      ← Category.assoc, ← Adjunction.homEquiv_unit]
  dsimp only [adj] at hh
  rw [Adjunction.comp_homEquiv] at hh
  exact hh

/-- Sections of the composite-pullback transpose are computed by the
ordinary transpose and the inverse pushforward composition comparison. -/
theorem spacePullbackComp_homEquiv_app {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (N : X.Modules)
    (a : (Modules.pullback (f ≫ g)).obj M ⟶ N)
    (W : smallEtaleSite Z) (m : M.val.obj (op W)) :
    ((Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        ((Modules.pullbackCompIso f g).hom.app M ≫ a))).val.app (op W) m =
      ((Modules.pushforwardComp f g).inv.app N).val.app (op W)
        (((Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv M N a).val.app (op W) m) :=
  congrArg (fun (k : M ⟶ _) => k.val.app (op W) m) (spacePullbackComp_homEquiv f g M N a)

section GeometricSquareCalculation

set_option backward.isDefEq.respectTransparency false in
/-- Transposing equality transport of a pullback transports the direct image
in the reverse direction. No choice of adjoint or comparison is involved. -/
theorem spacePullback_transport_homEquiv {X Y : AlgebraicSpace S}
    (f g : X ⟶ Y) (e : f = g) (M : Y.Modules) (N : X.Modules)
    (a : (Modules.pullback g).obj M ⟶ N) :
    (Modules.pullbackPushforwardAdjunction f).homEquiv M N
        ((eqToIso (congrArg (fun t : X ⟶ Y ↦ Modules.pullback t) e)).hom.app M ≫ a) =
      (Modules.pullbackPushforwardAdjunction g).homEquiv M N a ≫
        (eqToIso (congrArg (fun t : X ⟶ Y ↦ Modules.pushforward t) e)).inv.app N := by
  have ht := Adjunction.geometricMate_transport_homEquiv
    (C := Y.Modules) (D := X.Modules) (I := X ⟶ Y)
    (fun t : X ⟶ Y ↦ Modules.pullback t)
    (fun t : X ⟶ Y ↦ Modules.pushforward t)
    (fun t : X ⟶ Y ↦ Modules.pullbackPushforwardAdjunction t) e M N a
  exact ht

set_option backward.isDefEq.respectTransparency false in
/-- Reverse composition transposition is forced by forward transposition
and the inverse laws of the specified comparisons. -/
theorem spacePullbackComp_inv_homEquiv {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (N : X.Modules)
    (a : (Modules.pullback f).obj ((Modules.pullback g).obj M) ⟶ N) :
    (Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv M N
        ((Modules.pullbackCompIso f g).inv.app M ≫ a) =
      (Modules.pullbackPushforwardAdjunction g).homEquiv M ((Modules.pushforward f).obj N)
        ((Modules.pullbackPushforwardAdjunction f).homEquiv ((Modules.pullback g).obj M) N a) ≫
          (Modules.pushforwardComp f g).hom.app N := by
  exact Adjunction.geometricMate_comp_inv_homEquiv
    (Modules.pullbackPushforwardAdjunction g) (Modules.pullbackPushforwardAdjunction f)
    (Modules.pullbackPushforwardAdjunction (f ≫ g)) (Modules.pushforwardComp f g) M N a

section ChartSquare

-- Fix chart-space indices to `ofOver` before forming module objects. This keeps
-- comparison with `ofOverFunctor.obj` from reducing the concrete module models.
variable {A B : AlgebraicSpace S} (h : A ⟶ B)
    (U : smallEtaleSite A) (V : smallEtaleSite B) (k : U.left ⟶ V.left)
    (H : CategoryStruct.comp (X := ofOver U.left) (Y := A) (Z := B) U.hom h =
      CategoryStruct.comp (X := ofOver U.left) (Y := ofOver V.left) (Z := B)
        (ofOverMap k) V.hom)

/-- The two pullback paths around a specified geometric chart square.
All three factors are fixed by the square and the existing composition maps. -/
def chartSquarePullbackIso {A B : AlgebraicSpace S} (h : A ⟶ B)
    (U : smallEtaleSite A) (V : smallEtaleSite B) (k : U.left ⟶ V.left)
    (H : CategoryStruct.comp (X := ofOver U.left) (Y := A) (Z := B) U.hom h =
      CategoryStruct.comp (X := ofOver U.left) (Y := ofOver V.left) (Z := B)
        (ofOverMap k) V.hom) (M : B.Modules) :
    (Modules.pullback (X := ofOver U.left) (Y := A) U.hom).obj ((Modules.pullback h).obj M) ≅
      (Modules.pullback (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).obj ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M) :=
  Adjunction.geometricMate_squareIso
    (C := B.Modules) (D := A.Modules)
    (E := (ofOver U.left).Modules) (F := (ofOver V.left).Modules)
    (I := ofOver U.left ⟶ B)
    (F₁ := Modules.pullback h) (F₂ := Modules.pullback (X := ofOver U.left) (Y := A) U.hom)
    (F₃ := Modules.pullback (X := ofOver V.left) (Y := B) V.hom) (F₄ := Modules.pullback (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k))
    (G₁ := Modules.pushforward h) (G₂ := Modules.pushforward (X := ofOver U.left) (Y := A) U.hom)
    (G₃ := Modules.pushforward (X := ofOver V.left) (Y := B) V.hom) (G₄ := Modules.pushforward (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k))
    (Modules.pullbackPushforwardAdjunction h)
    (Modules.pullbackPushforwardAdjunction (X := ofOver U.left) (Y := A) U.hom)
    (Modules.pullbackPushforwardAdjunction (X := ofOver V.left) (Y := B) V.hom)
    (Modules.pullbackPushforwardAdjunction (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k))
    (fun t : ofOver U.left ⟶ B ↦ Modules.pullback t)
    (fun t : ofOver U.left ⟶ B ↦ Modules.pushforward t)
    (fun t : ofOver U.left ⟶ B ↦ Modules.pullbackPushforwardAdjunction t)
    H (Modules.pushforwardComp (X := ofOver U.left) (Y := A) (Z := B) U.hom h) (Modules.pushforwardComp (X := ofOver U.left) (Y := ofOver V.left) (Z := B) (ofOverMap k) V.hom) M

/-- Restrict an arbitrary module to the target scheme chart and extend it
back by the specified chart-recovery equivalence. -/
def chartRestrictionIso (M : B.Modules) :
    (Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M ≅
      (fromScheme V.left).obj ((toScheme V.left).obj ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M)) :=
  (equivalence V.left).unitIso.app ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M)

/-- Chart restriction on sections is restriction along the actual recovery
counit in the small étale site. -/
theorem chartRestrictionIso_hom_app (M : B.Modules)
    (R : smallEtaleSite (ofOver V.left))
    (s : ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M).val.obj (op R)) :
    (chartRestrictionIso V M).hom.val.app (op R) s =
      ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M).val.map
        ((siteEquivalence V.left).counitIso.hom.app R).op s := rfl

/-- The five fixed factors for a chart square: composition, equality
transport, inverse composition, chart restriction, and represented pullback. -/
def chartSquareIso (M : B.Modules) :
    (Modules.pullback (X := ofOver U.left) (Y := A) U.hom).obj ((Modules.pullback h).obj M) ≅
      (fromScheme U.left).obj
        ((Scheme.Etale.Small.ringedHom k.left).modulePullback.obj
          ((toScheme V.left).obj ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M))) :=
  chartSquarePullbackIso h U V k H M ≪≫
    (Modules.pullback (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).mapIso (chartRestrictionIso V M) ≪≫
      (pullbackIso k).app ((toScheme V.left).obj ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M))

/-- The section map of the five-factor comparison keeps the chart
restriction and represented pullback factors explicit. -/
theorem chartSquareIso_hom_app (M : B.Modules)
    (R : smallEtaleSite (ofOver U.left))
    (s : ((Modules.pullback (X := ofOver U.left) (Y := A) U.hom).obj ((Modules.pullback h).obj M)).val.obj (op R)) :
    (chartSquareIso h U V k H M).hom.val.app (op R) s =
      ((pullbackIso k).hom.app
        ((toScheme V.left).obj ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M))).val.app (op R)
        (((Modules.pullback (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).map (chartRestrictionIso V M).hom).val.app (op R)
          ((chartSquarePullbackIso h U V k H M).hom.val.app (op R) s)) := rfl

end ChartSquare

/-- The three specified geometric factors transpose to the reverse pushforward path.
This specializes the abstract square formula to the actual module adjunctions. -/
theorem chartSquarePullbackIso_homEquiv {A B : AlgebraicSpace S} (h : A ⟶ B)
    (U : smallEtaleSite A) (V : smallEtaleSite B) (k : U.left ⟶ V.left)
    (H : CategoryStruct.comp (X := ofOver U.left) (Y := A) (Z := B) U.hom h =
      CategoryStruct.comp (X := ofOver U.left) (Y := ofOver V.left) (Z := B)
        (ofOverMap k) V.hom) (M : B.Modules)
    (N : Modules (ofOver U.left))
    (a : (Modules.pullback (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).obj ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M) ⟶ N) :
    (Modules.pullbackPushforwardAdjunction h).homEquiv M ((Modules.pushforward (X := ofOver U.left) (Y := A) U.hom).obj N)
      ((Modules.pullbackPushforwardAdjunction (X := ofOver U.left) (Y := A) U.hom).homEquiv ((Modules.pullback h).obj M) N
        ((chartSquarePullbackIso h U V k H M).hom ≫ a)) =
      (Modules.pullbackPushforwardAdjunction (X := ofOver V.left) (Y := B) V.hom).homEquiv M ((Modules.pushforward (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).obj N)
        ((Modules.pullbackPushforwardAdjunction (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).homEquiv ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M) N a) ≫
      (Modules.pushforwardComp (X := ofOver U.left) (Y := ofOver V.left) (Z := B) (ofOverMap k) V.hom).hom.app N ≫
      (eqToIso (congrArg (fun t : ofOver U.left ⟶ B ↦ Modules.pushforward t) H)).inv.app N ≫
      (Modules.pushforwardComp (X := ofOver U.left) (Y := A) (Z := B) U.hom h).inv.app N := by
  have ht := Adjunction.geometricMate_squareIso_homEquiv
    (C := B.Modules) (D := A.Modules)
    (E := (ofOver U.left).Modules) (F := (ofOver V.left).Modules)
    (I := ofOver U.left ⟶ B)
    (F₁ := Modules.pullback h) (F₂ := Modules.pullback (X := ofOver U.left) (Y := A) U.hom)
    (F₃ := Modules.pullback (X := ofOver V.left) (Y := B) V.hom) (F₄ := Modules.pullback (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k))
    (G₁ := Modules.pushforward h) (G₂ := Modules.pushforward (X := ofOver U.left) (Y := A) U.hom)
    (G₃ := Modules.pushforward (X := ofOver V.left) (Y := B) V.hom) (G₄ := Modules.pushforward (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k))
    (Modules.pullbackPushforwardAdjunction h)
    (Modules.pullbackPushforwardAdjunction (X := ofOver U.left) (Y := A) U.hom)
    (Modules.pullbackPushforwardAdjunction (X := ofOver V.left) (Y := B) V.hom)
    (Modules.pullbackPushforwardAdjunction (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k))
    (fun t : ofOver U.left ⟶ B ↦ Modules.pullback t)
    (fun t : ofOver U.left ⟶ B ↦ Modules.pushforward t)
    (fun t : ofOver U.left ⟶ B ↦ Modules.pullbackPushforwardAdjunction t)
    H (Modules.pushforwardComp (X := ofOver U.left) (Y := A) (Z := B) U.hom h) (Modules.pushforwardComp (X := ofOver U.left) (Y := ofOver V.left) (Z := B) (ofOverMap k) V.hom) M N a
  exact ht

/-- At two actual chart coordinates, the square transpose is the single projection
at their canonical composite, transported along the given geometric square. -/
theorem chartSquarePullbackIso_homEquiv_projection {A B : AlgebraicSpace S}
    (h : A ⟶ B) (U : smallEtaleSite A) (V : smallEtaleSite B)
    (k : U.left ⟶ V.left) (H : CategoryStruct.comp (X := ofOver U.left) (Y := A) (Z := B) U.hom h =
      CategoryStruct.comp (X := ofOver U.left) (Y := ofOver V.left) (Z := B)
        (ofOverMap k) V.hom) (M : B.Modules)
    (N : Modules (ofOver U.left))
    (a : (Modules.pullback (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).obj ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M) ⟶ N)
    (W : smallEtaleSite B) (P : smallEtaleSite A)
    (R : smallEtaleSite (ofOver U.left))
    (b : (smallEtaleToSpaces A).obj P ⟶ (etaleBaseChange h).obj W)
    (c : (smallEtaleToSpaces (ofOver U.left)).obj R ⟶
      (etaleBaseChange (X := ofOver U.left) (Y := A) U.hom).obj P) (s : M.val.obj (op W)) :
    Modules.pushforwardSectionProjection (X := ofOver U.left) (Y := A) U.hom N P (StructuredArrow.mk (Y := op R) c.op)
      (Modules.pushforwardSectionProjection h ((Modules.pushforward (X := ofOver U.left) (Y := A) U.hom).obj N) W
        (StructuredArrow.mk (Y := op P) b.op)
        (((Modules.pullbackPushforwardAdjunction h).homEquiv M ((Modules.pushforward (X := ofOver U.left) (Y := A) U.hom).obj N)
          ((Modules.pullbackPushforwardAdjunction (X := ofOver U.left) (Y := A) U.hom).homEquiv ((Modules.pullback h).obj M) N
            ((chartSquarePullbackIso h U V k H M).hom ≫ a))).val.app (op W) s)) =
      Modules.pushforwardSectionProjection (X := ofOver U.left) (Y := B) (ofOverMap k ≫ V.hom) N W
        (StructuredArrow.mk (Y := op R)
          (Modules.pushforwardCompositeChart (X := ofOver U.left) (Y := A) (Z := B) U.hom h b c ≫
            eqToHom (congrArg (fun t ↦ (etaleBaseChange t).obj W) H)).op)
        (((Modules.pushforwardComp (X := ofOver U.left) (Y := ofOver V.left) (Z := B) (ofOverMap k) V.hom).hom.app N).val.app (op W)
          (((Modules.pullbackPushforwardAdjunction (X := ofOver V.left) (Y := B) V.hom).homEquiv M ((Modules.pushforward (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).obj N)
            ((Modules.pullbackPushforwardAdjunction (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).homEquiv ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M) N a)).val.app
              (op W) s)) := by
  have ht := congrArg (fun (q : M ⟶ (Modules.pushforward h).obj
      ((Modules.pushforward (X := ofOver U.left) (Y := A) U.hom).obj N)) ↦
    Modules.pushforwardSectionProjection (X := ofOver U.left) (Y := A) U.hom N P (StructuredArrow.mk (Y := op R) c.op)
      (Modules.pushforwardSectionProjection h ((Modules.pushforward (X := ofOver U.left) (Y := A) U.hom).obj N) W
        (StructuredArrow.mk (Y := op P) b.op) (q.val.app (op W) s)))
    (chartSquarePullbackIso_homEquiv h U V k H M N a)
  have hp := Modules.pushforwardComp_transport_inv_projection (X := ofOver U.left) (Y := A) (Z := B) U.hom h
    (ofOverMap k ≫ V.hom) H M N
    (Q := (Modules.pushforward (X := ofOver V.left) (Y := B) V.hom).obj ((Modules.pushforward (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).obj N))
    ((Modules.pullbackPushforwardAdjunction (X := ofOver V.left) (Y := B) V.hom).homEquiv M ((Modules.pushforward (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).obj N)
      ((Modules.pullbackPushforwardAdjunction (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).homEquiv ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M) N a))
    ((Modules.pushforwardComp (X := ofOver U.left) (Y := ofOver V.left) (Z := B) (ofOverMap k) V.hom).hom.app N) W b c s
  exact ht.trans hp

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse five-factor comparison is transposed by the reverse chart
restriction, the two ordinary pullback transposes, and the specified
represented-scheme comparison. -/
theorem chartSquareIso_inv_homEquiv {A B : AlgebraicSpace S}
    (h : A ⟶ B) (U : smallEtaleSite A) (V : smallEtaleSite B)
    (k : U.left ⟶ V.left)
    (H : CategoryStruct.comp (X := ofOver U.left) (Y := A) (Z := B) U.hom h =
      CategoryStruct.comp (X := ofOver U.left) (Y := ofOver V.left) (Z := B)
        (ofOverMap k) V.hom) (M : B.Modules)
    (N : Modules (ofOver U.left))
    (a : (Modules.pullback (X := ofOver U.left) (Y := A) U.hom).obj
      ((Modules.pullback h).obj M) ⟶ N) :
    (schemePullbackAdjunction k).homEquiv
        ((toScheme V.left).obj
          ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M)) N
        ((chartSquareIso h U V k H M).inv ≫ a) =
      (equivalence V.left).symm.toAdjunction.homEquiv
          ((toScheme V.left).obj
            ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M))
          ((Modules.pushforward (X := ofOver U.left) (Y := ofOver V.left)
            (ofOverMap k)).obj N)
        ((chartRestrictionIso V M).inv ≫
          ((Modules.pullbackPushforwardAdjunction
              (X := ofOver V.left) (Y := B) V.hom).homEquiv M
            ((Modules.pushforward (X := ofOver U.left) (Y := ofOver V.left)
              (ofOverMap k)).obj N)).symm
            ((Modules.pullbackPushforwardAdjunction h).homEquiv M
                ((Modules.pushforward (X := ofOver U.left) (Y := A) U.hom).obj N)
              ((Modules.pullbackPushforwardAdjunction
                  (X := ofOver U.left) (Y := A) U.hom).homEquiv
                ((Modules.pullback h).obj M) N a) ≫
              (Modules.pushforwardComp
                (X := ofOver U.left) (Y := A) (Z := B) U.hom h).hom.app N ≫
              (eqToIso (congrArg
                (fun t : ofOver U.left ⟶ B ↦ Modules.pushforward t) H)).hom.app N ≫
              (Modules.pushforwardComp
                (X := ofOver U.left) (Y := ofOver V.left) (Z := B)
                (ofOverMap k) V.hom).inv.app N)) ≫
        (pushforwardIso k).hom.app N := by
  have hc :
      (chartSquareIso h U V k H M).inv =
        ((pullbackIso k).inv.app
            ((toScheme V.left).obj
              ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M)) ≫
          (Modules.pullback (X := ofOver U.left) (Y := ofOver V.left)
            (ofOverMap k)).map (chartRestrictionIso V M).inv) ≫
          (chartSquarePullbackIso h U V k H M).inv := by
    rfl
  have h1 :
      (Modules.pullbackPushforwardAdjunction
          (X := ofOver V.left) (Y := B) V.hom).homEquiv M
          ((Modules.pushforward (X := ofOver U.left) (Y := ofOver V.left)
            (ofOverMap k)).obj N)
          ((Modules.pullbackPushforwardAdjunction
              (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).homEquiv
            ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M) N
            ((chartSquarePullbackIso h U V k H M).inv ≫ a)) =
        (Modules.pullbackPushforwardAdjunction h).homEquiv M
            ((Modules.pushforward (X := ofOver U.left) (Y := A) U.hom).obj N)
            ((Modules.pullbackPushforwardAdjunction
                (X := ofOver U.left) (Y := A) U.hom).homEquiv
              ((Modules.pullback h).obj M) N a) ≫
          (Modules.pushforwardComp
            (X := ofOver U.left) (Y := A) (Z := B) U.hom h).hom.app N ≫
          (eqToIso (congrArg
            (fun t : ofOver U.left ⟶ B ↦ Modules.pushforward t) H)).hom.app N ≫
          (Modules.pushforwardComp
            (X := ofOver U.left) (Y := ofOver V.left) (Z := B)
            (ofOverMap k) V.hom).inv.app N := by
    have ht := chartSquarePullbackIso_homEquiv h U V k H M N
      ((chartSquarePullbackIso h U V k H M).inv ≫ a)
    rw [Iso.hom_inv_id_assoc] at ht
    rw [ht]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
      Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have h2 :
      (Modules.pullbackPushforwardAdjunction
          (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).homEquiv
        ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M) N
        ((chartSquarePullbackIso h U V k H M).inv ≫ a) =
      ((Modules.pullbackPushforwardAdjunction
          (X := ofOver V.left) (Y := B) V.hom).homEquiv M
        ((Modules.pushforward (X := ofOver U.left) (Y := ofOver V.left)
          (ofOverMap k)).obj N)).symm
        ((Modules.pullbackPushforwardAdjunction h).homEquiv M
            ((Modules.pushforward (X := ofOver U.left) (Y := A) U.hom).obj N)
            ((Modules.pullbackPushforwardAdjunction
                (X := ofOver U.left) (Y := A) U.hom).homEquiv
              ((Modules.pullback h).obj M) N a) ≫
          (Modules.pushforwardComp
            (X := ofOver U.left) (Y := A) (Z := B) U.hom h).hom.app N ≫
          (eqToIso (congrArg
            (fun t : ofOver U.left ⟶ B ↦ Modules.pushforward t) H)).hom.app N ≫
          (Modules.pushforwardComp
            (X := ofOver U.left) (Y := ofOver V.left) (Z := B)
            (ofOverMap k) V.hom).inv.app N) := by
    rw [← h1, Equiv.symm_apply_apply]
  rw [hc]
  simp only [Category.assoc]
  rw [pullbackIso_inv_homEquiv k
    ((toScheme V.left).obj
      ((Modules.pullback (X := ofOver V.left) (Y := B) V.hom).obj M)) N]
  rw [spacePullbackAdjunction, Adjunction.comp_homEquiv]
  change (equivalence V.left).symm.toAdjunction.homEquiv _ _
      ((Modules.pullbackPushforwardAdjunction
          (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).homEquiv _ _
        ((Modules.pullback (X := ofOver U.left) (Y := ofOver V.left)
          (ofOverMap k)).map (chartRestrictionIso V M).inv ≫
          ((chartSquarePullbackIso h U V k H M).inv ≫ a))) ≫ _ = _
  rw [(Modules.pullbackPushforwardAdjunction
      (X := ofOver U.left) (Y := ofOver V.left) (ofOverMap k)).homEquiv_naturality_left,
    h2]

end GeometricSquareCalculation

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- Recovered-chart pullback comparisons preserve composition and identities,
with the canonical scheme and algebraic-space pullback isomorphisms. -/
theorem pullbackIso_coherence {W : Over S} (h : U ⟶ V) (k : V ⟶ W) :
    (isoWhiskerRight (pullbackIso k) (Modules.pullback (ofOverMap h)) ≪≫
      Functor.associator (Scheme.Etale.Small.ringedHom k.left).modulePullback.{u}
        (fromScheme V) (Modules.pullback (ofOverMap h)) ≪≫
      isoWhiskerLeft (Scheme.Etale.Small.ringedHom k.left).modulePullback.{u} (pullbackIso h) ≪≫
      (Functor.associator (Scheme.Etale.Small.ringedHom k.left).modulePullback.{u}
        (Scheme.Etale.Small.ringedHom h.left).modulePullback.{u} (fromScheme U)).symm ≪≫
      isoWhiskerRight (Scheme.Etale.Small.modulePullbackCompIso h.left k.left).symm
        (fromScheme U) =
    Functor.associator (fromScheme W) (Modules.pullback (ofOverMap k))
        (Modules.pullback (ofOverMap h)) ≪≫
      isoWhiskerLeft (fromScheme W)
        (Modules.pullbackCompIso (ofOverMap h) (ofOverMap k) ≪≫
          eqToIso (congrArg Modules.pullback ((ofOverFunctor S).map_comp h k).symm)) ≪≫
      pullbackIso (h ≫ k)) ∧
    (pullbackIso (𝟙 U) ≪≫
      isoWhiskerRight (Scheme.Etale.Small.modulePullbackIdIso U.left) (fromScheme U) ≪≫
      Functor.leftUnitor (fromScheme U) =
        isoWhiskerLeft (fromScheme U)
          (eqToIso (congrArg Modules.pullback ((ofOverFunctor S).map_id U)) ≪≫
            Modules.pullbackIdIso (ofOver U)) ≪≫ Functor.rightUnitor (fromScheme U)) := by
  have pullbackMate_homEquiv {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
      {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (e : R₁ ≅ R₂)
      (X : C) (Y : D) (f : L₂.obj X ⟶ Y) :
      a₁.homEquiv X Y ((Adjunction.leftAdjointUniq (a₁.ofNatIsoRight e) a₂).hom.app X ≫ f) =
        a₂.homEquiv X Y f ≫ e.inv.app Y := by
    apply (cancel_mono (e.hom.app Y)).1
    rw [Category.assoc, e.inv_hom_id_app, Category.comp_id]
    rw [← Adjunction.homEquiv_ofNatIsoRight_apply]
    rw [Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]

  have pullbackMate_conjugate {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
      {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (e : R₁ ≅ R₂) :
      conjugateEquiv a₂ a₁
        (Adjunction.leftAdjointUniq (a₁.ofNatIsoRight e) a₂).hom = e.inv := by
    ext Y
    have hm := pullbackMate_homEquiv a₁ a₂ e (R₂.obj Y) Y (a₂.counit.app Y)
    conv_rhs at hm =>
      rw [← Adjunction.homEquiv_symm_id, Equiv.apply_symm_apply, Category.id_comp]
    simpa only [conjugateEquiv_apply_app, Adjunction.homEquiv_unit,
      Functor.map_comp, Category.assoc] using hm

  have pullbackMate_ext {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
      {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (α β : L₁ ⟶ L₂)
      (h : conjugateEquiv a₂ a₁ α = conjugateEquiv a₂ a₁ β) : α = β := by
    apply NatTrans.ext
    funext X
    apply (a₁.homEquiv X (L₂.obj X)).injective
    calc
      _ = a₂.unit.app X ≫ (conjugateEquiv a₂ a₁ α).app (L₂.obj X) :=
        (unit_conjugateEquiv a₂ a₁ α X).symm
      _ = a₂.unit.app X ≫ (conjugateEquiv a₂ a₁ β).app (L₂.obj X) := by rw [h]
      _ = _ := unit_conjugateEquiv a₂ a₁ β X

  have pullbackMate_transport {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
      {I : Type (u + 1)} (L : I → C ⥤ D) (R : I → D ⥤ C)
      (a : ∀ i, L i ⊣ R i) {i j : I} (e : i = j) :
      conjugateEquiv (a j) (a i) (eqToIso (congrArg L e)).hom =
        (eqToIso (congrArg R e)).inv := by
    subst j
    exact conjugateEquiv_id (a i)

  have pullbackMate_inverse {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
      {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
      (e : L₂ ≅ L₁) (d : R₁ ≅ R₂)
      (h : conjugateEquiv a₁ a₂ e.hom = d.hom) :
      conjugateEquiv a₂ a₁ e.inv = d.inv := by
    apply (cancel_epi d.hom).1
    rw [← h, conjugateEquiv_comp, e.inv_hom_id, conjugateEquiv_id, h, d.hom_inv_id]
  let eU : fromScheme U ⊣ toScheme U := (equivalence U).symm.toAdjunction
  let eV : fromScheme V ⊣ toScheme V := (equivalence V).symm.toAdjunction
  let eW : fromScheme W ⊣ toScheme W := (equivalence W).symm.toAdjunction
  let ah := Modules.pullbackPushforwardAdjunction (ofOverMap h)
  let ak := Modules.pullbackPushforwardAdjunction (ofOverMap k)
  let ac := Modules.pullbackPushforwardAdjunction (ofOverMap (h ≫ k))
  let bh := RingedSite.Hom.modulePullbackPushforwardAdjunction
    (Scheme.Etale.Small.ringedHom h.left)
  let bk := RingedSite.Hom.modulePullbackPushforwardAdjunction
    (Scheme.Etale.Small.ringedHom k.left)
  let bc := RingedSite.Hom.modulePullbackPushforwardAdjunction
    (Scheme.Etale.Small.ringedHom (h ≫ k).left)
  have mate {A B : Over S} (a : A ⟶ B) :
      conjugateEquiv (schemePullbackAdjunction a) (spacePullbackAdjunction a)
        (pullbackIso a).hom = (pushforwardIso a).inv := by
    apply NatTrans.ext
    funext N
    have hm := pullbackIso_laws a _ N ((schemePullbackAdjunction a).counit.app N)
    conv_rhs at hm =>
      rw [← Adjunction.homEquiv_symm_id, Equiv.apply_symm_apply, Category.id_comp]
    simpa [conjugateEquiv_apply_app, Adjunction.homEquiv_unit,
      Functor.map_comp, Category.assoc] using hm
  constructor
  · apply Iso.ext
    apply pullbackMate_ext ((eW.comp ak).comp ah) (bc.comp eU)
    simp only [Iso.trans_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom, Iso.symm_hom]
    conv_lhs =>
      rw [← conjugateEquiv_comp (bc.comp eU) ((bk.comp eV).comp ah) ((eW.comp ak).comp ah),
        ← conjugateEquiv_comp (bc.comp eU) (bk.comp (eV.comp ah)) ((bk.comp eV).comp ah),
        ← conjugateEquiv_comp (bc.comp eU) (bk.comp (bh.comp eU)) (bk.comp (eV.comp ah)),
        ← conjugateEquiv_comp (bc.comp eU) ((bk.comp bh).comp eU) (bk.comp (bh.comp eU))]
    conv_rhs =>
      rw [← conjugateEquiv_comp (bc.comp eU) (eW.comp (ak.comp ah)) ((eW.comp ak).comp ah),
        ← conjugateEquiv_comp (bc.comp eU) (eW.comp ac) (eW.comp (ak.comp ah))]
    have hs : conjugateEquiv bc (bk.comp bh)
        (Scheme.Etale.Small.modulePullbackCompIso h.left k.left).inv =
          (Scheme.Etale.Small.modulePushforwardCompIso h.left k.left).inv := by
      exact pullbackMate_conjugate (bk.comp bh) bc _
    have ha : conjugateEquiv ac (ak.comp ah)
        (Modules.pullbackCompIso (ofOverMap h) (ofOverMap k) ≪≫
          eqToIso (congrArg Modules.pullback ((ofOverFunctor S).map_comp h k).symm)).hom =
        (Modules.pushforwardComp (ofOverMap h) (ofOverMap k) ≪≫
          eqToIso (congrArg Modules.pushforward ((ofOverFunctor S).map_comp h k).symm)).inv := by
      rw [Iso.trans_hom, ← conjugateEquiv_comp ac
        (Modules.pullbackPushforwardAdjunction (ofOverMap h ≫ ofOverMap k)) (ak.comp ah)]
      erw [pullbackMate_transport Modules.pullback Modules.pushforward
          Modules.pullbackPushforwardAdjunction ((ofOverFunctor S).map_comp h k).symm]
      have hc : conjugateEquiv
          (Modules.pullbackPushforwardAdjunction (ofOverMap h ≫ ofOverMap k))
          (ak.comp ah) (Modules.pullbackCompIso (ofOverMap h) (ofOverMap k)).hom =
            (Modules.pushforwardComp (ofOverMap h) (ofOverMap k)).inv := by
        apply NatTrans.ext
        funext N
        have hm := spacePullbackComp_homEquiv (ofOverMap h) (ofOverMap k) _ N
          ((Modules.pullbackPushforwardAdjunction (ofOverMap h ≫ ofOverMap k)).counit.app N)
        conv_rhs at hm =>
          rw [← Adjunction.homEquiv_symm_id, Equiv.apply_symm_apply, Category.id_comp]
        simpa [ak, ah, conjugateEquiv_apply_app, Adjunction.comp_homEquiv,
          Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc] using hm
      simpa only [Iso.trans_inv] using
        congrArg (fun t ↦
          (eqToIso (congrArg Modules.pushforward
            ((ofOverFunctor S).map_comp h k).symm)).inv ≫ t) hc
    rw [conjugateEquiv_whiskerRight bc (bk.comp bh) eU,
      conjugateEquiv_whiskerRight (bk.comp eV) (eW.comp ak) ah,
      conjugateEquiv_whiskerLeft (bh.comp eU) (eV.comp ah) bk,
      conjugateEquiv_whiskerLeft ac (ak.comp ah) eW,
      conjugateEquiv_associator_hom bk eV ah,
      conjugateEquiv_associator_hom eW ak ah]
    rw [show conjugateEquiv ((bk.comp bh).comp eU) (bk.comp (bh.comp eU))
        (Functor.associator _ _ _).inv = (Functor.associator _ _ _).inv from
      pullbackMate_inverse _ _ _ _ (conjugateEquiv_associator_hom bk bh eU)]
    simp only [Iso.trans_hom] at ha
    erw [hs, ha, mate h, show conjugateEquiv (bk.comp eV) (eW.comp ak)
      (pullbackIso k).hom = (pushforwardIso k).inv from mate k,
      show conjugateEquiv (bc.comp eU) (eW.comp ac)
      (pullbackIso (h ≫ k)).hom = (pushforwardIso (h ≫ k)).inv from
        mate (h ≫ k)]
    simpa only [Iso.trans_inv, Iso.symm_inv, isoWhiskerRight_inv, isoWhiskerLeft_inv,
      Category.assoc] using (congrArg Iso.inv (pushforwardIso_comp h k)).symm
  · apply Iso.ext
    let a := Modules.pullbackPushforwardAdjunction (ofOverMap (𝟙 U))
    let b := RingedSite.Hom.modulePullbackPushforwardAdjunction
      (Scheme.Etale.Small.ringedHom (𝟙 U.left))
    apply pullbackMate_ext (eU.comp a) eU
    simp only [Iso.trans_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom]
    conv_lhs =>
      rw [← conjugateEquiv_comp eU (b.comp eU) (eU.comp a),
        ← conjugateEquiv_comp eU (Adjunction.id.comp eU) (b.comp eU)]
    rw [conjugateEquiv_leftUnitor_hom eU,
      conjugateEquiv_whiskerRight Adjunction.id b eU]
    have hb : conjugateEquiv Adjunction.id b
        (Scheme.Etale.Small.modulePullbackIdIso U.left).hom =
          (Scheme.Etale.Small.modulePushforwardIdIso U.left).inv :=
      pullbackMate_conjugate b Adjunction.id _
    rw [hb, show conjugateEquiv (b.comp eU) (eU.comp a)
      (pullbackIso (𝟙 U)).hom = (pushforwardIso (𝟙 U)).inv from
        mate (𝟙 U)]
    conv_rhs => rw [← conjugateEquiv_comp eU (eU.comp Adjunction.id) (eU.comp a)]
    rw [conjugateEquiv_rightUnitor_hom eU,
      conjugateEquiv_whiskerLeft Adjunction.id a eU]
    have ha : conjugateEquiv Adjunction.id a
        (eqToIso (congrArg Modules.pullback ((ofOverFunctor S).map_id U)) ≪≫
          Modules.pullbackIdIso (ofOver U)).hom =
        (eqToIso (congrArg Modules.pushforward ((ofOverFunctor S).map_id U)) ≪≫
          Modules.pushforwardId (ofOver U)).inv := by
      rw [Iso.trans_hom, ← conjugateEquiv_comp Adjunction.id
        (Modules.pullbackPushforwardAdjunction (𝟙 (ofOver U))) a]
      erw [pullbackMate_transport Modules.pullback Modules.pushforward
          Modules.pullbackPushforwardAdjunction ((ofOverFunctor S).map_id U)]
      simp [Modules.pullbackIdIso]
      exact Category.comp_id _
    simp only [Iso.trans_hom] at ha
    rw [ha]
    simpa only [Iso.trans_inv, isoWhiskerRight_inv, isoWhiskerLeft_inv,
      Category.assoc] using congrArg Iso.inv (pushforwardIso_id (U := U))

/-- Recovered-chart extension preserves and reflects quasi-coherence. -/
theorem isQuasicoherent_iff
    (M : RingedSite.ModuleCat.{u} (Scheme.Etale.Small.ringedSite U.left)) :
    ((fromScheme U).obj M).IsQuasicoherent ↔ M.IsQuasicoherent := sorry

end AlgebraicGeometry.AlgebraicSpace.SchemeEtaleModules


namespace AlgebraicGeometry.AlgebraicSpace.SchemeEtaleModules

open SheafOfModules CategoryTheory.Limits

universe v₁ v₂ w₁ w₂

section ScalarUnit

variable {C : Type v₁} [Category.{w₁} C] {D : Type v₂} [Category.{w₂} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{u}} {T : Sheaf K RingCat.{u}}
    (G : D ⥤ C) [G.IsContinuous K J]
    (φ : T ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj R) [IsIso φ]

/-- The scalar-induced unit map is invertible when the specified coefficient
map is invertible; its underlying additive map is exactly that coefficient map. -/
theorem scalarUnit_isIso : IsIso (unitToPushforwardObjUnit φ) := by
  let V := SheafOfModules.toSheaf T ⋙ sheafToPresheaf K AddCommGrpCat.{u}
  haveI : ∀ X, IsIso ((V.map (unitToPushforwardObjUnit φ)).app X) := by
    intro X
    change IsIso ((forget₂ RingCat AddCommGrpCat).map (φ.hom.app X))
    infer_instance
  haveI : IsIso (V.map (unitToPushforwardObjUnit φ)) := NatIso.isIso_of_isIso_app _
  exact isIso_of_reflects_iso _ V

end ScalarUnit

section LocalRankTransport

variable {C : Type v₁} [Category.{w₁} C] {D : Type v₂} [Category.{w₂} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{u}} {T : Sheaf K RingCat.{u}}
    [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X, HasWeakSheafify (K.over X) AddCommGrpCat.{u}]
    [∀ X, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (G : D ⥤ C) [G.IsContinuous K J] [G.IsCocontinuous K J]
    [G.IsLeftAdjoint] [HasPullbacks C] [HasPullbacks D]
    [∀ X, (Over.post (X := X) G).IsContinuous (K.over X) (J.over _)]
    (φ : T ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj R) [IsIso φ]

variable [IsIso (unitToPushforwardObjUnit φ)]

local instance (X : C) : HasSheafify (J.over X) AddCommGrpCat.{u} :=
  PullbackExactness.hasSheafify_of_weak _
local instance (X : D) : HasSheafify (K.over X) AddCommGrpCat.{u} :=
  PullbackExactness.hasSheafify_of_weak _

/-- Local generators transported on the covering of all chart refinements.
The sections use the specified scalar map, including on every slice. -/
noncomputable def transportLocalGenerators {M : SheafOfModules.{u} R}
    (q : M.LocalGeneratorsData.{v₁}) :
    ((SheafOfModules.pushforward φ).obj M).LocalGeneratorsData.{max v₁ v₂ w₁} where
  I := Σ (X : D) (i : q.I), G.obj X ⟶ q.X i
  X i := i.1
  coversTop Y := by
    refine K.superset_covering ?_ (G.cover_lift K _ (q.coversTop (G.obj Y)))
    intro Z g ⟨i, ⟨v⟩⟩
    exact ⟨⟨Z, i, v⟩, ⟨𝟙 _⟩⟩
  generators i := by
    let G' := Over.post (X := i.1) G ⋙ Over.map i.2.2
    let ψ : T.over i.1 ⟶
        (G'.sheafPushforwardContinuous RingCat.{u} (K.over i.1) (J.over (q.X i.2.1))).obj
          (R.over (q.X i.2.1)) :=
      ((Over.forget i.1).sheafPushforwardContinuous RingCat.{u} (K.over i.1) K).map φ
    have : G'.IsCocontinuous (K.over i.1) (J.over (q.X i.2.1)) :=
      isCocontinuous_comp _ _ _ (J.over _)
    haveI : IsIso ψ := inferInstanceAs (IsIso
      (((Over.forget i.1).sheafPushforwardContinuous RingCat.{u} (K.over i.1) K).map φ))
    have : (SheafOfModules.pushforward.{u} ψ).IsLeftAdjoint :=
      isLeftAdjoint_pushforward_of_isIso ψ
    let η := (overFunctor T i.1).mapIso (asIso (unitToPushforwardObjUnit φ))
    exact (q.generators i.2.1).map (SheafOfModules.pushforward ψ) η

set_option backward.isDefEq.respectTransparency false in
/-- The transported free generating map is the free comparison followed by
pushforward of the original map. -/
theorem transportLocalGenerators_free {M : SheafOfModules.{u} R}
    (q : M.LocalGeneratorsData.{v₁}) [q.IsLocallyFreeData] :
    (transportLocalGenerators G φ q).IsLocallyFreeData where
  isIso i := by
    change (Σ (X : D) (i : q.I), G.obj X ⟶ q.X i) at i
    let G' := Over.post (X := i.1) G ⋙ Over.map i.2.2
    let ψ : T.over i.1 ⟶
        (G'.sheafPushforwardContinuous RingCat.{u} (K.over i.1) (J.over (q.X i.2.1))).obj
          (R.over (q.X i.2.1)) :=
      ((Over.forget i.1).sheafPushforwardContinuous RingCat.{u} (K.over i.1) K).map φ
    have : G'.IsCocontinuous (K.over i.1) (J.over (q.X i.2.1)) :=
      isCocontinuous_comp _ _ _ (J.over _)
    haveI : IsIso ψ := inferInstanceAs (IsIso
      (((Over.forget i.1).sheafPushforwardContinuous RingCat.{u} (K.over i.1) K).map φ))
    have : (SheafOfModules.pushforward.{u} ψ).IsLeftAdjoint :=
      isLeftAdjoint_pushforward_of_isIso ψ
    let η := (overFunctor T i.1).mapIso (asIso (unitToPushforwardObjUnit φ))
    haveI : IsIso (q.generators i.2.1).π := inferInstance
    change IsIso ((q.generators i.2.1).map (SheafOfModules.pushforward ψ) η).π
    rw [GeneratingSections.map_π_eq]
    infer_instance

/-- The generator indexing types are unchanged on each chart refinement. -/
theorem transportLocalGenerators_rank {M : SheafOfModules.{u} R}
    (q : M.LocalGeneratorsData.{v₁}) (g : ℕ) [q.IsFreeOfRank g] :
    (transportLocalGenerators G φ q).IsFreeOfRank g where
  toIsLocallyFreeData := transportLocalGenerators_free G φ q
  equivFin i := LocalGeneratorsData.IsFreeOfRank.equivFin (q := q) (r := g) i.2.1

/-- Fixed rank follows from the transported local data, without a nonempty-base
assumption. Shrinking only changes the cover indexing universe. -/
theorem transport_fixedRank (M : SheafOfModules.{u} R) (g : ℕ)
    [IsFiniteLocallyFreeOfRank g M] :
    IsFiniteLocallyFreeOfRank g ((SheafOfModules.pushforward φ).obj M) := by
  obtain ⟨q, hq⟩ := IsFiniteLocallyFreeOfRank.exists_rank_data (r := g) (M := M)
  letI := hq
  let t := transportLocalGenerators G φ q
  letI ht : t.IsFreeOfRank g := transportLocalGenerators_rank G φ q g
  apply (isFiniteLocallyFreeOfRank_iff g _).2
  refine ⟨t.shrink, ?_⟩
  exact { toIsLocallyFreeData := inferInstance
          equivFin := fun i => LocalGeneratorsData.IsFreeOfRank.equivFin (q := t) (r := g) i.2.choose }

end LocalRankTransport

variable {S : Scheme.{u}} (U : Over S)

set_option backward.isDefEq.respectTransparency false in
/-- Site-level compatibility for the specified chart comparison and
its inverse. All inverse module maps below are inverses of the canonical
coefficient-induced unit maps. -/
theorem fixedRank_site_laws :
    (schemeEtaleToSmallEtale U).IsCocontinuous U.left.smallEtaleTopology
      (smallEtaleTopology (ofOver U)) ∧
    (siteInverse U).IsCocontinuous (smallEtaleTopology (ofOver U))
      U.left.smallEtaleTopology ∧
    (∀ X, (Over.post (X := X) (schemeEtaleToSmallEtale U)).IsContinuous
      (U.left.smallEtaleTopology.over X) ((smallEtaleTopology (ofOver U)).over _)) ∧
    (∀ X, (Over.post (X := X) (siteInverse U)).IsContinuous
      ((smallEtaleTopology (ofOver U)).over X) (U.left.smallEtaleTopology.over _)) ∧
    IsIso (schemeEtaleRingedHom U).structureSheafMap ∧
    IsIso (inverseRingedHom U).structureSheafMap ∧
    IsIso (unitToPushforwardObjUnit (schemeEtaleRingedHom U).structureSheafMap) ∧
    IsIso (unitToPushforwardObjUnit (F := siteInverse U) (inverseRingedHom U).structureSheafMap) := by
  letI : (schemeEtaleToSmallEtale U).IsEquivalence := (siteEquivalence U).isEquivalence_functor
  letI : (siteInverse U).IsEquivalence := (siteEquivalence U).symm.isEquivalence_functor
  letI : (siteEquivalence U).inverse.IsContinuous (smallEtaleTopology (ofOver U))
      U.left.smallEtaleTopology := inferInstanceAs ((siteInverse U).IsContinuous _ _)
  letI : (siteEquivalence U).symm.inverse.IsContinuous U.left.smallEtaleTopology
      (smallEtaleTopology (ofOver U)) :=
    inferInstanceAs ((schemeEtaleToSmallEtale U).IsContinuous _ _)
  have hf : (schemeEtaleToSmallEtale U).IsCocontinuous U.left.smallEtaleTopology
      (smallEtaleTopology (ofOver U)) :=
    ((siteEquivalence U).toAdjunction.isCocontinuous_iff_coverPreserving _ _).2
      (CoverPreserving.of_isContinuous _ _ _)
  have hr : (siteInverse U).IsCocontinuous (smallEtaleTopology (ofOver U))
      U.left.smallEtaleTopology :=
    ((siteEquivalence U).symm.toAdjunction.isCocontinuous_iff_coverPreserving _ _).2
      (CoverPreserving.of_isContinuous _ _ _)
  have hfo : ∀ X, (Over.post (X := X) (schemeEtaleToSmallEtale U)).IsContinuous
      (U.left.smallEtaleTopology.over X) ((smallEtaleTopology (ofOver U)).over _) := by
    intro X
    exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous (schemeEtaleToSmallEtale U) _ _).overPost X)
  have hro : ∀ X, (Over.post (X := X) (siteInverse U)).IsContinuous
      ((smallEtaleTopology (ofOver U)).over X) (U.left.smallEtaleTopology.over _) := by
    intro X
    exact Functor.isContinuous_of_coverPreserving (compatiblePreservingOfFlat _ _)
      ((CoverPreserving.of_isContinuous (siteInverse U) _ _).overPost X)
  have hφ : IsIso (schemeEtaleRingedHom U).structureSheafMap := by
    haveI : ∀ X, IsIso ((schemeEtaleRingedHom U).structureSheafMap.hom.app X) := by
      intro X
      change IsIso (𝟙 _)
      infer_instance
    haveI : IsIso (schemeEtaleRingedHom U).structureSheafMap.hom := NatIso.isIso_of_isIso_app _
    haveI : IsIso ((sheafToPresheaf _ RingCat.{u}).map (schemeEtaleRingedHom U).structureSheafMap) := by
      change IsIso (schemeEtaleRingedHom U).structureSheafMap.hom
      infer_instance
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ RingCat.{u})
  have hψ : IsIso (inverseRingedHom U).structureSheafMap := by
    haveI : ∀ X, IsIso ((inverseRingedHom U).structureSheafMap.hom.app X) := by
      intro X
      change IsIso (𝟙 _)
      infer_instance
    haveI : IsIso (inverseRingedHom U).structureSheafMap.hom := NatIso.isIso_of_isIso_app _
    haveI : IsIso ((sheafToPresheaf _ RingCat.{u}).map (inverseRingedHom U).structureSheafMap) := by
      change IsIso (inverseRingedHom U).structureSheafMap.hom
      infer_instance
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ RingCat.{u})
  letI := hf
  letI := hr
  letI := hfo
  letI := hro
  letI := hφ
  letI := hψ
  refine ⟨hf, hr, hfo, hro, hφ, hψ, ?_, ?_⟩
  · exact scalarUnit_isIso (schemeEtaleToSmallEtale U)
      (schemeEtaleRingedHom U).structureSheafMap
  · exact scalarUnit_isIso (siteInverse U) (inverseRingedHom U).structureSheafMap

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to scheme charts preserves and reflects finite local rank,
by transporting covers and free generating sections in both directions. -/
theorem toScheme_fixedRank_iff (M : Modules (ofOver U)) (g : ℕ) :
    IsFiniteLocallyFreeOfRank g M ↔
      IsFiniteLocallyFreeOfRank g ((toScheme U).obj M) := by
  obtain ⟨hf, hr, hfo, hro, hφ, hψ, hu, hv⟩ := fixedRank_site_laws U
  letI := hf
  letI := hr
  letI := hfo
  letI := hro
  letI := hφ
  letI := hψ
  letI := hu
  letI := hv
  letI : (schemeEtaleToSmallEtale U).IsEquivalence := (siteEquivalence U).isEquivalence_functor
  letI : (siteInverse U).IsEquivalence := (siteEquivalence U).symm.isEquivalence_functor
  letI : HasPullbacks (smallEtaleSite (ofOver U)) :=
    Adjunction.hasLimitsOfShape_of_equivalence (siteInverse U)
  constructor
  · intro h
    letI := h
    exact transport_fixedRank (schemeEtaleToSmallEtale U)
      (schemeEtaleRingedHom U).structureSheafMap M g
  · intro h
    letI := h
    have hh := transport_fixedRank (siteInverse U)
      (inverseRingedHom U).structureSheafMap ((toScheme U).obj M) g
    exact (IsFiniteLocallyFreeOfRank.iff_of_iso ((equivalence U).unitIso.app M) g).2 hh

end AlgebraicGeometry.AlgebraicSpace.SchemeEtaleModules
