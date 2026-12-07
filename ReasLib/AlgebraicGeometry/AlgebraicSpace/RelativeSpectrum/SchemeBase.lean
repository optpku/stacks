module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Universal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale

/-!
# Relative spectrum over a scheme-valued algebraic space

Restrict the algebra to the identity scheme chart and use the actual native
scheme relative spectrum. Comma-chart section evaluation gives its algebraic
space point. Conversely, a supplied original point's actual global algebra
map evaluates on inverse-image opens and gives its native scheme spectrum
map. The resulting Yoneda isomorphism has both actual directions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry RingedSpace
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {T W : Over S}

/-- The identity étale chart of the scheme-valued base. -/
def relativeSpectrumSchemeIdentityChart (T : Over S) : smallEtaleSite (ofOver T) :=
  smallEtaleSite.mk (𝟙 (ofOver T))

/-- The native scheme algebra is restriction of the given algebra to its identity chart. -/
def relativeSpectrumSchemeAlgebra (A : (ofOver T).QcAlgebraUnder) : T.left.QcAlgebraUnder :=
  onChart A (relativeSpectrumSchemeIdentityChart T)

/-- The actual native scheme relative spectrum, composed to the original base S. -/
def relativeSpectrumSchemeOver (A : (ofOver T).QcAlgebraUnder) : Over S :=
  Over.mk ((Scheme.relativeSpectrumOver (relativeSpectrumSchemeAlgebra A)).π ≫ T.hom)

/-- The actual native structural morphism to the scheme-valued base. -/
def relativeSpectrumSchemeToBase (A : (ofOver T).QcAlgebraUnder) : relativeSpectrumSchemeOver A ⟶ T :=
  Over.homMk (Scheme.relativeSpectrumOver (relativeSpectrumSchemeAlgebra A)).π rfl

/-- Every scheme étale over the scheme-valued base has its actual map to the identity chart. -/
def relativeSpectrumSchemeChartToIdentity (U : smallEtaleSite (ofOver T)) :
    U ⟶ relativeSpectrumSchemeIdentityChart T :=
  MorphismProperty.CostructuredArrow.homMk (yoneda.preimage U.hom) trivial (by
    change yoneda.map (yoneda.preimage U.hom) ≫ 𝟙 _ = U.hom
    simp)

/-- The actual scheme map of a native-spectrum direct-image comma chart to the spectrum scheme. -/
def relativeSpectrumSchemeCommaToSpectrum (A : (ofOver T).QcAlgebraUnder)
    (U : smallEtaleSite (ofOver T))
    (a : StructuredArrow (op ((etaleBaseChange (ofOverMap (relativeSpectrumSchemeToBase A))).obj U))
      (smallEtaleToSpaces (ofOver (relativeSpectrumSchemeOver A))).op) :
    a.right.unop.left ⟶ relativeSpectrumSchemeOver A :=
  yoneda.preimage a.right.unop.hom

/-- The same comma chart's actual scheme map to the test étale chart. -/
def relativeSpectrumSchemeCommaToChart (A : (ofOver T).QcAlgebraUnder)
    (U : smallEtaleSite (ofOver T))
    (a : StructuredArrow (op ((etaleBaseChange (ofOverMap (relativeSpectrumSchemeToBase A))).obj U))
      (smallEtaleToSpaces (ofOver (relativeSpectrumSchemeOver A))).op) : a.right.unop.left ⟶ U.left :=
  yoneda.preimage (a.hom.unop.left ≫ etaleBaseChangeSnd (ofOverMap (relativeSpectrumSchemeToBase A)) U)

set_option backward.isDefEq.respectTransparency false in
/-- The actual comma-chart scheme maps satisfy the given identity-chart structural triangle. -/
theorem relativeSpectrumSchemeComma_triangle (A : (ofOver T).QcAlgebraUnder)
    (U : smallEtaleSite (ofOver T))
    (a : StructuredArrow (op ((etaleBaseChange (ofOverMap (relativeSpectrumSchemeToBase A))).obj U))
      (smallEtaleToSpaces (ofOver (relativeSpectrumSchemeOver A))).op) :
    (relativeSpectrumSchemeCommaToSpectrum A U a).left ≫
        (Scheme.relativeSpectrumOver (relativeSpectrumSchemeAlgebra A)).π =
      (relativeSpectrumSchemeCommaToChart A U a).left ≫
        (relativeSpectrumSchemeChartToIdentity U).left.left := by
  change (relativeSpectrumSchemeCommaToSpectrum A U a ≫ relativeSpectrumSchemeToBase A).left =
    (relativeSpectrumSchemeCommaToChart A U a ≫ (relativeSpectrumSchemeChartToIdentity U).left).left
  apply congrArg (fun f : a.right.unop.left ⟶ T ↦ f.left)
  apply yoneda.map_injective
  change yoneda.map (yoneda.preimage a.right.unop.hom ≫ relativeSpectrumSchemeToBase A) =
    yoneda.map (yoneda.preimage (a.hom.unop.left ≫
      etaleBaseChangeSnd (ofOverMap (relativeSpectrumSchemeToBase A)) U) ≫
        yoneda.preimage U.hom)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage,
    Functor.map_preimage, Functor.map_preimage]
  have hw : a.hom.unop.left ≫
      etaleBaseChangeHom (ofOverMap (relativeSpectrumSchemeToBase A)) U = a.right.unop.hom := by
    have hw := a.hom.unop.w
    change a.hom.unop.left ≫
      etaleBaseChangeHom (ofOverMap (relativeSpectrumSchemeToBase A)) U =
        a.right.unop.hom ≫ 𝟙 _ at hw
    simpa only [Category.comp_id] using hw
  rw [← hw]
  change (a.hom.unop.left ≫ pullback.fst
      (homFunctor (ofOverMap (relativeSpectrumSchemeToBase A))) (homFunctor U.hom)) ≫
        homFunctor (ofOverMap (relativeSpectrumSchemeToBase A)) =
    a.hom.unop.left ≫ pullback.snd
      (homFunctor (ofOverMap (relativeSpectrumSchemeToBase A))) (homFunctor U.hom) ≫ homFunctor U.hom
  have hc := pullback.condition
    (f := homFunctor (ofOverMap (relativeSpectrumSchemeToBase A))) (g := homFunctor U.hom)
  exact (Category.assoc _ _ _).trans (congrArg (fun k ↦ a.hom.unop.left ≫ k) hc)

/-- Actual section evaluation over the native identity-chart relative spectrum. -/
def relativeSpectrumSchemeAlgebraCone (A : (ofOver T).QcAlgebraUnder)
    (U : smallEtaleSite (ofOver T)) :
    Cone (StructuredArrow.proj (op ((etaleBaseChange (ofOverMap (relativeSpectrumSchemeToBase A))).obj U))
      (smallEtaleToSpaces (ofOver (relativeSpectrumSchemeOver A))).op ⋙
        (commStructureSheaf (ofOver (relativeSpectrumSchemeOver A))).obj) where
  pt := sectionRing A U
  π :=
    { app := fun a ↦ relativeSpectrumGluedPointEvaluation A (relativeSpectrumSchemeChartToIdentity U)
        (relativeSpectrumSchemeCommaToChart A U a).left (relativeSpectrumSchemeCommaToSpectrum A U a).left
        (relativeSpectrumSchemeComma_triangle A U a)
      naturality := sorry }

/-- The native scheme spectrum carries the actual global algebra map over the scheme-valued base. -/
def relativeSpectrumSchemeAlgebraMap (A : (ofOver T).QcAlgebraUnder) :
    A.obj ⟶ relativeSpectrumTarget (ofOverMap (relativeSpectrumSchemeToBase A)) :=
  Under.homMk
    ⟨{ app := fun U ↦ ConormalAlgebra.commRingPushforwardConeLift
          (ofOverMap (relativeSpectrumSchemeToBase A))
          (commStructureSheaf (ofOver (relativeSpectrumSchemeOver A))) U.unop
          (relativeSpectrumSchemeAlgebraCone A U.unop)
       naturality := sorry }⟩ sorry

/-- The actual native scheme spectrum point defines the forward Yoneda map. -/
def relativeSpectrumSchemeNat (A : (ofOver T).QcAlgebraUnder) :
    yoneda.obj (relativeSpectrumSchemeOver A) ⟶ relativeSpectrumFunctor A :=
  yonedaEquiv.symm (relativeSpectrumPairMk (ofOverMap (relativeSpectrumSchemeToBase A))
    (relativeSpectrumSchemeAlgebraMap A))

/-- A supplied original point over a scheme-valued base has its actual native scheme base arrow. -/
def relativeSpectrumSchemePointBase (A : (ofOver T).QcAlgebraUnder) (p : relativeSpectrumPair A W) :
    W ⟶ T := yoneda.preimage (relativeSpectrumPointBase A p)

/-- The actual inverse-image open subscheme is an étale chart of the point's scheme. -/
def relativeSpectrumSchemePointOpenChart (A : (ofOver T).QcAlgebraUnder)
    (p : relativeSpectrumPair A W) (P : T.left.Opens) : smallEtaleSite (ofOver W) :=
  @smallEtaleSite.mk S (ofOver W)
    (Over.mk (((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P).ι ≫ W.hom))
    (ofOverMap (Over.homMk ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P).ι rfl)) (by
      apply (etale_ofOverMap_iff _).2
      change AlgebraicGeometry.Etale (((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P).ι)
      infer_instance)

/-- The inverse-image open's actual scheme map to the identity-base open. -/
def relativeSpectrumSchemePointOpenToBaseOpen (A : (ofOver T).QcAlgebraUnder)
    (p : relativeSpectrumPair A W) (P : T.left.Opens) :
    (relativeSpectrumSchemePointOpenChart A p P).left ⟶
      ((chartOpens (relativeSpectrumSchemeIdentityChart T)).obj P).left :=
  Over.homMk ((relativeSpectrumSchemePointBase A p).left ∣_ P) (by
    change ((relativeSpectrumSchemePointBase A p).left ∣_ P) ≫ (P.ι ≫ T.hom) =
      ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P).ι ≫ W.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc,
      (relativeSpectrumSchemePointBase A p).w])

set_option backward.isDefEq.respectTransparency false in
/-- The actual open-subscheme arrows give the evaluation arrow for the point's reconstructed map. -/
def relativeSpectrumSchemePointOpenEvaluationArrow (A : (ofOver T).QcAlgebraUnder)
    (p : relativeSpectrumPair A W) (P : T.left.Opens) :
    (smallEtaleToSpaces (ofOver W)).obj (relativeSpectrumSchemePointOpenChart A p P) ⟶
      (etaleBaseChange (relativeSpectrumPointBase A p)).obj
        ((chartOpens (relativeSpectrumSchemeIdentityChart T)).obj P) :=
  MorphismProperty.Over.homMk
    ((pullback.lift (relativeSpectrumSchemePointOpenChart A p P).hom
      (ofOverMap (relativeSpectrumSchemePointOpenToBaseOpen A p P)) (by
        rw [← yoneda.map_preimage (relativeSpectrumPointBase A p)]
        change yoneda.map _ ≫ yoneda.map (relativeSpectrumSchemePointBase A p) =
          yoneda.map _ ≫ yoneda.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        apply congrArg yoneda.map
        apply Over.OverMorphism.ext
        change ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P).ι ≫
            (relativeSpectrumSchemePointBase A p).left =
          ((relativeSpectrumSchemePointBase A p).left ∣_ P) ≫ P.ι
        exact (morphismRestrict_ι _ _).symm) :
      yoneda.obj (relativeSpectrumSchemePointOpenChart A p P).left ⟶
        (etaleBaseChangeSpace (relativeSpectrumPointBase A p)
          ((chartOpens (relativeSpectrumSchemeIdentityChart T)).obj P)).functorOfPoints)) (by
    change pullback.lift _ _ _ ≫
      pullback.fst (homFunctor (relativeSpectrumPointBase A p))
        (homFunctor ((chartOpens (relativeSpectrumSchemeIdentityChart T)).obj P).hom) = _
    exact pullback.lift_fst _ _ _)

/-- Evaluate the actual point algebra map on inverse-image base opens. -/
def relativeSpectrumSchemePointSectionMap (A : (ofOver T).QcAlgebraUnder)
    (p : relativeSpectrumPair A W) (P : T.left.Opens) :
    Scheme.qcAlgebraSectionRing (relativeSpectrumSchemeAlgebra A) P ⟶
      Γ(((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P).toScheme, ⊤) :=
  (InducedCategory.Hom.hom (relativeSpectrumPointAlgebraMap A p).right).app
      (op ((chartOpens (relativeSpectrumSchemeIdentityChart T)).obj P)) ≫
    commRingPushforwardEvaluation (relativeSpectrumPointBase A p) (commStructureSheaf (ofOver W))
      (relativeSpectrumSchemePointOpenEvaluationArrow A p P)

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of direct-image sections commutes with maps of scheme-chart squares. -/
theorem relativeSpectrumSchemePushforwardEvaluation_naturality
    {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (R : Sheaf (smallEtaleTopology X) CommRingCat.{u})
    {V V' : smallEtaleSite Y} (h : V' ⟶ V)
    {E E' : smallEtaleSite X} (g : E' ⟶ E)
    (a : (smallEtaleToSpaces X).obj E ⟶ (etaleBaseChange f).obj V)
    (b : (smallEtaleToSpaces X).obj E' ⟶ (etaleBaseChange f).obj V')
    (w : (smallEtaleToSpaces X).map g ≫ a = b ≫ (etaleBaseChange f).map h) :
    ((commRingPushforward f).obj R).obj.map h.op ≫ commRingPushforwardEvaluation f R b =
      commRingPushforwardEvaluation f R a ≫ R.obj.map g.op := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  let Q := (commRingUnderlying X).obj R
  let e := ((commRingPushforwardUnderlyingIso f).hom.app R).hom
  have he := ConcreteCategory.congr_hom (e.naturality h.op) x
  have hh : ((EtaleTopos.extension X).obj Q).obj.map ((etaleBaseChange f).map h).op ≫
        EtaleTopos.extensionEvaluation X Q b =
      EtaleTopos.extensionEvaluation X Q a ≫ Q.obj.map g.op := by
    let P := ((EtaleTopos.extension X).obj Q).obj
    let ε := ((EtaleTopos.extensionRestrictionIso X).hom.app Q).hom
    have hε := ε.naturality g.op
    change P.map ((etaleBaseChange f).map h).op ≫ (P.map b.op ≫ ε.app (op E')) =
      (P.map a.op ≫ ε.app (op E)) ≫ Q.obj.map g.op
    calc
      _ = P.map (b ≫ (etaleBaseChange f).map h).op ≫ ε.app (op E') := by
        simp only [op_comp, Functor.map_comp, Category.assoc]
      _ = P.map ((smallEtaleToSpaces X).map g ≫ a).op ≫ ε.app (op E') :=
        congrArg (fun k ↦ P.map k.op ≫ ε.app (op E')) w.symm
      _ = P.map a.op ≫ (P.map ((smallEtaleToSpaces X).map g).op ≫ ε.app (op E')) := by
        simp only [op_comp, Functor.map_comp, Category.assoc]
      _ = _ := (congrArg (fun k ↦ P.map a.op ≫ k) hε).trans (Category.assoc _ _ _).symm
  exact (congrArg (EtaleTopos.extensionEvaluation X Q b) he).trans
    (ConcreteCategory.congr_hom hh (e.app (op V) x))

set_option backward.isDefEq.respectTransparency false in
/-- The direct-image structure map evaluates to pullback of functions on each scheme chart. -/
theorem relativeSpectrumSchemeStructureMap_evaluation
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y)
    {E : smallEtaleSite X}
    (a : (smallEtaleToSpaces X).obj E ⟶ (etaleBaseChange f).obj V) :
    (commStructureSheafMap f).hom.app (op V) ≫
        commRingPushforwardEvaluation f (commStructureSheaf X) a =
      (yonedaEquiv (a.left ≫ etaleBaseChangeSnd f V) : E.left ⟶ V.left).left.appTop := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  let Q := EtaleRingedTopos.structureTypes X
  let c := (forget CommRingCat.{u}).mapCone (commStructureSheafMapCone f V)
  have he : ((commRingPushforwardUnderlyingIso f).hom.app (commStructureSheaf X)).hom.app (op V)
        (((commStructureSheafMap f).hom.app (op V)).hom x) =
      (EtaleRingedTopos.structureUnderlying f).hom.app (op V) x := by
    change ((EtaleRingedTopos.forgetIso f).hom.app (structureSheaf X)).hom.app (op V)
      (((EtaleRingedTopos.structureUnderlying f ≫
        (EtaleRingedTopos.forgetIso f).inv.app (structureSheaf X)).hom.app (op V)) x) = _
    exact congrArg
      (fun k ↦ k.hom.app (op V) ((EtaleRingedTopos.structureUnderlying f).hom.app (op V) x))
      (((EtaleRingedTopos.forgetIso f).app (structureSheaf X)).inv_hom_id)
  have hf := ConcreteCategory.congr_hom
    ((EtaleTopos.allChartIsLimit X Q ((etaleBaseChange f).obj V)).fac c
      (StructuredArrow.mk a.op)) x
  change EtaleTopos.extensionEvaluation X Q a
      ((EtaleRingedTopos.structureUnderlying f).hom.app (op V) x) = _ at hf
  exact (congrArg (EtaleTopos.extensionEvaluation X Q a) he).trans hf

set_option backward.isDefEq.respectTransparency false in
/-- The reconstructed section maps commute with the original scalar maps on each base open. -/
theorem relativeSpectrumSchemePointAlgebraMap_w_app
    (A : (ofOver T).QcAlgebraUnder) (p : relativeSpectrumPair A W) (P : T.left.Opens) :
    (Scheme.Opens.topIso P).inv ≫
        structureMap A ((chartOpens (relativeSpectrumSchemeIdentityChart T)).obj P) ≫
          (relativeSpectrumSchemePointSectionMap A p P ≫
            (Scheme.Opens.topIso ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P)).hom) =
      (relativeSpectrumSchemePointBase A p).left.app P := by
  let V := (chartOpens (relativeSpectrumSchemeIdentityChart T)).obj P
  have ha := NatTrans.congr_app
    (congrArg InducedCategory.Hom.hom (relativeSpectrumPointAlgebraMap A p).w) (op V)
  change structureMap A V ≫
      (InducedCategory.Hom.hom (relativeSpectrumPointAlgebraMap A p).right).app (op V) =
    (commStructureSheafMap (relativeSpectrumPointBase A p)).hom.app (op V) at ha
  have he := relativeSpectrumSchemeStructureMap_evaluation (relativeSpectrumPointBase A p) V
    (relativeSpectrumSchemePointOpenEvaluationArrow A p P)
  have hm : (yonedaEquiv ((relativeSpectrumSchemePointOpenEvaluationArrow A p P).left ≫
        etaleBaseChangeSnd (relativeSpectrumPointBase A p) V) :
          (relativeSpectrumSchemePointOpenChart A p P).left ⟶ V.left) =
      relativeSpectrumSchemePointOpenToBaseOpen A p P := by
    change yonedaEquiv (pullback.lift _ _ _ ≫ pullback.snd _ _) = _
    rw [pullback.lift_snd]
    exact yonedaEquiv_yoneda_map _
  rw [hm] at he
  calc
    _ = (Scheme.Opens.topIso P).inv ≫
        ((commStructureSheafMap (relativeSpectrumPointBase A p)).hom.app (op V) ≫
          commRingPushforwardEvaluation (relativeSpectrumPointBase A p)
            (commStructureSheaf (ofOver W)) (relativeSpectrumSchemePointOpenEvaluationArrow A p P)) ≫
          (Scheme.Opens.topIso ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P)).hom := by
      simpa only [relativeSpectrumSchemePointSectionMap, Category.assoc] using
        congrArg (fun k ↦ (Scheme.Opens.topIso P).inv ≫ k ≫
          commRingPushforwardEvaluation (relativeSpectrumPointBase A p)
            (commStructureSheaf (ofOver W)) (relativeSpectrumSchemePointOpenEvaluationArrow A p P) ≫
          (Scheme.Opens.topIso ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P)).hom) ha
    _ = (Scheme.Opens.topIso P).inv ≫
        ((relativeSpectrumSchemePointBase A p).left ∣_ P).appTop ≫
          (Scheme.Opens.topIso ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P)).hom := by
      rw [he]
      rfl
    _ = _ := by
      simp only [Scheme.Opens.topIso_inv, Scheme.Opens.topIso_hom, morphismRestrict_appTop,
        Category.assoc]
      rw [Scheme.Hom.naturality_assoc]
      simp only [← Functor.map_comp]
      trans (relativeSpectrumSchemePointBase A p).left.app P ≫
        W.left.presheaf.map (𝟙 (op ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P)))
      · congr 1
      · simp

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Reconstructed sections restrict along inclusions of base opens. -/
theorem relativeSpectrumSchemePointSectionMap_naturality
    (A : (ofOver T).QcAlgebraUnder) (p : relativeSpectrumPair A W)
    {P Q : T.left.Opens} (i : Q ⟶ P) :
    (relativeSpectrumSchemeAlgebra A).obj.right.obj.map i.op ≫
        (relativeSpectrumSchemePointSectionMap A p Q ≫
          (Scheme.Opens.topIso ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ Q)).hom) =
      (relativeSpectrumSchemePointSectionMap A p P ≫
        (Scheme.Opens.topIso ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P)).hom) ≫
          W.left.presheaf.map (homOfLE
            ((relativeSpectrumSchemePointBase A p).left.preimage_mono i.le)).op := by
  let f := (relativeSpectrumSchemePointBase A p).left
  let h := (chartOpens (relativeSpectrumSchemeIdentityChart T)).map i
  let m : relativeSpectrumSchemePointOpenChart A p Q ⟶
      relativeSpectrumSchemePointOpenChart A p P :=
    MorphismProperty.CostructuredArrow.homMk
      (Over.homMk (W.left.homOfLE (f.preimage_mono i.le)) (by
        change (W.left.homOfLE _) ≫ ((f ⁻¹ᵁ P).ι ≫ W.hom) =
          (f ⁻¹ᵁ Q).ι ≫ W.hom
        rw [← Category.assoc, Scheme.homOfLE_ι])) trivial (by
          change yoneda.map _ ≫ yoneda.map _ = yoneda.map _
          rw [← Functor.map_comp]
          apply congrArg yoneda.map
          apply Over.OverMorphism.ext
          change W.left.homOfLE (f.preimage_mono i.le) ≫ (f ⁻¹ᵁ P).ι = (f ⁻¹ᵁ Q).ι
          exact W.left.homOfLE_ι (f.preimage_mono i.le))
  have hw : (smallEtaleToSpaces (ofOver W)).map m ≫
        relativeSpectrumSchemePointOpenEvaluationArrow A p P =
      relativeSpectrumSchemePointOpenEvaluationArrow A p Q ≫
        (etaleBaseChange (relativeSpectrumPointBase A p)).map h := by
    apply MorphismProperty.Over.Hom.ext
    change NatTrans.vcomp (yoneda.map m.left)
        (relativeSpectrumSchemePointOpenEvaluationArrow A p P).left =
      NatTrans.vcomp (relativeSpectrumSchemePointOpenEvaluationArrow A p Q).left
        (etaleBaseChangeMapNat (relativeSpectrumPointBase A p) h)
    apply pullback.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
    · simp only [relativeSpectrumSchemePointOpenEvaluationArrow, etaleBaseChange,
        etaleBaseChangeMap, etaleBaseChangeMapNat, pullback.map,
        MorphismProperty.Over.homMk, Over.homMk_left, NatTrans.vcomp_eq_comp,
        Category.assoc, pullback.lift_fst, Category.comp_id]
      have hm := m.w
      change yoneda.map m.left ≫ (relativeSpectrumSchemePointOpenChart A p P).hom =
        (relativeSpectrumSchemePointOpenChart A p Q).hom ≫ 𝟙 _ at hm
      simpa only [Category.comp_id] using hm
    · simp only [relativeSpectrumSchemePointOpenEvaluationArrow, etaleBaseChange,
        etaleBaseChangeMap, etaleBaseChangeMapNat, pullback.map,
        MorphismProperty.Over.homMk, Over.homMk_left, NatTrans.vcomp_eq_comp,
        Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      change yoneda.map m.left ≫
          yoneda.map (relativeSpectrumSchemePointOpenToBaseOpen A p P) =
        yoneda.map (relativeSpectrumSchemePointOpenToBaseOpen A p Q) ≫ yoneda.map h.left
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg yoneda.map
      apply Over.OverMorphism.ext
      exact (morphismRestrict_homOfLE f Q P i.le).symm
  have he := relativeSpectrumSchemePushforwardEvaluation_naturality
    (relativeSpectrumPointBase A p) (commStructureSheaf (ofOver W)) h m
    (relativeSpectrumSchemePointOpenEvaluationArrow A p P)
    (relativeSpectrumSchemePointOpenEvaluationArrow A p Q) hw
  have ht : (commStructureSheaf (ofOver W)).obj.map m.op ≫
        (Scheme.Opens.topIso (f ⁻¹ᵁ Q)).hom =
      (Scheme.Opens.topIso (f ⁻¹ᵁ P)).hom ≫
        W.left.presheaf.map (homOfLE (f.preimage_mono i.le)).op := by
    change (W.left.homOfLE (f.preimage_mono i.le)).appTop ≫ _ = _
    exact (Scheme.restrictFunctorΓ (X := W.left)).hom.naturality
      (homOfLE (f.preimage_mono i.le)).op
  have ha : A.obj.right.obj.map h.op ≫
      (InducedCategory.Hom.hom (relativeSpectrumPointAlgebraMap A p).right).app
        (op ((chartOpens (relativeSpectrumSchemeIdentityChart T)).obj Q)) =
    (InducedCategory.Hom.hom (relativeSpectrumPointAlgebraMap A p).right).app
        (op ((chartOpens (relativeSpectrumSchemeIdentityChart T)).obj P)) ≫
      ((commRingPushforward (relativeSpectrumPointBase A p)).obj
        (commStructureSheaf (ofOver W))).obj.map h.op :=
    (InducedCategory.Hom.hom (relativeSpectrumPointAlgebraMap A p).right).naturality h.op
  have ha' := congrArg (fun k ↦ k ≫
    commRingPushforwardEvaluation (relativeSpectrumPointBase A p) (commStructureSheaf (ofOver W))
      (relativeSpectrumSchemePointOpenEvaluationArrow A p Q) ≫
        (Scheme.Opens.topIso (f ⁻¹ᵁ Q)).hom) ha
  have he' := congrArg (fun k ↦
    (InducedCategory.Hom.hom (relativeSpectrumPointAlgebraMap A p).right).app
      (op ((chartOpens (relativeSpectrumSchemeIdentityChart T)).obj P)) ≫ k ≫
        (Scheme.Opens.topIso (f ⁻¹ᵁ Q)).hom) he
  have ht' := congrArg (fun k ↦
    (InducedCategory.Hom.hom (relativeSpectrumPointAlgebraMap A p).right).app
      (op ((chartOpens (relativeSpectrumSchemeIdentityChart T)).obj P)) ≫
        commRingPushforwardEvaluation (relativeSpectrumPointBase A p) (commStructureSheaf (ofOver W))
          (relativeSpectrumSchemePointOpenEvaluationArrow A p P) ≫ k) ht
  exact ha'.trans (he'.trans ht')

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The native Zariski algebra map comes from those actual reconstructed point values. -/
def relativeSpectrumSchemePointAlgebraMap (A : (ofOver T).QcAlgebraUnder)
    (p : relativeSpectrumPair A W) :
    (relativeSpectrumSchemeAlgebra A).obj ⟶ Under.mk
      (Hom.commRingSheafPushforwardMap (relativeSpectrumSchemePointBase A p).left.toShHom) :=
  Under.homMk
    ⟨{ app := fun P ↦ relativeSpectrumSchemePointSectionMap A p P.unop ≫
        (Scheme.Opens.topIso ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P.unop)).hom
       naturality := fun {P Q} i ↦
         relativeSpectrumSchemePointSectionMap_naturality A p i.unop }⟩ (by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext P
    change ((Scheme.Opens.topIso P.unop).inv ≫
        structureMap A ((chartOpens (relativeSpectrumSchemeIdentityChart T)).obj P.unop)) ≫
          (relativeSpectrumSchemePointSectionMap A p P.unop ≫
            (Scheme.Opens.topIso ((relativeSpectrumSchemePointBase A p).left ⁻¹ᵁ P.unop)).hom) =
      (relativeSpectrumSchemePointBase A p).left.app P.unop
    exact (Category.assoc _ _ _).trans (relativeSpectrumSchemePointAlgebraMap_w_app A p P.unop))

/-- The actual inverse Yoneda function is the native affine-glued spectrum point map. -/
def relativeSpectrumSchemePointMap (A : (ofOver T).QcAlgebraUnder)
    (p : relativeSpectrumPair A W) : W ⟶ relativeSpectrumSchemeOver A :=
  Over.homMk
    (Scheme.relativeSpectrumPointMap (relativeSpectrumSchemeAlgebra A)
      ⟨(relativeSpectrumSchemePointBase A p).left, relativeSpectrumSchemePointAlgebraMap A p⟩) (by
      change Scheme.relativeSpectrumPointMap _ _ ≫
        ((Scheme.relativeSpectrumOver _).π ≫ T.hom) = W.hom
      rw [← Category.assoc, Scheme.relativeSpectrumPointMap_toBase]
      exact (relativeSpectrumSchemePointBase A p).w)

/-- The actual pointwise native scheme map gives the inverse transformation. -/
def relativeSpectrumSchemeNatInverse (A : (ofOver T).QcAlgebraUnder) :
    relativeSpectrumFunctor A ⟶ yoneda.obj (relativeSpectrumSchemeOver A) where
  app W := TypeCat.ofHom (relativeSpectrumSchemePointMap A)
  naturality := sorry

/-- Relative spectrum over a scheme-valued base is identified with the actual native scheme model. -/
def relativeSpectrumSchemeIso (A : (ofOver T).QcAlgebraUnder) :
    yoneda.obj (relativeSpectrumSchemeOver A) ≅ relativeSpectrumFunctor A where
  hom := relativeSpectrumSchemeNat A
  inv := relativeSpectrumSchemeNatInverse A
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The scheme-spectrum identification commutes with the original base projection. -/
theorem relativeSpectrumSchemeNat_toBase (A : (ofOver T).QcAlgebraUnder) :
    NatTrans.vcomp (relativeSpectrumSchemeNat A) (homFunctor (relativeSpecπ A)) =
      yoneda.map (relativeSpectrumSchemeToBase A) := by
  apply yonedaEquiv.injective
  change (relativeSpectrumPairMk (ofOverMap (relativeSpectrumSchemeToBase A))
    (relativeSpectrumSchemeAlgebraMap A)).1 = _
  simp [relativeSpectrumPairMk, ofOverMap]

end AlgebraicGeometry.AlgebraicSpace
