module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Comparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.Restriction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Comparison morphisms for small-étale module restrictions

Cartesian evaluation presents restriction to the small étale site. A morphism
of the total category induces a module comparison by scalar compatibility and
the pullback-pushforward adjunction.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite Limits
open Functor RingedSite.Hom

noncomputable section

universe u v w

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- The coefficient map from an étale neighborhood to the structure ring of
its selected cartesian lift, induced by the identification of schemes. -/
def restrictRingHom {X : GroupoidsOver S} (x : X.total)
    (W : (X.p.obj x).left.Etale) :
    (Scheme.Etale.Small.structureSheaf (X.p.obj x).left).obj.obj (op W) ⟶
      (etaleStructureSheaf X).obj.obj (op ((smallEtaleEval x).obj W)) :=
  (forget₂ CommRingCat RingCat).map
    (Scheme.Γ.map
      (eqToHom (congrArg Over.left
        (@IsHomLift.domain_eq _ _ _ _ X.p _ _ _ _ (etaleOver x W).hom
          (smallEtaleEval_toBase x W)
          (Chosen.cartesianHom.isHomLift X.p (etaleOver x W).hom ⟨x, rfl⟩)))).op) ≫
    (etaleStructureSheafToPushforward X).inv.app (op ((smallEtaleEval x).obj W))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For the tautological space fibration, the evaluation coefficient map is
pullback along the inverse of the specified Cartesian chart comparison. -/
theorem smallEtaleChartLiftIso_restrictRingHom {A : AlgebraicSpace S}
    (U : AlgebraicSpace.smallEtaleSite A) (W : U.left.left.Etale) :
    restrictRingHom (toGroupoidsObj U) W =
      (etaleStructureSheaf A.toGroupoids).obj.map
        ((smallEtaleChartLiftIso U W).inv).op := by
  let p := A.toGroupoids.p
  letI := smallEtaleChartLiftIso_inv_isHomLift U W
  have hm := IsHomLift.fac' p (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W))
    (smallEtaleChartLiftIso U W).inv
  simp only [eqToHom_refl, Category.comp_id] at hm
  change _ = (forget₂ CommRingCat RingCat).map
    (Scheme.Γ.map ((p.map (smallEtaleChartLiftIso U W).inv).left).op)
  rw [hm]
  simp [restrictRingHom, etaleStructureSheafToPushforward]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The structure-ring morphism on the small étale site induced by cartesian evaluation. -/
def restrictRingNatTrans {X : GroupoidsOver S} (x : X.total) :
    (Scheme.Etale.Small.structureSheaf (X.p.obj x).left).obj ⟶
      restrictSmallEtale x (etaleStructureSheaf X).obj where
  app W := restrictRingHom x W.unop
  naturality := by
    intro V W f
    let b := (Over.iteratedSliceBackward (X.p.obj x)).map
      ((Scheme.Etale.forget (X.p.obj x).left).map f.unop)
    letI : X.p.IsHomLift b.left ((smallEtaleEval x).map f.unop) :=
      Cleavage.SliceSection.map_isHomLift (Cleavage.ofIsFibered X.p)
        (⟨x, rfl⟩ : X.p.Fiber (X.p.obj x)) b
    have hc := congrArg (fun a => a.left)
      (IsHomLift.fac' X.p b.left ((smallEtaleEval x).map f.unop))
    simp only [Over.comp_left, Over.eqToHom_left] at hc
    change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map f.unop.left.op) ≫
        (forget₂ CommRingCat RingCat).map (Scheme.Γ.map
          (eqToHom (congrArg Over.left (IsHomLift.domain_eq X.p
            (etaleOver x W.unop).hom (smallEtaleEval_toBase x W.unop)))).op) =
      (forget₂ CommRingCat RingCat).map (Scheme.Γ.map
          (eqToHom (congrArg Over.left (IsHomLift.domain_eq X.p
            (etaleOver x V.unop).hom (smallEtaleEval_toBase x V.unop)))).op) ≫
        (forget₂ CommRingCat RingCat).map
          (Scheme.Γ.map ((X.p.map ((smallEtaleEval x).map f.unop)).left).op)
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp]
    congr 2
    rw [hc]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The sheaf of modules obtained by cartesian evaluation and restriction of scalars. -/
def restrictEtale {X : GroupoidsOver S}
    (F : SheafOfModules.{u} (etaleStructureSheaf X)) (x : X.total) :
    SheafOfModules.{u} (Scheme.Etale.Small.structureSheaf (X.p.obj x).left) where
  val := (PresheafOfModules.pushforward (restrictRingNatTrans x)).obj F.val
  isSheaf := by
    let χ := Cleavage.ofIsFibered X.p
    let σ := Cleavage.SliceSection.cartesian X.toBasedCategory χ
      (X.p.obj x) ⟨x, rfl⟩
    letI : (Cleavage.SliceSection.total χ (X.p.obj x) ⟨x, rfl⟩).IsContinuous
        ((StandardTopology.etale.overTopology S).over (X.p.obj x)) X.etaleTopology := by
      have hσ : σ.toFunctor =
          Cleavage.SliceSection.total χ (X.p.obj x) ⟨x, rfl⟩ := rfl
      have htop : X.toBasedCategory.p.inheritedTopology
          (StandardTopology.etale.overTopology S) = X.etaleTopology := rfl
      simpa only [hσ, htop, Functor.inheritedTopology.overForget] using
        (CartesianBasedFunctor.inheritedTopology.isContinuous σ
          (StandardTopology.etale.overTopology S))
    letI : (smallEtaleEval x).IsContinuous
        (X.p.obj x).left.smallEtaleTopology X.etaleTopology := by
      unfold smallEtaleEval
      letI := Functor.isContinuous_comp (X.p.obj x).iteratedSliceBackward
        (Cleavage.SliceSection.total χ (X.p.obj x) ⟨x, rfl⟩)
        (StandardTopology.etale.overTopology (X.p.obj x).left)
        ((StandardTopology.etale.overTopology S).over (X.p.obj x)) X.etaleTopology
      exact Functor.isContinuous_comp (Scheme.Etale.forget (X.p.obj x).left) _
        (X.p.obj x).left.smallEtaleTopology
        (StandardTopology.etale.overTopology (X.p.obj x).left) X.etaleTopology
    exact (smallEtaleEval x).op_comp_isSheaf_of_isSheaf _ _ F.val.presheaf F.isSheaf

/-- Sections of evaluation restriction are sections at the selected cartesian
lift with scalars restricted along the scheme identification. -/
theorem restrictEtale_obj {X : GroupoidsOver S}
    (F : SheafOfModules.{u} (etaleStructureSheaf X)) (x : X.total)
    (W : (X.p.obj x).left.Etale) :
    (restrictEtale F x).val.obj (op W) =
      (ModuleCat.restrictScalars (restrictRingHom x W).hom).obj
        (F.val.obj (op ((smallEtaleEval x).obj W))) :=
  rfl

set_option maxHeartbeats 1600000 in
/-- The specified Cartesian identification used by the existing evaluation
comparison, exposed independently of the module being evaluated. -/
def restrictEtaleLiftIso {X : GroupoidsOver S} (x : X.total)
    (W : (X.p.obj x).left.Etale) :
    ((LocalizationGeometry.siteEquivalence X x).inverse.obj
      ((Scheme.Etale.forget (X.p.obj x).left).obj W)).left ≅
        (smallEtaleEval x).obj W := by
  let e := LocalizationGeometry.siteEquivalence X x
  let i := (X.p.obj x).iteratedSliceEquiv
  let B := (Scheme.Etale.forget (X.p.obj x).left).obj W
  let A := e.inverse.obj B
  let β : (Over.post X.p).obj A ≅ etaleOver x W :=
    i.fullyFaithfulFunctor.preimageIso
      (e.counitIso.app B ≪≫ (i.counitIso.app B).symm)
  let g := (Over.forget (X.p.obj x)).mapIso β
  exact @IsStronglyCartesian.domainIsoOfBaseIso _ _ _ _ X.p
    _ _ _ _ _ _ _ _ g (Over.w β.hom).symm
    (smallEtaleEval_toBase x W) A.hom
    (Chosen.cartesianHom.isStronglyCartesian X.p (etaleOver x W).hom ⟨x, rfl⟩)
    (FiberedSliceEquivalence.strong X.p A.hom)

section LiftCoherence

variable {X : GroupoidsOver S} (x : X.total)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The lift comparison commutes with the structural arrows to the base object. -/
theorem restrictEtaleLiftIso_hom_comp (W : (X.p.obj x).left.Etale) :
    (restrictEtaleLiftIso x W).hom ≫ smallEtaleEval_toBase x W =
      ((LocalizationGeometry.siteEquivalence X x).inverse.obj
        ((Scheme.Etale.forget (X.p.obj x).left).obj W)).hom := by
  let A := (LocalizationGeometry.siteEquivalence X x).inverse.obj
    ((Scheme.Etale.forget (X.p.obj x).left).obj W)
  letI : X.p.IsHomLift
      ((Over.post X.p).obj ((LocalizationGeometry.siteEquivalence X x).inverse.obj
        ((Scheme.Etale.forget (X.p.obj x).left).obj W))).hom
      ((LocalizationGeometry.siteEquivalence X x).inverse.obj
        ((Scheme.Etale.forget (X.p.obj x).left).obj W)).hom := by
    change X.p.IsHomLift (X.p.map A.hom) A.hom
    exact IsHomLift.map X.p A.hom
  dsimp only [restrictEtaleLiftIso, IsStronglyCartesian.domainIsoOfBaseIso]
  apply IsStronglyCartesian.fac

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The forward lift comparison projects to the localization counit, with the domain identification. -/
theorem restrictEtaleLiftIso_hom_base (W : (X.p.obj x).left.Etale) :
    (X.p.map (restrictEtaleLiftIso x W).hom).left =
      ((LocalizationGeometry.siteEquivalence X x).counitIso.app
        ((Scheme.Etale.forget (X.p.obj x).left).obj W)).hom.left ≫
      eqToHom (congrArg Over.left (IsHomLift.domain_eq X.p
        (etaleOver x W).hom (smallEtaleEval_toBase x W))).symm := by
  let e := LocalizationGeometry.siteEquivalence X x
  let i := (X.p.obj x).iteratedSliceEquiv
  let B := (Scheme.Etale.forget (X.p.obj x).left).obj W
  let β := i.fullyFaithfulFunctor.preimageIso
      (e.counitIso.app B ≪≫ (i.counitIso.app B).symm)
  let g := (Over.forget (X.p.obj x)).mapIso β
  letI : X.p.IsHomLift g.hom (restrictEtaleLiftIso x W).hom := by
    unfold restrictEtaleLiftIso
    infer_instance
  have hc := congrArg (fun a => a.left)
    (IsHomLift.fac' X.p g.hom (restrictEtaleLiftIso x W).hom)
  simp only [Over.comp_left, Over.eqToHom_left] at hc
  rw [hc]
  have hb := congrArg (fun a => a.left)
    (i.fullyFaithfulFunctor.map_preimage
      (e.counitIso.app B ≪≫ (i.counitIso.app B).symm).hom)
  change g.hom.left = _ at hb
  simp only [Iso.trans_hom, Iso.symm_hom, Over.comp_left] at hb
  rw [hb]
  simp [i, Over.iteratedSliceEquiv, Category.id_comp, Category.comp_id] <;> rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The inverse lift comparison cancels the localization counit on underlying schemes. -/
theorem restrictEtaleLiftIso_inv_base (W : (X.p.obj x).left.Etale) :
    (X.p.map (restrictEtaleLiftIso x W).inv).left ≫
      ((LocalizationGeometry.siteEquivalence X x).counitIso.app
        ((Scheme.Etale.forget (X.p.obj x).left).obj W)).hom.left =
      eqToHom (congrArg Over.left (IsHomLift.domain_eq X.p
        (etaleOver x W).hom (smallEtaleEval_toBase x W))) := by
  let hW := congrArg Over.left (IsHomLift.domain_eq X.p
    (etaleOver x W).hom (smallEtaleEval_toBase x W))
  apply (cancel_mono (eqToHom hW.symm)).mp
  rw [Category.assoc, ← restrictEtaleLiftIso_hom_base x W]
  rw [← Over.comp_left, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The forward lift comparisons commute with morphisms of étale neighborhoods. -/
theorem restrictEtaleLiftIso_hom_naturality {V W : (X.p.obj x).left.Etale} (f : V ⟶ W) :
    ((LocalizationGeometry.siteEquivalence X x).inverse.map
      ((Scheme.Etale.forget (X.p.obj x).left).map f)).left ≫
        (restrictEtaleLiftIso x W).hom =
      (restrictEtaleLiftIso x V).hom ≫ (smallEtaleEval x).map f := by
  let e := LocalizationGeometry.siteEquivalence X x
  let j := Scheme.Etale.forget (X.p.obj x).left
  let a := (e.inverse.map (j.map f)).left
  let b := (smallEtaleEval x).map f
  let hV := congrArg Over.left (IsHomLift.domain_eq X.p
    (etaleOver x V).hom (smallEtaleEval_toBase x V))
  let hW := congrArg Over.left (IsHomLift.domain_eq X.p
    (etaleOver x W).hom (smallEtaleEval_toBase x W))
  let d := (Over.iteratedSliceBackward (X.p.obj x)).map (j.map f)
  letI : X.p.IsHomLift d.left b :=
    Cleavage.SliceSection.map_isHomLift (Cleavage.ofIsFibered X.p)
      (⟨x, rfl⟩ : X.p.Fiber (X.p.obj x)) d
  have hb := congrArg (fun z => z.left) (IsHomLift.fac' X.p d.left b)
  simp only [Over.comp_left, Over.eqToHom_left] at hb
  change (X.p.map b).left = eqToHom hV ≫ f.left ≫ eqToHom hW.symm at hb
  have hn := congrArg (fun z => z.left) (e.counitIso.hom.naturality (j.map f))
  change (X.p.map a).left ≫ (e.counitIso.app (j.obj W)).hom.left =
    (e.counitIso.app (j.obj V)).hom.left ≫ f.left at hn
  have hp : X.p.map (a ≫ (restrictEtaleLiftIso x W).hom) =
      X.p.map ((restrictEtaleLiftIso x V).hom ≫ b) := by
    apply Over.OverMorphism.ext
    simp only [Functor.map_comp, Over.comp_left]
    rw [restrictEtaleLiftIso_hom_base, restrictEtaleLiftIso_hom_base, hb]
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp] using congrArg (fun z => z ≫ eqToHom hW.symm) hn
  letI := FiberedSliceEquivalence.strong X.p (smallEtaleEval_toBase x W)
  letI : X.p.IsHomLift (X.p.map (a ≫ (restrictEtaleLiftIso x W).hom))
      ((restrictEtaleLiftIso x V).hom ≫ b) := by
    rw [hp]
    exact IsHomLift.map X.p _
  apply IsStronglyCartesian.ext X.p (X.p.map (smallEtaleEval_toBase x W))
    (smallEtaleEval_toBase x W)
    (X.p.map (a ≫ (restrictEtaleLiftIso x W).hom))
  rw [Category.assoc, restrictEtaleLiftIso_hom_comp]
  have hbcomp : b ≫ smallEtaleEval_toBase x W = smallEtaleEval_toBase x V :=
    Cleavage.SliceSection.map_comp_cartesian (Cleavage.ofIsFibered X.p)
      (⟨x, rfl⟩ : X.p.Fiber (X.p.obj x)) d
  rw [Category.assoc, hbcomp, restrictEtaleLiftIso_hom_comp]
  exact Over.w (e.inverse.map (j.map f))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The inverse Cartesian section map respects the native localization and evaluation scalars. -/
theorem restrictEtaleLiftIso_linear (F : SheafOfModules.{u} (etaleStructureSheaf X)) :
    let L := (RingedSite.Hom.localizedRestriction (etaleRingedSite X) x).obj F
    let H := (Scheme.SiteRestriction.bigToEtale .etale (X.p.obj x).left
      etale_ne_zariski).modulePushforward.{u}
    let B := H.obj ((LocalizationAdjunction.left X x).obj L)
    ∀ W (r : (Scheme.Etale.Small.structureSheaf (X.p.obj x).left).obj.obj W)
      (m : B.val.obj W),
      F.val.map (restrictEtaleLiftIso x W.unop).inv.op (r • m) =
        r • (show (restrictEtale F x).val.obj W from
          F.val.map (restrictEtaleLiftIso x W.unop).inv.op m) := by
  dsimp only
  intro W r m
  let A := (LocalizationGeometry.siteEquivalence X x).inverse.obj
    ((Scheme.Etale.forget (X.p.obj x).left).obj W.unop)
  let c := ((LocalizationGeometry.siteEquivalence X x).counitIso.app
    ((Scheme.Etale.forget (X.p.obj x).left).obj W.unop)).hom.left
  change F.val.map (restrictEtaleLiftIso x W.unop).inv.op
      (((forget₂ CommRingCat RingCat).map (Scheme.Γ.map c.op)) r • (show F.val.obj (op A.left) from m)) =
    (restrictRingHom x W.unop) r • F.val.map (restrictEtaleLiftIso x W.unop).inv.op m
  rw [F.val.map_smul]
  have hc : (forget₂ CommRingCat RingCat).map (Scheme.Γ.map c.op) ≫
      (etaleStructureSheaf X).obj.map (restrictEtaleLiftIso x W.unop).inv.op =
      restrictRingHom x W.unop := by
    change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map c.op) ≫
      (forget₂ CommRingCat RingCat).map
        (Scheme.Γ.map ((X.p.map (restrictEtaleLiftIso x W.unop).inv).left).op) =
      (forget₂ CommRingCat RingCat).map (Scheme.Γ.map
        (eqToHom (congrArg Over.left (IsHomLift.domain_eq X.p
          (etaleOver x W.unop).hom (smallEtaleEval_toBase x W.unop)))).op)
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, restrictEtaleLiftIso_inv_base]
  exact congrArg (fun a => a • F.val.map (restrictEtaleLiftIso x W.unop).inv.op m)
    (congrArg (fun a => a r) hc)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The inverse lift comparisons commute with morphisms of étale neighborhoods. -/
theorem restrictEtaleLiftIso_inv_naturality {V W : (X.p.obj x).left.Etale} (f : V ⟶ W) :
    (restrictEtaleLiftIso x V).inv ≫
      ((LocalizationGeometry.siteEquivalence X x).inverse.map
        ((Scheme.Etale.forget (X.p.obj x).left).map f)).left =
      (smallEtaleEval x).map f ≫ (restrictEtaleLiftIso x W).inv := by
  have h := congrArg (fun a => (restrictEtaleLiftIso x V).inv ≫
    a ≫ (restrictEtaleLiftIso x W).inv) (restrictEtaleLiftIso_hom_naturality x f)
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Category.comp_id] using h

end LiftCoherence

set_option maxHeartbeats 1600000 in
/-- Canonical small-étale restriction is isomorphic to cartesian evaluation,
via uniqueness of the localization adjoint and cartesian lifts. -/
def restrictEtaleIso {X : GroupoidsOver S}
    (F : SheafOfModules.{u} (etaleStructureSheaf X)) (x : X.total) :
    (restrictModulesToSmallEtale X x).obj F ≅ restrictEtale F x := by
  let domainIso := restrictEtaleLiftIso x
  let L := (localizedRestriction (etaleRingedSite X) x).obj F
  let H := (Scheme.SiteRestriction.bigToEtale .etale (X.p.obj x).left
    etale_ne_zariski).modulePushforward.{u}
  let B := H.obj ((LocalizationAdjunction.left X x).obj L)
  let adjIso := H.mapIso ((Adjunction.leftAdjointUniq
    (modulePullbackPushforwardAdjunction (localizationToBigEtale X x))
    (LocalizationAdjunction.adjunction X x)).app L)
  let σ : ∀ W : (X.p.obj x).left.Etaleᵒᵖ,
      B.val.obj W ≃+ (restrictEtale F x).val.obj W := fun W =>
    (F.val.presheaf.mapIso (domainIso W.unop).op).symm.addCommGroupIsoToAddEquiv
  let IsLinear : Prop := ∀ W (r :
      (Scheme.Etale.Small.structureSheaf (X.p.obj x).left).obj.obj W)
      (m : B.val.obj W), σ W (r • m) = r • σ W m
  let component (h : IsLinear) (W : (X.p.obj x).left.Etaleᵒᵖ) :
      B.val.obj W ≅ (restrictEtale F x).val.obj W :=
    ((σ W).toLinearEquiv (h W)).toModuleIso
  have coherence : IsLinear ∧ ∀ (h : IsLinear)
      {V W : (X.p.obj x).left.Etaleᵒᵖ} (f : V ⟶ W),
      B.val.map f ≫ (ModuleCat.restrictScalars
          ((Scheme.Etale.Small.structureSheaf (X.p.obj x).left).obj.map f).hom).map
          (component h W).hom =
        (component h V).hom ≫ (restrictEtale F x).val.map f := by
    constructor
    · exact restrictEtaleLiftIso_linear x F
    · intro h V W f
      ext m
      change F.val.map (restrictEtaleLiftIso x W.unop).inv.op
          (F.val.map ((LocalizationGeometry.siteEquivalence X x).inverse.map
            ((Scheme.Etale.forget (X.p.obj x).left).map f.unop)).left.op m) =
        F.val.map ((smallEtaleEval x).map f.unop).op
          (F.val.map (restrictEtaleLiftIso x V.unop).inv.op m)
      rw [← F.val.map_comp_apply, ← F.val.map_comp_apply,
        ← op_comp, ← op_comp, restrictEtaleLiftIso_inv_naturality x f.unop]
  exact adjIso ≪≫ (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (component coherence.1)
      (fun {V W} f => coherence.2 coherence.1 f))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient maps of cartesian evaluation commute with the fill-in
of a small-étale base-change square and its structure-sheaf map. -/
theorem restrictRingHom_fillIn {X : GroupoidsOver S} {x y : X.total}
    (φ : x ⟶ y) (V' : (X.p.obj y).left.Etale) :
    ((etaleStructureSheaf X).obj.map (comparisonPushHom φ V').op).hom.comp
        (restrictRingHom y V').hom =
      (restrictRingHom x
          ((Scheme.smallEtalePullback (X.p.map φ).left).obj V')).hom.comp
        ((Scheme.Etale.Small.ringedHom (X.p.map φ).left).structureSheafMap.hom.app
          (op V')).hom := by
  letI : X.p.IsHomLift (comparisonPushOverHom φ V') (comparisonPushHom φ V') := by
    unfold comparisonPushHom
    infer_instance
  have hc := congrArg (fun a => a.left)
    (IsHomLift.fac' X.p (comparisonPushOverHom φ V') (comparisonPushHom φ V'))
  simp only [Over.comp_left, Over.eqToHom_left] at hc
  change (restrictRingHom y V' ≫
      (etaleStructureSheaf X).obj.map (comparisonPushHom φ V').op).hom =
    ((Scheme.Etale.Small.ringedHom (X.p.map φ).left).structureSheafMap.hom.app (op V') ≫
      restrictRingHom x ((Scheme.smallEtalePullback (X.p.map φ).left).obj V')).hom
  congr 1
  rw [Scheme.Etale.Small.ringedHom_structureSheafMap_app]
  change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map
      (eqToHom (congrArg Over.left (IsHomLift.domain_eq X.p (etaleOver y V').hom
        (smallEtaleEval_toBase y V')))).op) ≫
      (forget₂ CommRingCat RingCat).map
        (Scheme.Γ.map ((X.p.map (comparisonPushHom φ V')).left).op) =
    (forget₂ CommRingCat RingCat).map (Scheme.Γ.map
      (pullback.fst V'.hom (X.p.map φ).left).op) ≫
      (forget₂ CommRingCat RingCat).map (Scheme.Γ.map
        (eqToHom (congrArg Over.left (IsHomLift.domain_eq X.p
          (etaleOver x ((Scheme.smallEtalePullback (X.p.map φ).left).obj V')).hom
          (smallEtaleEval_toBase x ((Scheme.smallEtalePullback (X.p.map φ).left).obj V'))))).op)
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp]
  congr 2
  rw [hc]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Cartesian fill-ins commute with maps of étale neighborhoods. -/
theorem comparisonPushHom_neighborhood_naturality {X : GroupoidsOver S}
    {x y : X.total} (φ : x ⟶ y) {V W : (X.p.obj y).left.Etale} (f : V ⟶ W) :
    (smallEtaleEval x).map ((Scheme.smallEtalePullback (X.p.map φ).left).map f) ≫
        comparisonPushHom φ W =
      comparisonPushHom φ V ≫ (smallEtaleEval y).map f := by
  let a := (X.p.map φ).left
  let g := (Scheme.smallEtalePullback a).map f
  let bx := (Over.iteratedSliceBackward (X.p.obj x)).map
    ((Scheme.Etale.forget (X.p.obj x).left).map g)
  let by' := (Over.iteratedSliceBackward (X.p.obj y)).map
    ((Scheme.Etale.forget (X.p.obj y).left).map f)
  letI : X.p.IsHomLift bx.left ((smallEtaleEval x).map g) :=
    Cleavage.SliceSection.map_isHomLift (Cleavage.ofIsFibered X.p)
      (⟨x, rfl⟩ : X.p.Fiber (X.p.obj x)) bx
  letI : X.p.IsHomLift by'.left ((smallEtaleEval y).map f) :=
    Cleavage.SliceSection.map_isHomLift (Cleavage.ofIsFibered X.p)
      (⟨y, rfl⟩ : X.p.Fiber (X.p.obj y)) by'
  letI : X.p.IsHomLift (comparisonPushOverHom φ V) (comparisonPushHom φ V) := by
    unfold comparisonPushHom
    infer_instance
  letI : X.p.IsHomLift (comparisonPushOverHom φ W) (comparisonPushHom φ W) := by
    unfold comparisonPushHom
    infer_instance
  have hb : bx.left ≫ comparisonPushOverHom φ W =
      comparisonPushOverHom φ V ≫ by'.left := by
    apply Over.OverMorphism.ext
    change g.left ≫ pullback.fst W.hom a = pullback.fst V.hom a ≫ f.left
    exact pullback.lift_fst _ _ _
  letI : X.p.IsHomLift (bx.left ≫ comparisonPushOverHom φ W)
      ((smallEtaleEval x).map g ≫ comparisonPushHom φ W) := by
    infer_instance
  letI : X.p.IsHomLift (bx.left ≫ comparisonPushOverHom φ W)
      (comparisonPushHom φ V ≫ (smallEtaleEval y).map f) := by
    rw [hb]
    infer_instance
  have heval : ∀ (z : X.total) {P Q : (X.p.obj z).left.Etale} (k : P ⟶ Q),
      (smallEtaleEval z).map k ≫ smallEtaleEval_toBase z Q =
        smallEtaleEval_toBase z P := by
    intro z P Q k
    exact Cleavage.SliceSection.map_comp_cartesian (Cleavage.ofIsFibered X.p)
      (⟨z, rfl⟩ : X.p.Fiber (X.p.obj z))
      ((Over.iteratedSliceBackward (X.p.obj z)).map
        ((Scheme.Etale.forget (X.p.obj z).left).map k))
  have hcomp : ∀ Z : (X.p.obj y).left.Etale,
      comparisonPushHom φ Z ≫ smallEtaleEval_toBase y Z =
        smallEtaleEval_toBase x ((Scheme.smallEtalePullback a).obj Z) ≫ φ := by
    intro Z
    unfold comparisonPushHom
    exact IsStronglyCartesian.fac _ _ _ _ _
  apply IsStronglyCartesian.ext X.p (etaleOver y W).hom
    (smallEtaleEval_toBase y W) (bx.left ≫ comparisonPushOverHom φ W)
  calc
    _ = smallEtaleEval_toBase x ((Scheme.smallEtalePullback a).obj V) ≫ φ := by
      rw [Category.assoc, hcomp, ← Category.assoc, heval]
    _ = _ := by rw [Category.assoc, heval, hcomp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The push-form comparison on evaluation restrictions has components given
by contravariant application to the cartesian fill-in, with compatible scalars. -/
def moduleComparisonPushforwardOnEvaluation {X : GroupoidsOver S} {x y : X.total}
    (φ : x ⟶ y) (F : SheafOfModules.{u} (etaleStructureSheaf X)) :
    restrictEtale F y ⟶
      ((Scheme.Etale.Small.ringedHom (X.p.map φ).left).modulePushforward.{u}).obj
        (restrictEtale F x) where
  val :=
    { app := fun V' ↦
        let a := (X.p.map φ).left
        let U' := (Scheme.smallEtalePullback a).obj V'.unop
        let αy := (restrictRingHom y V'.unop).hom
        let αx := (restrictRingHom x U').hom
        let φring :=
          ((etaleStructureSheaf X).obj.map (comparisonPushHom φ V'.unop).op).hom
        let aSharp :=
          ((Scheme.Etale.Small.ringedHom a).structureSheafMap.hom.app V').hom
        (ModuleCat.restrictScalars αy).map (F.val.map (comparisonPushHom φ V'.unop).op) ≫
          (ModuleCat.restrictScalarsComp'App αy φring (φring.comp αy) rfl _).inv ≫
            (ModuleCat.restrictScalarsCongr
                (restrictRingHom_fillIn φ V'.unop)).hom.app _ ≫
              (ModuleCat.restrictScalarsComp'App aSharp αx (αx.comp aSharp) rfl _).hom
      naturality := by
        intro V W f
        ext m
        change F.val.map (comparisonPushHom φ W.unop).op
            (F.val.map ((smallEtaleEval y).map f.unop).op m) =
          F.val.map ((smallEtaleEval x).map
            ((Scheme.smallEtalePullback (X.p.map φ).left).map f.unop)).op
              (F.val.map (comparisonPushHom φ V.unop).op m)
        rw [← F.val.map_comp_apply, ← F.val.map_comp_apply,
          ← op_comp, ← op_comp, comparisonPushHom_neighborhood_naturality φ f.unop] }

/-- The push-form comparison between canonical restrictions is the
cartesian evaluation comparison transported through the restriction isomorphisms. -/
def moduleComparisonPushforward {X : GroupoidsOver S} {x y : X.total}
    (φ : x ⟶ y) (F : SheafOfModules.{u} (etaleStructureSheaf X)) :
    (restrictModulesToSmallEtale X y).obj F ⟶
      ((Scheme.Etale.Small.ringedHom (X.p.map φ).left).modulePushforward.{u}).obj
        ((restrictModulesToSmallEtale X x).obj F) :=
  (restrictEtaleIso F y).hom ≫ moduleComparisonPushforwardOnEvaluation φ F ≫
    ((Scheme.Etale.Small.ringedHom (X.p.map φ).left).modulePushforward.{u}).map
      (restrictEtaleIso F x).inv

/-- Under the restriction identifications, the section map of the push-form
comparison is contravariant application to the cartesian fill-in. -/
theorem moduleComparisonPushforward_app {X : GroupoidsOver S} {x y : X.total}
    (φ : x ⟶ y) (F : SheafOfModules.{u} (etaleStructureSheaf X))
    (V' : (X.p.obj y).left.Etale)
    (m : ((restrictModulesToSmallEtale X y).obj F).val.obj (op V')) :
    ((moduleComparisonPushforward φ F ≫
        ((Scheme.Etale.Small.ringedHom (X.p.map φ).left).modulePushforward.{u}).map
          (restrictEtaleIso F x).hom).val.app (op V')) m =
      (F.val.map (comparisonPushHom φ V').op).hom
        ((restrictEtaleIso F y).hom.val.app (op V') m) :=
  by
    have h : moduleComparisonPushforward φ F ≫
        ((Scheme.Etale.Small.ringedHom (X.p.map φ).left).modulePushforward.{u}).map
          (restrictEtaleIso F x).hom =
        (restrictEtaleIso F y).hom ≫ moduleComparisonPushforwardOnEvaluation φ F := by
      simp only [moduleComparisonPushforward, Category.assoc, ← Functor.map_comp,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
    rw [h]
    rfl

/-- A morphism of a groupoid fibration induces the module comparison from
the small-étale pullback of the target restriction to the source restriction. -/
def moduleComparison {X : GroupoidsOver S} {x y : X.total} (φ : x ⟶ y)
    (F : SheafOfModules.{u} (etaleStructureSheaf X)) :
    ((Scheme.Etale.Small.ringedHom (X.p.map φ).left).modulePullback.{u}).obj
        ((restrictModulesToSmallEtale X y).obj F) ⟶
      (restrictModulesToSmallEtale X x).obj F :=
  (modulePullbackHomEquiv (Scheme.Etale.Small.ringedHom (X.p.map φ).left)
      ((restrictModulesToSmallEtale X y).obj F)
      ((restrictModulesToSmallEtale X x).obj F)).symm
    (moduleComparisonPushforward φ F)

/-- The module comparison is the adjunct of the transported cartesian
section comparison under small-étale module pullback and pushforward. -/
theorem moduleComparison_adjunct {X : GroupoidsOver S} {x y : X.total}
    (φ : x ⟶ y) (F : SheafOfModules.{u} (etaleStructureSheaf X)) :
    modulePullbackHomEquiv (Scheme.Etale.Small.ringedHom (X.p.map φ).left)
        ((restrictModulesToSmallEtale X y).obj F)
        ((restrictModulesToSmallEtale X x).obj F)
        (moduleComparison φ F) =
      moduleComparisonPushforward φ F :=
  (modulePullbackHomEquiv (Scheme.Etale.Small.ringedHom (X.p.map φ).left)
      ((restrictModulesToSmallEtale X y).obj F)
      ((restrictModulesToSmallEtale X x).obj F)).apply_symm_apply
    (moduleComparisonPushforward φ F)

/-- Transposing the module comparison and evaluating gives exactly the
Cartesian section map, for every morphism of the total category. -/
theorem moduleComparison_adjunct_app {X : GroupoidsOver S} {x y : X.total}
    (φ : x ⟶ y) (F : etaleModules X) (W : (X.p.obj y).left.Etale)
    (m : ((restrictModulesToSmallEtale X y).obj F).val.obj (op W)) :
    (((modulePullbackHomEquiv (Scheme.Etale.Small.ringedHom (X.p.map φ).left)
        ((restrictModulesToSmallEtale X y).obj F)
        ((restrictModulesToSmallEtale X x).obj F) (moduleComparison φ F)) ≫
      ((Scheme.Etale.Small.ringedHom (X.p.map φ).left).modulePushforward.{u}).map
        (restrictEtaleIso F x).hom).val.app (op W)) m =
      F.val.map (comparisonPushHom φ W).op
        ((restrictEtaleIso F y).hom.val.app (op W) m) := by
  rw [moduleComparison_adjunct]
  exact moduleComparisonPushforward_app φ F W m


section ChartComparison

open scoped Bicategory

set_option backward.isDefEq.respectTransparency false

/-- The chart-to-Cartesian comparison for an actual representing equivalence.
The base reindexing is the equality supplied by that equivalence. -/
def representedChartEvaluationIso {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A) :
    smallEtaleChartFunctor U ⋙ smallEtaleFunctor A X e ≅
      transportEtaleFunctor e.hom (toGroupoidsObj U) ⋙
        smallEtaleEval ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
          (toGroupoidsObj U)) :=
  isoWhiskerRight (smallEtaleChartEvaluationIso U)
      (FiberedCategoryOver.Groupoids.toFunctor e.hom) ≪≫
    smallEtaleEval_map e.hom (toGroupoidsObj U)

/-- The represented chart comparison is the factorization of the actual
chart structural arrow through the selected evaluation lift. -/
@[reassoc]
theorem representedChartEvaluationIso_hom_comp
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    (W : U.left.left.Etale) :
    (representedChartEvaluationIso e U).hom.app W ≫
        smallEtaleEval_toBase
          ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj (toGroupoidsObj U))
          (transportEtale e.hom (toGroupoidsObj U) W) =
      (FiberedCategoryOver.Groupoids.toFunctor e.hom).map
        (toGroupoidsMap (smallEtaleChartToBase U W)) := by
  change ((FiberedCategoryOver.Groupoids.toFunctor e.hom).map
      (smallEtaleChartLiftIso U W).hom ≫
      smallEtaleEval_map_app e.hom (toGroupoidsObj U) W) ≫ _ = _
  rw [Category.assoc, smallEtaleEval_map_app_triangle, ← Functor.map_comp,
    smallEtaleChartLiftIso_hom_comp]

/-- The inverse represented comparison factors the selected evaluation
lift through the actual chart structural arrow. -/
@[reassoc]
theorem representedChartEvaluationIso_inv_comp
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    (W : U.left.left.Etale) :
    (representedChartEvaluationIso e U).inv.app W ≫
        (FiberedCategoryOver.Groupoids.toFunctor e.hom).map
          (toGroupoidsMap (smallEtaleChartToBase U W)) =
      smallEtaleEval_toBase
        ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj (toGroupoidsObj U))
        (transportEtale e.hom (toGroupoidsObj U) W) := by
  rw [← representedChartEvaluationIso_hom_comp e U W]
  simp

/-- Restriction through an algebraic space and a scheme chart agrees on
presheaves with Cartesian evaluation at the corresponding total object.
The two maps are contravariant application to the specified factorizations. -/
def representedChartPresheafIso {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    {C : Type v} [Category.{w} C] (F : X.totalᵒᵖ ⥤ C) :
    (smallEtaleChartFunctor U ⋙ smallEtaleFunctor A X e).op ⋙ F ≅
      (transportEtaleFunctor e.hom (toGroupoidsObj U)).op ⋙
        restrictSmallEtale ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
          (toGroupoidsObj U)) F :=
  isoWhiskerRight (NatIso.op (representedChartEvaluationIso e U)).symm F

/-- Forward section formula for the represented chart comparison. -/
theorem representedChartPresheafIso_hom_app {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    {C : Type v} [Category.{w} C] (F : X.totalᵒᵖ ⥤ C) (W : U.left.left.Etale) :
    (representedChartPresheafIso e U F).hom.app (op W) =
      F.map ((representedChartEvaluationIso e U).inv.app W).op := rfl

/-- Reverse section formula for the represented chart comparison. -/
theorem representedChartPresheafIso_inv_app {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    {C : Type v} [Category.{w} C] (F : X.totalᵒᵖ ⥤ C) (W : U.left.left.Etale) :
    (representedChartPresheafIso e U F).inv.app (op W) =
      F.map ((representedChartEvaluationIso e U).hom.app W).op := rfl

/-- The chart comparison commutes with morphisms of presheaves; in
particular it commutes with the underlying morphisms of module sheaves. -/
theorem representedChartPresheafIso_naturality {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    {C : Type v} [Category.{w} C] {F G : X.totalᵒᵖ ⥤ C} (a : F ⟶ G) :
    whiskerLeft (smallEtaleChartFunctor U ⋙ smallEtaleFunctor A X e).op a ≫
        (representedChartPresheafIso e U G).hom =
      (representedChartPresheafIso e U F).hom ≫
        whiskerLeft ((transportEtaleFunctor e.hom (toGroupoidsObj U)).op ⋙
          (smallEtaleEval ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
            (toGroupoidsObj U))).op) a := by
  ext W
  exact (a.naturality ((representedChartEvaluationIso e U).inv.app W.unop).op).symm

/-- The abelian-group presheaf of double module restriction is canonically
identified with the underlying presheaf of the existing evaluation restriction.
Scalar compatibility is a separate requirement for a module isomorphism. -/
def restrictModulesToChartEvaluationSectionsIso {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    (F : etaleModules X) :
    ((restrictModulesToChart e U).obj F).val.presheaf ≅
      (transportEtaleFunctor e.hom (toGroupoidsObj U)).op ⋙
        (restrictEtale F ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
          (toGroupoidsObj U))).val.presheaf :=
  restrictModulesToChartSectionsIso e U F ≪≫
    representedChartPresheafIso e U F.val.presheaf

/-- The forward section formula for double module restriction is application
to the inverse of the specified Cartesian comparison. -/
theorem restrictModulesToChartEvaluationSectionsIso_hom_app
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    (F : etaleModules X) (W : U.left.left.Etale) :
    (restrictModulesToChartEvaluationSectionsIso e U F).hom.app (op W) =
      F.val.presheaf.map ((representedChartEvaluationIso e U).inv.app W).op := rfl

/-- The reverse section formula uses the forward Cartesian factorization. -/
theorem restrictModulesToChartEvaluationSectionsIso_inv_app
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    (F : etaleModules X) (W : U.left.left.Etale) :
    (restrictModulesToChartEvaluationSectionsIso e U F).inv.app (op W) =
      F.val.presheaf.map ((representedChartEvaluationIso e U).hom.app W).op := rfl

set_option maxHeartbeats 1600000 in
/-- Double-restriction evaluation commutes with actual module morphisms
on the underlying abelian-group presheaves. -/
theorem restrictModulesToChartEvaluationSectionsIso_naturality
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    {F G : etaleModules X} (a : F ⟶ G) :
    (PresheafOfModules.toPresheaf _).map ((restrictModulesToChart e U).map a).val ≫
        (restrictModulesToChartEvaluationSectionsIso e U G).hom =
      (restrictModulesToChartEvaluationSectionsIso e U F).hom ≫
        whiskerLeft ((transportEtaleFunctor e.hom (toGroupoidsObj U)).op ⋙
          (smallEtaleEval ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
            (toGroupoidsObj U))).op)
          ((PresheafOfModules.toPresheaf _).map a.val) :=
  representedChartPresheafIso_naturality e U
    ((PresheafOfModules.toPresheaf _).map a.val)

/-- The underlying abelian-group comparison with the existing canonical
small-étale module restriction, using its specified evaluation comparison. -/
def restrictModulesToChartCanonicalSectionsIso {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    (F : etaleModules X) :
    ((restrictModulesToChart e U).obj F).val.presheaf ≅
      (transportEtaleFunctor e.hom (toGroupoidsObj U)).op ⋙
        ((restrictModulesToSmallEtale X
          ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
            (toGroupoidsObj U))).obj F).val.presheaf :=
  restrictModulesToChartEvaluationSectionsIso e U F ≪≫
    isoWhiskerLeft (transportEtaleFunctor e.hom (toGroupoidsObj U)).op
      ((PresheafOfModules.toPresheaf _).mapIso
        ((SheafOfModules.forget _).mapIso
          (restrictEtaleIso F ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
            (toGroupoidsObj U))).symm))


set_option maxHeartbeats 1600000 in
/-- Forward sections of the canonical comparison are Cartesian evaluation
followed by the inverse of the existing evaluation identification. -/
theorem restrictModulesToChartCanonicalSectionsIso_hom_app
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    (F : etaleModules X) (W : U.left.left.Etale) :
    (restrictModulesToChartCanonicalSectionsIso e U F).hom.app (op W) =
      F.val.presheaf.map ((representedChartEvaluationIso e U).inv.app W).op ≫
        ((PresheafOfModules.toPresheaf _).map
          (restrictEtaleIso F ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
            (toGroupoidsObj U))).inv.val).app
          (op (transportEtale e.hom (toGroupoidsObj U) W)) := rfl

set_option maxHeartbeats 1600000 in
/-- Reverse sections use the forward evaluation identification followed by
the other specified Cartesian factorization. -/
theorem restrictModulesToChartCanonicalSectionsIso_inv_app
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : AlgebraicSpace.smallEtaleSite A)
    (F : etaleModules X) (W : U.left.left.Etale) :
    (restrictModulesToChartCanonicalSectionsIso e U F).inv.app (op W) =
      ((PresheafOfModules.toPresheaf _).map
          (restrictEtaleIso F ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
            (toGroupoidsObj U))).hom.val).app
          (op (transportEtale e.hom (toGroupoidsObj U) W)) ≫
        (representedChartPresheafIso e U F.val.presheaf).inv.app (op W) := rfl

end ChartComparison

section ChartModules

open scoped Bicategory

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000 in
/-- Equality transport of scheme small étale sites, using the actual equality of bases. -/
def smallEtaleSchemeTransport {T U : Scheme.{u}} (h : T = U) : U.Etale ⥤ T.Etale :=
  (eqToIso (congrArg (fun V : Scheme.{u} => Cat.of V.Etale) h.symm)).hom.toFunctor

set_option maxHeartbeats 1600000 in
/-- Equality transport preserves the small étale topology. -/
instance smallEtaleSchemeTransport_isContinuous {T U : Scheme.{u}} (h : T = U) :
    (smallEtaleSchemeTransport h).IsContinuous U.smallEtaleTopology T.smallEtaleTopology := by
  cases h
  exact (inferInstance : (𝟭 T.Etale).IsContinuous T.smallEtaleTopology T.smallEtaleTopology)

set_option maxHeartbeats 1600000 in
/-- The coefficient map of equality transport; it is the identity when the base equality is reflexive. -/
def smallEtaleSchemeTransportCoefficient {T U : Scheme.{u}} (h : T = U) :
    Scheme.Etale.Small.structureSheaf U ⟶
      ((smallEtaleSchemeTransport h).sheafPushforwardContinuous RingCat U.smallEtaleTopology
        T.smallEtaleTopology).obj (Scheme.Etale.Small.structureSheaf T) := by
  subst h
  exact 𝟙 _

set_option maxHeartbeats 1600000 in
/-- Transport module sheaves together with their structure-ring action along equality of schemes. -/
def smallEtaleSchemeModuleTransport {T U : Scheme.{u}} (h : T = U) :
    SheafOfModules.{u} (Scheme.Etale.Small.structureSheaf T) ⥤
      SheafOfModules.{u} (Scheme.Etale.Small.structureSheaf U) :=
  SheafOfModules.pushforward.{u} (smallEtaleSchemeTransportCoefficient h)

set_option maxHeartbeats 1600000 in
/-- Equality transport preserves the domain scheme of a neighborhood. -/
theorem smallEtaleSchemeTransport_domain_eq {T U : Scheme.{u}} (h : T = U) (W : U.Etale) :
    ((smallEtaleSchemeTransport h).obj W).left = W.left := by subst h; rfl

set_option maxHeartbeats 1600000 in
/-- On sections, coefficient transport is global-sections pullback along the domain identification. -/
theorem smallEtaleSchemeTransportCoefficient_app {T U : Scheme.{u}} (h : T = U) (W : U.Etale) :
    (smallEtaleSchemeTransportCoefficient h).hom.app (op W) =
      (forget₂ CommRingCat RingCat).map
        (Scheme.Γ.map (eqToHom (smallEtaleSchemeTransport_domain_eq h W)).op) := by
  subst h
  change 𝟙 _ = (forget₂ CommRingCat RingCat).map (Scheme.Γ.map (𝟙 _).op)
  simp

set_option maxHeartbeats 1600000 in
/-- The specified comparison for a based functor lies over the identity of the étale domain. -/
theorem smallEtaleEval_map_app_isHomLift {S : Scheme.{u}} {Y X : GroupoidsOver S} (f : Y ⟶ X)
    (y : Y.total) (W : (Y.p.obj y).left.Etale) :
    X.p.IsHomLift (𝟙 ((etaleOver ((FiberedCategoryOver.Groupoids.toFunctor f).obj y)
      (transportEtale f y W)).left)) (smallEtaleEval_map_app f y W) := by
  unfold smallEtaleEval_map_app
  apply (IsHomLift.lift_eqToHom_comp_iff X.p (𝟙 _) _ _).mp
  simpa only [Category.comp_id] using
    (IsStronglyCartesian.map_isHomLift (p := X.p) _ _ _ _)

set_option maxHeartbeats 1600000 in
/-- The represented Cartesian comparison projects to the identification of its domains. -/
theorem representedChartEvaluationIso_over {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) (W : U.left.left.Etale) :
    ∃ h : X.p.obj ((smallEtaleChartFunctor U ⋙ smallEtaleFunctor A X e).obj W) =
      X.p.obj ((smallEtaleEval ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
        (toGroupoidsObj U))).obj (transportEtale e.hom (toGroupoidsObj U) W)),
      X.p.map ((representedChartEvaluationIso e U).hom.app W) = eqToHom h := by
  let j := FiberedCategoryOver.Groupoids.toFunctor e.hom
  let q := A.toGroupoids.p
  letI := smallEtaleChartLiftIso_hom_isHomLift U W
  letI := smallEtaleEval_map_app_isHomLift e.hom (toGroupoidsObj U) W
  have hα := IsHomLift.fac' q (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W))
    (smallEtaleChartLiftIso U W).hom
  have hμ := IsHomLift.fac' X.p (𝟙 ((etaleOver (j.obj (toGroupoidsObj U))
    (transportEtale e.hom (toGroupoidsObj U) W)).left))
      (smallEtaleEval_map_app e.hom (toGroupoidsObj U) W)
  have hj := Functor.congr_hom (FiberedCategoryOver.Groupoids.comm e.hom)
    (smallEtaleChartLiftIso U W).hom
  dsimp only [Functor.comp_map] at hj
  refine ⟨(Functor.congr_obj (FiberedCategoryOver.Groupoids.comm e.hom) _).trans
    ((IsHomLift.domain_eq q (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W))
        (smallEtaleChartLiftIso U W).hom).trans
      ((IsHomLift.codomain_eq q (𝟙 (AlgebraicSpace.schemeEtaleOverObj U.left W))
          (smallEtaleChartLiftIso U W).hom).symm.trans
        ((Functor.congr_obj (FiberedCategoryOver.Groupoids.comm e.hom) _).symm.trans
          ((IsHomLift.domain_eq X.p
              (𝟙 ((etaleOver (j.obj (toGroupoidsObj U))
                (transportEtale e.hom (toGroupoidsObj U) W)).left))
              (smallEtaleEval_map_app e.hom (toGroupoidsObj U) W)).trans
            (IsHomLift.codomain_eq X.p
              (𝟙 ((etaleOver (j.obj (toGroupoidsObj U))
                (transportEtale e.hom (toGroupoidsObj U) W)).left))
              (smallEtaleEval_map_app e.hom (toGroupoidsObj U) W)).symm)))), ?_⟩
  change X.p.map (j.map (smallEtaleChartLiftIso U W).hom ≫
    smallEtaleEval_map_app e.hom (toGroupoidsObj U) W) = _
  rw [X.p.map_comp, hj, hα, hμ]
  simp only [Category.comp_id, Category.id_comp, eqToHom_trans_assoc, eqToHom_trans]

set_option maxHeartbeats 1600000 in
/-- For an arbitrary representing equivalence, the pi coefficient map followed by the inverse Cartesian comparison is the transported evaluation coefficient map. -/
theorem representedChartEvaluationIso_coefficient {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) (W : U.left.left.Etale) :
    (GroupoidsOver.pi A X e).structureSheafMap.hom.app
        (op ((smallEtaleChartFunctor U).obj W)) ≫
      (etaleStructureSheaf X).obj.map ((representedChartEvaluationIso e U).inv.app W).op =
    (smallEtaleSchemeTransportCoefficient (map_obj_left_eq e.hom (toGroupoidsObj U))).hom.app (op W) ≫
      restrictRingHom ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj (toGroupoidsObj U))
        (transportEtale e.hom (toGroupoidsObj U) W) := by
  obtain ⟨h, hβ⟩ := representedChartEvaluationIso_over e U W
  have hβinv : X.p.map ((representedChartEvaluationIso e U).inv.app W) = eqToHom h.symm := by
    apply (cancel_mono (X.p.map ((representedChartEvaluationIso e U).hom.app W))).mp
    rw [← X.p.map_comp]
    simp [hβ]
  rw [smallEtaleSchemeTransportCoefficient_app]
  simp only [pi_structureSheafMap_app]
  change (forget₂ CommRingCat RingCat).map (Scheme.Γ.map
      ((smallEtaleFunctor_toScheme A X e).app ((smallEtaleChartFunctor U).obj W)).op) ≫
      (forget₂ CommRingCat RingCat).map (Scheme.Γ.map
        ((X.p.map ((representedChartEvaluationIso e U).inv.app W)).left).op) = _
  rw [hβinv]
  simp [restrictRingHom, etaleStructureSheafToPushforward, smallEtaleFunctor_toScheme,
    smallEtaleFunctor_p, smallEtaleSchemeTransportCoefficient_app, ← Functor.map_comp, ← op_comp]
  erw [Category.comp_id, ← (forget₂ CommRingCat RingCat).map_comp]
  congr 1
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
  simp only [eqToHom_trans]

set_option maxHeartbeats 1600000 in
/-- The actual composite coefficient map for restriction through a space and a scheme chart. -/
def restrictModulesToChartCoefficient {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) :
    (Scheme.Etale.Small.structureSheaf U.left.left).obj ⟶
      (smallEtaleChartFunctor U ⋙ smallEtaleFunctor A X e).op ⋙
        (etaleStructureSheaf X).obj :=
  (AlgebraicSpace.schemeEtaleRingedHom U.left).structureSheafMap.hom ≫
    whiskerLeft (AlgebraicSpace.schemeEtaleToSmallEtale U.left).op
      (@AlgebraicSpace.Modules.restrictStructureMap S (AlgebraicSpace.ofOver U.left) A
        U.hom U.prop).hom ≫
    whiskerLeft (smallEtaleChartFunctor U).op (GroupoidsOver.pi A X e).structureSheafMap.hom

set_option maxHeartbeats 1600000 in
/-- The two chart restriction steps are the identity on coefficients, leaving the pi coefficient map. -/
theorem restrictModulesToChartCoefficient_app {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) (W : U.left.left.Etale) :
    (restrictModulesToChartCoefficient e U).app (op W) =
      (GroupoidsOver.pi A X e).structureSheafMap.hom.app
        (op ((smallEtaleChartFunctor U).obj W)) := by
  change ((forget₂ CommRingCat RingCat).map (Scheme.Γ.map (𝟙 W.left).op) ≫ 𝟙 _) ≫ _ = _
  simp
  rfl

set_option maxHeartbeats 1600000 in
/-- The specified Cartesian section comparison, with both module carriers retained in its type. -/
def restrictModulesToChartEvaluationAddEquiv {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) (F : etaleModules X)
    (W : U.left.left.Etaleᵒᵖ) :
    ((restrictModulesToChart e U).obj F).val.obj W ≃+
      ((smallEtaleSchemeModuleTransport (map_obj_left_eq e.hom (toGroupoidsObj U))).obj
        (restrictEtale F ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
          (toGroupoidsObj U)))).val.obj W :=
  ((restrictModulesToChartEvaluationSectionsIso e U F).app W).addCommGroupIsoToAddEquiv

set_option maxHeartbeats 1600000 in
/-- The actual composite coefficient maps make the Cartesian section comparison linear. -/
theorem restrictModulesToChartEvaluationAddEquiv_map_smul {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) (F : etaleModules X)
    (W : U.left.left.Etale) (r : (Scheme.Etale.Small.structureSheaf U.left.left).obj.obj (op W))
    (m : ((restrictModulesToChart e U).obj F).val.obj (op W)) :
    restrictModulesToChartEvaluationAddEquiv e U F (op W) (r • m) =
      r • restrictModulesToChartEvaluationAddEquiv e U F (op W) m := by
  refine (F.val.map_smul ((representedChartEvaluationIso e U).inv.app W).op
    ((restrictModulesToChartCoefficient e U).app (op W) r) m).trans ?_
  have hc := ConcreteCategory.congr_hom (representedChartEvaluationIso_coefficient e U W) r
  rw [← restrictModulesToChartCoefficient_app e U W] at hc
  exact congrArg (fun c => @SMul.smul _
    (F.val.obj (op ((transportEtaleFunctor e.hom (toGroupoidsObj U) ⋙
      smallEtaleEval ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
        (toGroupoidsObj U))).obj W))) inferInstance c
          (F.val.map ((representedChartEvaluationIso e U).inv.app W).op m)) hc

set_option maxHeartbeats 1600000 in
/-- The module-sheaf isomorphism induced by the specified two Cartesian factorizations. -/
def restrictModulesToChartEvaluationModuleIso {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) (F : etaleModules X) :
    (restrictModulesToChart e U).obj F ≅
      (smallEtaleSchemeModuleTransport (map_obj_left_eq e.hom (toGroupoidsObj U))).obj
        (restrictEtale F ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj (toGroupoidsObj U))) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W =>
      ((restrictModulesToChartEvaluationAddEquiv e U F W).toLinearEquiv
        (restrictModulesToChartEvaluationAddEquiv_map_smul e U F W.unop)).toModuleIso)
      (fun {V W} f => by
        ext m
        exact ConcreteCategory.congr_hom
          ((restrictModulesToChartEvaluationSectionsIso e U F).hom.naturality f) m))

set_option maxHeartbeats 1600000 in
/-- Cartesian evaluation restriction as a functor on module sheaves. -/
def restrictEtaleFunctor {S : Scheme.{u}} {X : GroupoidsOver S} (x : X.total) :
    etaleModules X ⥤ SheafOfModules.{u} (Scheme.Etale.Small.structureSheaf (X.p.obj x).left) where
  obj F := restrictEtale F x
  map a := ⟨(PresheafOfModules.pushforward (restrictRingNatTrans x)).map a.val⟩

set_option maxHeartbeats 1600000 in
/-- The natural adjunction comparison used by the existing canonical evaluation identification. -/
def restrictEtaleAdjunctionIso {S : Scheme.{u}} {X : GroupoidsOver S} (x : X.total) :
    restrictModulesToSmallEtale X x ≅
      RingedSite.Hom.localizedRestriction (etaleRingedSite X) x ⋙
        LocalizationAdjunction.left X x ⋙
          (Scheme.SiteRestriction.bigToEtale .etale (X.p.obj x).left
            etale_ne_zariski).modulePushforward.{u} :=
  isoWhiskerRight (isoWhiskerLeft (RingedSite.Hom.localizedRestriction (etaleRingedSite X) x)
    (Adjunction.leftAdjointUniq
      (RingedSite.Hom.modulePullbackPushforwardAdjunction (localizationToBigEtale X x))
      (LocalizationAdjunction.adjunction X x)))
    (Scheme.SiteRestriction.bigToEtale .etale (X.p.obj x).left
      etale_ne_zariski).modulePushforward.{u}

set_option maxHeartbeats 1600000 in
/-- The existing evaluation identification is adjunction transport followed by the specified Cartesian section map. -/
theorem restrictEtaleIso_hom_app {S : Scheme.{u}} {X : GroupoidsOver S}
    (F : etaleModules X) (x : X.total) (W : (X.p.obj x).left.Etaleᵒᵖ)
    (m : ((restrictModulesToSmallEtale X x).obj F).val.obj W) :
    (restrictEtaleIso F x).hom.val.app W m =
      F.val.map (restrictEtaleLiftIso x W.unop).inv.op
        (((restrictEtaleAdjunctionIso x).hom.app F).val.app W m) := rfl

set_option maxHeartbeats 1600000 in
/-- The existing evaluation identification commutes with module morphisms. -/
theorem restrictEtaleIso_naturality {S : Scheme.{u}} {X : GroupoidsOver S}
    {F G : etaleModules X} (a : F ⟶ G) (x : X.total) :
    (restrictModulesToSmallEtale X x).map a ≫ (restrictEtaleIso G x).hom =
      (restrictEtaleIso F x).hom ≫ (restrictEtaleFunctor x).map a := by
  ext W m
  change (restrictEtaleIso G x).hom.val.app W
      (((restrictModulesToSmallEtale X x).map a).val.app W m) =
    a.val.app (op ((smallEtaleEval x).obj W.unop)) ((restrictEtaleIso F x).hom.val.app W m)
  rw [restrictEtaleIso_hom_app, restrictEtaleIso_hom_app]
  have hadj := congrArg (fun b => b.val.app W m) ((restrictEtaleAdjunctionIso x).hom.naturality a)
  change ((restrictEtaleAdjunctionIso x).hom.app G).val.app W
      (((restrictModulesToSmallEtale X x).map a).val.app W m) =
    a.val.app (op ((LocalizationGeometry.siteEquivalence X x).inverse.obj
      ((Scheme.Etale.forget (X.p.obj x).left).obj W.unop)).left)
      (((restrictEtaleAdjunctionIso x).hom.app F).val.app W m) at hadj
  rw [hadj]
  exact (PresheafOfModules.naturality_apply a.val (restrictEtaleLiftIso x W.unop).inv.op _).symm

set_option maxHeartbeats 1600000 in
/-- Equality transport commutes with the specified small étale pullback objects. -/
theorem smallEtaleSchemeTransport_pullback_obj {T₁ T₂ U₁ U₂ : Scheme.{u}}
    (h₁ : T₁ = U₁) (h₂ : T₂ = U₂) (f : T₁ ⟶ T₂) (g : U₁ ⟶ U₂)
    (hf : eqToHom h₁ ≫ g = f ≫ eqToHom h₂) (W : U₂.Etale) :
    (smallEtaleSchemeTransport h₁).obj ((Scheme.smallEtalePullback g).obj W) =
      (Scheme.smallEtalePullback f).obj ((smallEtaleSchemeTransport h₂).obj W) := by
  cases h₁
  cases h₂
  have hfg : g = f := by simpa using hf
  subst g
  rfl

set_option maxHeartbeats 1600000 in
/-- The equality identification of pullbacks preserves the actual first projection. -/
theorem smallEtaleSchemeTransport_pullback_fst {T₁ T₂ U₁ U₂ : Scheme.{u}}
    (h₁ : T₁ = U₁) (h₂ : T₂ = U₂) (f : T₁ ⟶ T₂) (g : U₁ ⟶ U₂)
    (hf : eqToHom h₁ ≫ g = f ≫ eqToHom h₂) (W : U₂.Etale) :
    eqToHom (smallEtaleSchemeTransport_domain_eq h₁ ((Scheme.smallEtalePullback g).obj W)).symm ≫
      eqToHom (congrArg (fun Z : T₁.Etale => Z.left)
        (smallEtaleSchemeTransport_pullback_obj h₁ h₂ f g hf W)) ≫
      CategoryTheory.Limits.pullback.fst ((smallEtaleSchemeTransport h₂).obj W).hom f ≫
      eqToHom (smallEtaleSchemeTransport_domain_eq h₂ W) = CategoryTheory.Limits.pullback.fst W.hom g := by
  cases h₁
  cases h₂
  have hfg : g = f := by simpa using hf
  subst g
  simp [smallEtaleSchemeTransport, smallEtaleSchemeTransport_domain_eq, smallEtaleSchemeTransport_pullback_obj]

set_option maxHeartbeats 1600000 in
/-- Equality transport of pullback neighborhoods preserves the second projection too. -/
theorem smallEtaleSchemeTransport_pullback_snd {T₁ T₂ U₁ U₂ : Scheme.{u}}
    (h₁ : T₁ = U₁) (h₂ : T₂ = U₂) (f : T₁ ⟶ T₂) (g : U₁ ⟶ U₂)
    (hf : eqToHom h₁ ≫ g = f ≫ eqToHom h₂) (W : U₂.Etale) :
    eqToHom (smallEtaleSchemeTransport_domain_eq h₁ ((Scheme.smallEtalePullback g).obj W)).symm ≫
      eqToHom (congrArg (fun Z : T₁.Etale => Z.left)
        (smallEtaleSchemeTransport_pullback_obj h₁ h₂ f g hf W)) ≫
      pullback.snd ((smallEtaleSchemeTransport h₂).obj W).hom f ≫
      eqToHom h₁ = pullback.snd W.hom g := by
  cases h₁
  cases h₂
  have hfg : g = f := by simpa using hf
  subst g
  simp [smallEtaleSchemeTransport, smallEtaleSchemeTransport_domain_eq,
    smallEtaleSchemeTransport_pullback_obj]

/-- Evaluation maps preserve the structural arrows to the original object. -/
@[reassoc]
theorem smallEtaleEval_map_toBase_comp {X : GroupoidsOver S} (x : X.total)
    {V W : (X.p.obj x).left.Etale} (a : V ⟶ W) :
    (smallEtaleEval x).map a ≫ smallEtaleEval_toBase x W =
      smallEtaleEval_toBase x V := by
  let χ := Cleavage.ofIsFibered X.p
  let b := (Over.iteratedSliceBackward (X.p.obj x)).map
    ((Scheme.Etale.forget (X.p.obj x).left).map a)
  exact @IsStronglyCartesian.fac _ _ _ _ X.p _ _ _ _
    (etaleOver x W).hom (χ.cartesianHom (etaleOver x W).hom ⟨x, rfl⟩)
    (χ.reindexLift (etaleOver x W).hom ⟨x, rfl⟩).isStronglyCartesian _ _
    b.left (etaleOver x V).hom (Over.w b).symm
    (χ.cartesianHom (etaleOver x V).hom ⟨x, rfl⟩)
    (χ.reindexLift (etaleOver x V).hom ⟨x, rfl⟩).isStronglyCartesian.toIsHomLift

/-- The selected comparison factor satisfies its structural triangle. -/
@[reassoc]
theorem comparisonPushHom_toBase {X : GroupoidsOver S} {x y : X.total}
    (φ : x ⟶ y) (W : (X.p.obj y).left.Etale) :
    comparisonPushHom φ W ≫ smallEtaleEval_toBase y W =
      smallEtaleEval_toBase x ((Scheme.smallEtalePullback (X.p.map φ).left).obj W) ≫ φ := by
  unfold comparisonPushHom
  exact IsStronglyCartesian.fac _ _ _ _ _

/-- The Cartesian evaluation comparison for any morphism of fibrations
lies over the equality of the two selected base objects. -/
theorem smallEtaleEval_map_app_over {Y X : GroupoidsOver S} (f : Y ⟶ X)
    (y : Y.total) (W : (Y.p.obj y).left.Etale) :
    ∃ h : X.p.obj ((FiberedCategoryOver.Groupoids.toFunctor f).obj ((smallEtaleEval y).obj W)) =
        X.p.obj ((smallEtaleEval ((FiberedCategoryOver.Groupoids.toFunctor f).obj y)).obj
          (transportEtale f y W)),
      X.p.map (smallEtaleEval_map_app f y W) = eqToHom h := by
  let B := (etaleOver ((FiberedCategoryOver.Groupoids.toFunctor f).obj y)
    (transportEtale f y W)).left
  letI := smallEtaleEval_map_app_isHomLift f y W
  refine ⟨(IsHomLift.domain_eq X.p (𝟙 B) (smallEtaleEval_map_app f y W)).trans
    (IsHomLift.codomain_eq X.p (𝟙 B) (smallEtaleEval_map_app f y W)).symm, ?_⟩
  simpa only [Category.comp_id, Category.id_comp, eqToHom_trans] using
    IsHomLift.fac' X.p (𝟙 B) (smallEtaleEval_map_app f y W)

/-- Every total-category arrow has the expected scheme map after equality
transport; neither the source nor the target fibration need be represented. -/
theorem totalMap_base_map {Y X : GroupoidsOver S} (f : Y ⟶ X)
    {x y : Y.total} (φ : x ⟶ y) :
    eqToHom (map_obj_left_eq f x) ≫ (Y.p.map φ).left =
      (X.p.map ((FiberedCategoryOver.Groupoids.toFunctor f).map φ)).left ≫
        eqToHom (map_obj_left_eq f y) := by
  have h := congrArg (fun b => b.left)
    (Functor.congr_hom (FiberedCategoryOver.Groupoids.comm f) φ)
  dsimp only [Functor.comp_map] at h
  erw [h]
  simp only [Over.comp_left, Over.eqToHom_left, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

set_option maxHeartbeats 1600000 in
/-- Cartesian fill-in commutes with an arbitrary morphism of fibrations,
including the equality transport of the pullback neighborhood. -/
theorem smallEtaleEval_map_comparisonPushHom {Y X : GroupoidsOver S} (f : Y ⟶ X)
    {x y : Y.total} (φ : x ⟶ y) (W : (Y.p.obj y).left.Etale) :
    let j := FiberedCategoryOver.Groupoids.toFunctor f
    let T := (Scheme.smallEtalePullback (Y.p.map φ).left).obj W
    let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq f x)
      (map_obj_left_eq f y) (X.p.map (j.map φ)).left (Y.p.map φ).left
      (totalMap_base_map f φ) W
    j.map (comparisonPushHom φ W) ≫ smallEtaleEval_map_app f y W =
      smallEtaleEval_map_app f x T ≫
        (smallEtaleEval (j.obj x)).map (eqToHom h) ≫
          comparisonPushHom (j.map φ) (transportEtale f y W) := by
  dsimp only
  let j := FiberedCategoryOver.Groupoids.toFunctor f
  let T := (Scheme.smallEtalePullback (Y.p.map φ).left).obj W
  let TW := transportEtale f y W
  let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq f x)
    (map_obj_left_eq f y) (X.p.map (j.map φ)).left (Y.p.map φ).left
    (totalMap_base_map f φ) W
  let l := j.map (comparisonPushHom φ W) ≫ smallEtaleEval_map_app f y W
  let r := smallEtaleEval_map_app f x T ≫
    (smallEtaleEval (j.obj x)).map (eqToHom h) ≫ comparisonPushHom (j.map φ) TW
  letI : Y.p.IsHomLift (comparisonPushOverHom φ W) (comparisonPushHom φ W) := by
    unfold comparisonPushHom
    infer_instance
  letI : X.p.IsHomLift (comparisonPushOverHom (j.map φ) TW)
      (comparisonPushHom (j.map φ) TW) := by
    unfold comparisonPushHom
    infer_instance
  obtain ⟨hU, hβU⟩ := smallEtaleEval_map_app_over f x T
  obtain ⟨hV, hβV⟩ := smallEtaleEval_map_app_over f y W
  have hb : X.p.map l = X.p.map r := by
    have hj := Functor.congr_hom (FiberedCategoryOver.Groupoids.comm f)
      (comparisonPushHom φ W)
    dsimp only [Functor.comp_map] at hj
    have hc := IsHomLift.fac' X.p (comparisonPushOverHom (j.map φ) TW)
      (comparisonPushHom (j.map φ) TW)
    have hd := IsHomLift.fac' Y.p (comparisonPushOverHom φ W) (comparisonPushHom φ W)
    dsimp only [l, r]
    simp only [Functor.map_comp, eqToHom_map]
    erw [hβU, hβV, hj, hc, hd]
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, Over.eqToHom_left]
    have hs := (map_obj_left_eq f ((smallEtaleEval x).obj T)).trans
      (congrArg Over.left (IsHomLift.domain_eq Y.p (comparisonPushOverHom φ W)
        (comparisonPushHom φ W)))
    have ht := (congrArg Over.left hV).symm.trans
      ((map_obj_left_eq f ((smallEtaleEval y).obj W)).trans
        (congrArg Over.left (IsHomLift.codomain_eq Y.p (comparisonPushOverHom φ W)
          (comparisonPushHom φ W))))
    apply (cancel_epi (eqToHom hs.symm)).mp
    apply (cancel_mono (eqToHom ht)).mp
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    have hfst := (smallEtaleSchemeTransport_pullback_fst (map_obj_left_eq f x)
      (map_obj_left_eq f y) (X.p.map (j.map φ)).left (Y.p.map φ).left
      (totalMap_base_map f φ) W).symm
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hfst
    convert hfst using 1 <;> rfl
  letI : X.p.IsHomLift (X.p.map l) r :=
    IsHomLift.of_fac' X.p _ _ rfl rfl (by simpa using hb.symm)
  let hd := IsHomLift.domain_eq X.p (etaleOver (j.obj y) TW).hom
    (smallEtaleEval_toBase (j.obj y) TW)
  letI := Chosen.cartesianHom.isStronglyCartesian X.p (etaleOver (j.obj y) TW).hom ⟨j.obj y, rfl⟩
  apply IsStronglyCartesian.ext X.p (etaleOver (j.obj y) TW).hom
    (smallEtaleEval_toBase (j.obj y) TW) (X.p.map l ≫ eqToHom hd)
  simp only [Category.assoc]
  erw [smallEtaleEval_map_app_triangle, comparisonPushHom_toBase,
    smallEtaleEval_map_toBase_comp_assoc]
  rw [← Category.assoc]
  erw [smallEtaleEval_map_app_triangle]
  simp only [← Functor.map_comp, comparisonPushHom_toBase]

set_option maxHeartbeats 1600000 in
/-- The inverse evaluation factors commute with every total-category arrow. -/
theorem smallEtaleEval_map_inv_comparisonPushHom {Y X : GroupoidsOver S} (f : Y ⟶ X)
    {x y : Y.total} (φ : x ⟶ y) (W : (Y.p.obj y).left.Etale) :
    let j := FiberedCategoryOver.Groupoids.toFunctor f
    let T := (Scheme.smallEtalePullback (Y.p.map φ).left).obj W
    let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq f x)
      (map_obj_left_eq f y) (X.p.map (j.map φ)).left (Y.p.map φ).left
      (totalMap_base_map f φ) W
    (smallEtaleEval_map_appIso f x T).inv ≫ j.map (comparisonPushHom φ W) =
      (smallEtaleEval (j.obj x)).map (eqToHom h) ≫
        comparisonPushHom (j.map φ) (transportEtale f y W) ≫
          (smallEtaleEval_map_appIso f y W).inv := by
  dsimp only
  have hn := smallEtaleEval_map_comparisonPushHom f φ W
  dsimp only at hn
  change _ ≫ (smallEtaleEval_map_appIso f y W).hom =
    (smallEtaleEval_map_appIso f x
      ((Scheme.smallEtalePullback (Y.p.map φ).left).obj W)).hom ≫ _ at hn
  apply (cancel_epi (smallEtaleEval_map_appIso f x
    ((Scheme.smallEtalePullback (Y.p.map φ).left).obj W)).hom).mp
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    using congrArg (fun a => a ≫ (smallEtaleEval_map_appIso f y W).inv) hn

set_option maxHeartbeats 1600000 in
/-- Contravariant sections of the arbitrary Cartesian comparison square,
with the actual transported pullback object retained. -/
theorem smallEtaleEval_map_comparisonPushHom_sections {Y X : GroupoidsOver S} (f : Y ⟶ X)
    {x y : Y.total} (φ : x ⟶ y) (F : etaleModules X)
    (W : (Y.p.obj y).left.Etale)
    (m : F.val.obj (op ((FiberedCategoryOver.Groupoids.toFunctor f).obj
      ((smallEtaleEval y).obj W)))) :
    let j := FiberedCategoryOver.Groupoids.toFunctor f
    let T := (Scheme.smallEtalePullback (Y.p.map φ).left).obj W
    let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq f x)
      (map_obj_left_eq f y) (X.p.map (j.map φ)).left (Y.p.map φ).left
      (totalMap_base_map f φ) W
    F.val.map (smallEtaleEval_map_appIso f x T).inv.op
        (F.val.map (j.map (comparisonPushHom φ W)).op m) =
      F.val.map ((smallEtaleEval (j.obj x)).map (eqToHom h)).op
        (F.val.map (comparisonPushHom (j.map φ) (transportEtale f y W)).op
          (F.val.map (smallEtaleEval_map_appIso f y W).inv.op m)) := by
  have hm := congrArg (fun a => F.val.presheaf.map a.op)
    (smallEtaleEval_map_inv_comparisonPushHom f φ W)
  simp only [op_comp, Functor.map_comp] at hm
  exact ConcreteCategory.congr_hom hm m

/-- The chart-to-evaluation factor for an arbitrary morphism of fibrations.
Both directions are the existing specified Cartesian factors. -/
def mappedChartEvaluationIso {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (f : A.toGroupoids ⟶ X) (U : A.smallEtaleSite) :
    smallEtaleChartFunctor U ⋙ smallEtaleToGroupoids A ⋙
        FiberedCategoryOver.Groupoids.toFunctor f ≅
      transportEtaleFunctor f (toGroupoidsObj U) ⋙
        smallEtaleEval ((FiberedCategoryOver.Groupoids.toFunctor f).obj (toGroupoidsObj U)) :=
  isoWhiskerRight (smallEtaleChartEvaluationIso U)
      (FiberedCategoryOver.Groupoids.toFunctor f) ≪≫
    smallEtaleEval_map f (toGroupoidsObj U)

/-- The arbitrary chart factor has the prescribed structural triangle. -/
@[reassoc]
theorem mappedChartEvaluationIso_hom_comp {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (f : A.toGroupoids ⟶ X) (U : A.smallEtaleSite) (W : U.left.left.Etale) :
    (mappedChartEvaluationIso f U).hom.app W ≫
        smallEtaleEval_toBase
          ((FiberedCategoryOver.Groupoids.toFunctor f).obj (toGroupoidsObj U))
          (transportEtale f (toGroupoidsObj U) W) =
      (FiberedCategoryOver.Groupoids.toFunctor f).map
        (toGroupoidsMap (smallEtaleChartToBase U W)) := by
  change ((FiberedCategoryOver.Groupoids.toFunctor f).map
    (smallEtaleChartLiftIso U W).hom ≫ smallEtaleEval_map_app f (toGroupoidsObj U) W) ≫ _ = _
  rw [Category.assoc, smallEtaleEval_map_app_triangle, ← Functor.map_comp,
    smallEtaleChartLiftIso_hom_comp]

set_option maxHeartbeats 1600000 in
/-- Arbitrary chart factors commute with chart pullback. The proof uses
Cartesian uniqueness for the total-category arrow, without projection faithfulness. -/
theorem mappedChartEvaluationIso_chart_naturality {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (f : A.toGroupoids ⟶ X) {U V : A.smallEtaleSite} (a : U ⟶ V)
    (W : V.left.left.Etale) :
    let j := FiberedCategoryOver.Groupoids.toFunctor f
    let φ := j.map (toGroupoidsMap a)
    let T := (Scheme.smallEtalePullback a.left.left).obj W
    let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq f (toGroupoidsObj U))
      (map_obj_left_eq f (toGroupoidsObj V)) (X.p.map φ).left a.left.left
      (totalMap_base_map f (toGroupoidsMap a)) W
    j.map (toGroupoidsMap (smallEtaleChartPullbackHom a W)) ≫
        (mappedChartEvaluationIso f V).hom.app W =
      (mappedChartEvaluationIso f U).hom.app T ≫
        (smallEtaleEval (j.obj (toGroupoidsObj U))).map (eqToHom h) ≫
          comparisonPushHom φ (transportEtale f (toGroupoidsObj V) W) := by
  dsimp only
  change _ ≫ ((FiberedCategoryOver.Groupoids.toFunctor f).map
      (smallEtaleChartLiftIso V W).hom ≫ _) =
    ((FiberedCategoryOver.Groupoids.toFunctor f).map
      (smallEtaleChartLiftIso U ((Scheme.smallEtalePullback a.left.left).obj W)).hom ≫ _) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, smallEtaleChartLiftIso_chart_naturality,
    Functor.map_comp, Category.assoc, smallEtaleEval_map_hom_app]
  erw [smallEtaleEval_map_comparisonPushHom]
  simp only [Category.assoc, smallEtaleEval_map_hom_app]
  rfl

/-- The inverse arbitrary Cartesian identifications commute with the chart pullback arrow. -/
theorem mappedChartEvaluationIso_inv_chart_naturality
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (f : A.toGroupoids ⟶ X) {U V : A.smallEtaleSite} (a : U ⟶ V) (W : V.left.left.Etale) :
    let j := FiberedCategoryOver.Groupoids.toFunctor f
    let φ := j.map (toGroupoidsMap a)
    let T := (Scheme.smallEtalePullback a.left.left).obj W
    let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq f (toGroupoidsObj U))
      (map_obj_left_eq f (toGroupoidsObj V)) (X.p.map φ).left a.left.left
      (totalMap_base_map f (toGroupoidsMap a)) W
    (mappedChartEvaluationIso f U).inv.app T ≫
        j.map (toGroupoidsMap (smallEtaleChartPullbackHom a W)) =
      (smallEtaleEval (j.obj (toGroupoidsObj U))).map (eqToHom h) ≫
        comparisonPushHom φ (transportEtale f (toGroupoidsObj V) W) ≫
          (mappedChartEvaluationIso f V).inv.app W := by
  dsimp only
  have hb := mappedChartEvaluationIso_chart_naturality f a W
  dsimp only at hb
  have h := congrArg (fun k => (mappedChartEvaluationIso f U).inv.app
      ((Scheme.smallEtalePullback a.left.left).obj W) ≫
        k ≫ (mappedChartEvaluationIso f V).inv.app W) hb
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app] at h
  erw [Category.comp_id] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- Contravariant evaluation of an arbitrary mapped Cartesian chart square on module sections. -/
theorem mappedChartEvaluationIso_sections_chart
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (f : A.toGroupoids ⟶ X) {U V : A.smallEtaleSite} (a : U ⟶ V)
    (F : etaleModules X) (W : V.left.left.Etale)
    (m : F.val.obj (op ((smallEtaleChartFunctor V ⋙ smallEtaleToGroupoids A ⋙ FiberedCategoryOver.Groupoids.toFunctor f).obj W))) :
    let j := FiberedCategoryOver.Groupoids.toFunctor f
    let φ := j.map (toGroupoidsMap a)
    let T := (Scheme.smallEtalePullback a.left.left).obj W
    let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq f (toGroupoidsObj U))
      (map_obj_left_eq f (toGroupoidsObj V)) (X.p.map φ).left a.left.left
      (totalMap_base_map f (toGroupoidsMap a)) W
    F.val.map ((mappedChartEvaluationIso f U).inv.app T).op
        (F.val.map (j.map (toGroupoidsMap (smallEtaleChartPullbackHom a W))).op m) =
      F.val.map ((smallEtaleEval (j.obj (toGroupoidsObj U))).map (eqToHom h)).op
        (F.val.map (comparisonPushHom φ (transportEtale f (toGroupoidsObj V) W)).op
          (F.val.map ((mappedChartEvaluationIso f V).inv.app W).op m)) := by
  dsimp only
  have h := congrArg (fun f => F.val.presheaf.map f.op m)
    (mappedChartEvaluationIso_inv_chart_naturality f a W)
  simp only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- The scheme map of a represented chart morphism is the original map transported along the base identifications. -/
theorem representedChart_base_map {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) {U V : A.smallEtaleSite} (a : U ⟶ V) :
    eqToHom (map_obj_left_eq e.hom (toGroupoidsObj U)) ≫ a.left.left =
      (X.p.map ((FiberedCategoryOver.Groupoids.toFunctor e.hom).map (toGroupoidsMap a))).left ≫
        eqToHom (map_obj_left_eq e.hom (toGroupoidsObj V)) := by
  have h := congrArg (fun b => b.left)
    (Functor.congr_hom (FiberedCategoryOver.Groupoids.comm e.hom) (toGroupoidsMap a))
  dsimp only [Functor.comp_map] at h
  erw [h]
  simp only [Over.comp_left, Over.eqToHom_left, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  rfl

set_option maxHeartbeats 1600000 in
/-- The projection of a represented fibration is faithful; no geometric flatness hypothesis is needed. -/
theorem representedProjection_faithful {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) : X.p.Faithful := by
  letI : A.toGroupoids.p.Faithful :=
    { map_injective := by
        intro a b f g h
        apply Quiver.Hom.unop_inj
        apply CategoryOfElements.ext A.functorOfPoints
        change f.unop.val.unop = g.unop.val.unop at h
        exact Quiver.Hom.unop_inj h }
  letI : (FiberedCategoryOver.Groupoids.toFunctor e.inv).Faithful := Functor.IsEquivalence.faithful
  have h : (FiberedCategoryOver.Groupoids.toFunctor e.inv ⋙ A.toGroupoids.p).Faithful := inferInstance
  rwa [FiberedCategoryOver.Groupoids.comm e.inv] at h

set_option maxHeartbeats 1600000 in
/-- The represented Cartesian identifications commute with chart pullback arrows and the specified total-category fill-in. -/
theorem representedChartEvaluationIso_chart_naturality {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) {U V : A.smallEtaleSite} (a : U ⟶ V) (W : V.left.left.Etale) :
    let j := FiberedCategoryOver.Groupoids.toFunctor e.hom
    let φ := j.map (toGroupoidsMap a)
    let T := (Scheme.smallEtalePullback a.left.left).obj W
    let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq e.hom (toGroupoidsObj U))
      (map_obj_left_eq e.hom (toGroupoidsObj V)) (X.p.map φ).left a.left.left
      (representedChart_base_map e a) W
    j.map (toGroupoidsMap (smallEtaleChartPullbackHom a W)) ≫
        (representedChartEvaluationIso e V).hom.app W =
      (representedChartEvaluationIso e U).hom.app T ≫
        (smallEtaleEval (j.obj (toGroupoidsObj U))).map (eqToHom h) ≫
        comparisonPushHom φ (transportEtale e.hom (toGroupoidsObj V) W) := by
  dsimp only
  let j := FiberedCategoryOver.Groupoids.toFunctor e.hom
  let φ := j.map (toGroupoidsMap a)
  let T := (Scheme.smallEtalePullback a.left.left).obj W
  let TW := transportEtale e.hom (toGroupoidsObj V) W
  letI := representedProjection_faithful e
  letI : X.p.IsHomLift (comparisonPushOverHom φ TW) (comparisonPushHom φ TW) := by
    unfold comparisonPushHom
    infer_instance
  obtain ⟨hU, hβU⟩ := representedChartEvaluationIso_over e U T
  obtain ⟨hV, hβV⟩ := representedChartEvaluationIso_over e V W
  have hj := Functor.congr_hom (FiberedCategoryOver.Groupoids.comm e.hom)
    (toGroupoidsMap (smallEtaleChartPullbackHom a W))
  have hc := IsHomLift.fac' X.p (comparisonPushOverHom φ TW) (comparisonPushHom φ TW)
  have hs := map_obj_left_eq e.hom (toGroupoidsObj ((smallEtaleChartFunctor U).obj T))
  have ht := (congrArg Over.left hV).symm.trans
    (map_obj_left_eq e.hom (toGroupoidsObj ((smallEtaleChartFunctor V).obj W)))
  dsimp only [Functor.comp_map] at hj
  apply X.p.map_injective
  simp only [Functor.map_comp, eqToHom_map]
  erw [hβU, hβV, hj, hc]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Over.eqToHom_left]
  apply (cancel_epi (eqToHom hs.symm)).mp
  apply (cancel_mono (eqToHom ht)).mp
  have hchart : (A.toGroupoids.p.map
      (toGroupoidsMap (smallEtaleChartPullbackHom a W))).left =
        pullback.fst W.hom a.left.left := rfl
  have hcomparison : (comparisonPushOverHom φ TW).left =
      pullback.fst TW.hom (X.p.map φ).left := rfl
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  erw [hchart, hcomparison]
  have hfst := (smallEtaleSchemeTransport_pullback_fst
    (map_obj_left_eq e.hom (toGroupoidsObj U))
    (map_obj_left_eq e.hom (toGroupoidsObj V)) (X.p.map φ).left a.left.left
    (representedChart_base_map e a) W).symm
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hfst
  exact hfst

set_option maxHeartbeats 1600000 in
/-- The existing pointwise evaluation identifications form a natural isomorphism of module restriction functors. -/
def restrictEtaleNatIso {S : Scheme.{u}} {X : GroupoidsOver S} (x : X.total) :
    restrictModulesToSmallEtale X x ≅ restrictEtaleFunctor x :=
  NatIso.ofComponents (fun F => restrictEtaleIso F x)
    (fun a => restrictEtaleIso_naturality a x)

set_option maxHeartbeats 1600000 in
/-- The Cartesian module comparison commutes with module morphisms. -/
theorem restrictModulesToChartEvaluationModuleIso_naturality
    {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) {F G : etaleModules X} (a : F ⟶ G) :
    (restrictModulesToChart e U).map a ≫ (restrictModulesToChartEvaluationModuleIso e U G).hom =
      (restrictModulesToChartEvaluationModuleIso e U F).hom ≫
        (smallEtaleSchemeModuleTransport (map_obj_left_eq e.hom (toGroupoidsObj U))).map
          ((restrictEtaleFunctor ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
            (toGroupoidsObj U))).map a) := by
  ext W m
  exact (PresheafOfModules.naturality_apply a.val
    ((representedChartEvaluationIso e U).inv.app W.unop).op m).symm

set_option maxHeartbeats 1600000 in
/-- Double restriction and transported Cartesian evaluation are naturally isomorphic as module-valued functors. -/
def restrictModulesToChartEvaluationIso {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) :
    restrictModulesToChart e U ≅
      restrictEtaleFunctor ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj (toGroupoidsObj U)) ⋙
        smallEtaleSchemeModuleTransport (map_obj_left_eq e.hom (toGroupoidsObj U)) :=
  NatIso.ofComponents (restrictModulesToChartEvaluationModuleIso e U)
    (fun a => restrictModulesToChartEvaluationModuleIso_naturality e U a)

set_option maxHeartbeats 1600000 in
/-- Canonical module-sheaf comparison between double restriction through a space chart and small étale restriction at the corresponding total object. -/
def restrictModulesToChartIso {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) :
    restrictModulesToChart e U ≅
      restrictModulesToSmallEtale X
          ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj (toGroupoidsObj U)) ⋙
        smallEtaleSchemeModuleTransport (map_obj_left_eq e.hom (toGroupoidsObj U)) :=
  restrictModulesToChartEvaluationIso e U ≪≫
    isoWhiskerRight (restrictEtaleNatIso ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
      (toGroupoidsObj U))).symm (smallEtaleSchemeModuleTransport (map_obj_left_eq e.hom (toGroupoidsObj U)))

set_option maxHeartbeats 1600000 in
/-- Forward sections are the inverse Cartesian section map followed by the inverse of the existing evaluation identification. -/
theorem restrictModulesToChartIso_hom_app {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) (F : etaleModules X)
    (W : U.left.left.Etale) (m : ((restrictModulesToChart e U).obj F).val.obj (op W)) :
    ((restrictModulesToChartIso e U).hom.app F).val.app (op W) m =
      (restrictEtaleIso F ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
        (toGroupoidsObj U))).inv.val.app (op (transportEtale e.hom (toGroupoidsObj U) W))
          (F.val.map ((representedChartEvaluationIso e U).inv.app W).op m) := rfl

set_option maxHeartbeats 1600000 in
/-- Reverse sections are the existing evaluation identification followed by the forward Cartesian section map. -/
theorem restrictModulesToChartIso_inv_app {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) (F : etaleModules X)
    (W : U.left.left.Etale)
    (m : ((smallEtaleSchemeModuleTransport (map_obj_left_eq e.hom (toGroupoidsObj U))).obj
      ((restrictModulesToSmallEtale X ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
        (toGroupoidsObj U))).obj F)).val.obj (op W)) :
    ((restrictModulesToChartIso e U).inv.app F).val.app (op W) m =
      F.val.map ((representedChartEvaluationIso e U).hom.app W).op
        ((restrictEtaleIso F ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
          (toGroupoidsObj U))).hom.val.app (op (transportEtale e.hom (toGroupoidsObj U) W)) m) := rfl

set_option maxHeartbeats 1600000 in
/-- The composite chart coefficients commute with the actual chart pullback arrow. -/
theorem restrictModulesToChartCoefficient_chart {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) {U V : A.smallEtaleSite} (a : U ⟶ V) (W : V.left.left.Etale) :
    (restrictModulesToChartCoefficient e V).app (op W) ≫
        (etaleStructureSheaf X).obj.map
          ((FiberedCategoryOver.Groupoids.toFunctor e.hom).map
            (toGroupoidsMap (smallEtaleChartPullbackHom a W))).op =
      (Scheme.Etale.Small.ringedHom a.left.left).structureSheafMap.hom.app (op W) ≫
        (restrictModulesToChartCoefficient e U).app (op ((Scheme.smallEtalePullback a.left.left).obj W)) := by
  rw [restrictModulesToChartCoefficient_app, restrictModulesToChartCoefficient_app]
  exact ((GroupoidsOver.pi A X e).structureSheafMap.hom.naturality
    (smallEtaleChartPullbackHom a W).op).symm

set_option maxHeartbeats 1600000 in
/-- The two maps of the existing evaluation identification cancel on sections. -/
theorem restrictEtaleIso_hom_inv_app {S : Scheme.{u}} {X : GroupoidsOver S}
    (F : etaleModules X) (x : X.total) (W : (X.p.obj x).left.Etaleᵒᵖ)
    (m : (restrictEtale F x).val.obj W) :
    (restrictEtaleIso F x).hom.val.app W ((restrictEtaleIso F x).inv.val.app W m) = m :=
  congrArg (fun f => f.val.app W m) (restrictEtaleIso F x).inv_hom_id

set_option maxHeartbeats 1600000 in
/-- Under evaluation, the canonical module comparison is the specified Cartesian section map. -/
theorem restrictModulesToChartIso_hom_evaluation {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) (F : etaleModules X)
    (W : U.left.left.Etale) (m : ((restrictModulesToChart e U).obj F).val.obj (op W)) :
    (restrictEtaleIso F ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj
      (toGroupoidsObj U))).hom.val.app (op (transportEtale e.hom (toGroupoidsObj U) W))
        (((restrictModulesToChartIso e U).hom.app F).val.app (op W) m) =
      F.val.map ((representedChartEvaluationIso e U).inv.app W).op m := by
  rw [restrictModulesToChartIso_hom_app, restrictEtaleIso_hom_inv_app]

set_option maxHeartbeats 1600000 in
/-- The inverse represented Cartesian identifications commute with the chart pullback arrow. -/
theorem representedChartEvaluationIso_inv_chart_naturality
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) {U V : A.smallEtaleSite} (a : U ⟶ V) (W : V.left.left.Etale) :
    let j := FiberedCategoryOver.Groupoids.toFunctor e.hom
    let φ := j.map (toGroupoidsMap a)
    let T := (Scheme.smallEtalePullback a.left.left).obj W
    let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq e.hom (toGroupoidsObj U))
      (map_obj_left_eq e.hom (toGroupoidsObj V)) (X.p.map φ).left a.left.left
      (representedChart_base_map e a) W
    (representedChartEvaluationIso e U).inv.app T ≫
        j.map (toGroupoidsMap (smallEtaleChartPullbackHom a W)) =
      (smallEtaleEval (j.obj (toGroupoidsObj U))).map (eqToHom h) ≫
        comparisonPushHom φ (transportEtale e.hom (toGroupoidsObj V) W) ≫
          (representedChartEvaluationIso e V).inv.app W := by
  dsimp only
  have hb := representedChartEvaluationIso_chart_naturality e a W
  dsimp only at hb
  have h := congrArg (fun f => (representedChartEvaluationIso e U).inv.app
      ((Scheme.smallEtalePullback a.left.left).obj W) ≫
        f ≫ (representedChartEvaluationIso e V).inv.app W) hb
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app] at h
  erw [Category.comp_id] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- Contravariant evaluation of the specified Cartesian chart square on module sections. -/
theorem representedChartEvaluationIso_sections_chart
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) {U V : A.smallEtaleSite} (a : U ⟶ V)
    (F : etaleModules X) (W : V.left.left.Etale)
    (m : F.val.obj (op ((smallEtaleChartFunctor V ⋙ smallEtaleFunctor A X e).obj W))) :
    let j := FiberedCategoryOver.Groupoids.toFunctor e.hom
    let φ := j.map (toGroupoidsMap a)
    let T := (Scheme.smallEtalePullback a.left.left).obj W
    let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq e.hom (toGroupoidsObj U))
      (map_obj_left_eq e.hom (toGroupoidsObj V)) (X.p.map φ).left a.left.left
      (representedChart_base_map e a) W
    F.val.map ((representedChartEvaluationIso e U).inv.app T).op
        (F.val.map (j.map (toGroupoidsMap (smallEtaleChartPullbackHom a W))).op m) =
      F.val.map ((smallEtaleEval (j.obj (toGroupoidsObj U))).map (eqToHom h)).op
        (F.val.map (comparisonPushHom φ (transportEtale e.hom (toGroupoidsObj V) W)).op
          (F.val.map ((representedChartEvaluationIso e V).inv.app W).op m)) := by
  dsimp only
  have h := congrArg (fun f => F.val.presheaf.map f.op m)
    (representedChartEvaluationIso_inv_chart_naturality e a W)
  simp only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- Evaluation identification commutes with a restriction map of neighborhoods. -/
theorem restrictEtaleIso_map {X : GroupoidsOver S} (F : etaleModules X) (x : X.total)
    {W Z : (X.p.obj x).left.Etale} (f : W ⟶ Z)
    (m : ((restrictModulesToSmallEtale X x).obj F).val.obj (op Z)) :
    (restrictEtaleIso F x).hom.val.app (op W)
        (((restrictModulesToSmallEtale X x).obj F).val.map f.op m) =
      F.val.map ((smallEtaleEval x).map f).op
        ((restrictEtaleIso F x).hom.val.app (op Z) m) :=
  PresheafOfModules.naturality_apply (restrictEtaleIso F x).hom.val f.op m

set_option maxHeartbeats 1600000 in
/-- The specified push comparison on canonical restrictions has the Cartesian section formula after evaluation. -/
theorem moduleComparisonPushforward_evaluation {X : GroupoidsOver S} {x y : X.total}
    (φ : x ⟶ y) (F : etaleModules X) (W : (X.p.obj y).left.Etale)
    (m : ((restrictModulesToSmallEtale X y).obj F).val.obj (op W)) :
    (restrictEtaleIso F x).hom.val.app
        (op ((Scheme.smallEtalePullback (X.p.map φ).left).obj W))
        ((moduleComparisonPushforward φ F).val.app (op W) m) =
      F.val.map (comparisonPushHom φ W).op
        ((restrictEtaleIso F y).hom.val.app (op W) m) :=
  moduleComparisonPushforward_app φ F W m

-- The native adjunction-based restriction produces large expressions at the
-- transported pullback; keep the section proof factored through the lemmas above.
set_option maxHeartbeats 6400000 in
set_option maxRecDepth 4096 in
/-- The canonical module comparison intertwines the actual chart pullback section map with the specified moduleComparisonPushforward, including the canonical pullback transport. -/
theorem restrictModulesToChartIso_chart_app {S : Scheme.{u}} {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) {U V : A.smallEtaleSite} (a : U ⟶ V)
    (F : etaleModules X) (W : V.left.left.Etale)
    (m : ((restrictModulesToChart e V).obj F).val.obj (op W)) :
    let j := FiberedCategoryOver.Groupoids.toFunctor e.hom
    let φ := j.map (toGroupoidsMap a)
    let T := (Scheme.smallEtalePullback a.left.left).obj W
    let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq e.hom (toGroupoidsObj U))
      (map_obj_left_eq e.hom (toGroupoidsObj V)) (X.p.map φ).left a.left.left
      (representedChart_base_map e a) W
    ((restrictModulesToChartIso e U).hom.app F).val.app (op T)
        (F.val.map (j.map (toGroupoidsMap (smallEtaleChartPullbackHom a W))).op m) =
      ((restrictModulesToSmallEtale X (j.obj (toGroupoidsObj U))).obj F).val.map (eqToHom h).op
        ((moduleComparisonPushforward φ F).val.app
          (op (transportEtale e.hom (toGroupoidsObj V) W))
            (((restrictModulesToChartIso e V).hom.app F).val.app (op W) m)) := by
  dsimp only
  let j := FiberedCategoryOver.Groupoids.toFunctor e.hom
  let x := j.obj (toGroupoidsObj U)
  let y := j.obj (toGroupoidsObj V)
  let φ := j.map (toGroupoidsMap a)
  let T := (Scheme.smallEtalePullback a.left.left).obj W
  let h := smallEtaleSchemeTransport_pullback_obj (map_obj_left_eq e.hom (toGroupoidsObj U))
    (map_obj_left_eq e.hom (toGroupoidsObj V)) (X.p.map φ).left a.left.left
    (representedChart_base_map e a) W
  apply (((SheafOfModules.evaluation _ (op (transportEtale e.hom (toGroupoidsObj U) T))).mapIso
    (restrictEtaleIso F x)).toLinearEquiv.injective)
  change (restrictEtaleIso F x).hom.val.app _ _ = (restrictEtaleIso F x).hom.val.app _ _
  rw [restrictModulesToChartIso_hom_evaluation]
  have hR := restrictEtaleIso_map F x (eqToHom h)
    ((moduleComparisonPushforward φ F).val.app (op (transportEtale e.hom (toGroupoidsObj V) W))
      (((restrictModulesToChartIso e V).hom.app F).val.app (op W) m))
  have hP := moduleComparisonPushforward_evaluation φ F
    (transportEtale e.hom (toGroupoidsObj V) W)
    (((restrictModulesToChartIso e V).hom.app F).val.app (op W) m)
  have hV := restrictModulesToChartIso_hom_evaluation e V F W m
  have hEval := representedChartEvaluationIso_sections_chart e a F W m
  dsimp only at hEval
  have hPV := hP.trans (congrArg
    (fun z => F.val.map (comparisonPushHom φ (transportEtale e.hom (toGroupoidsObj V) W)).op z)
    hV)
  have hRPV := hR.trans (congrArg
    (fun z => F.val.map ((smallEtaleEval x).map (eqToHom h)).op z) hPV)
  exact hEval.trans hRPV.symm

set_option maxHeartbeats 1600000 in
/-- The reverse Cartesian section map has the reverse coefficient compatibility. -/
theorem representedChartEvaluationIso_coefficient_inv
    {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) (W : U.left.left.Etale) :
    (smallEtaleSchemeTransportCoefficient (map_obj_left_eq e.hom (toGroupoidsObj U))).hom.app
        (op W) ≫
      restrictRingHom ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj (toGroupoidsObj U))
        (transportEtale e.hom (toGroupoidsObj U) W) ≫
      (etaleStructureSheaf X).obj.map ((representedChartEvaluationIso e U).hom.app W).op =
    (GroupoidsOver.pi A X e).structureSheafMap.hom.app
      (op ((smallEtaleChartFunctor U).obj W)) := by
  rw [← Category.assoc, ← representedChartEvaluationIso_coefficient e U W]
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, ← op_comp,
    Iso.hom_inv_id_app, op_id]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

set_option maxHeartbeats 1600000 in
/-- The canonical chart module comparison commutes with module morphisms. -/
theorem restrictModulesToChartIso_naturality {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) {F G : etaleModules X} (a : F ⟶ G) :
    (restrictModulesToChart e U).map a ≫ (restrictModulesToChartIso e U).hom.app G =
      (restrictModulesToChartIso e U).hom.app F ≫
        (restrictModulesToSmallEtale X
            ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj (toGroupoidsObj U)) ⋙
          smallEtaleSchemeModuleTransport (map_obj_left_eq e.hom (toGroupoidsObj U))).map a :=
  (restrictModulesToChartIso e U).hom.naturality a

set_option maxHeartbeats 1600000 in
/-- The inverse canonical chart module comparison commutes with module morphisms. -/
theorem restrictModulesToChartIso_inv_naturality {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) {F G : etaleModules X} (a : F ⟶ G) :
    (restrictModulesToSmallEtale X
          ((FiberedCategoryOver.Groupoids.toFunctor e.hom).obj (toGroupoidsObj U)) ⋙
        smallEtaleSchemeModuleTransport (map_obj_left_eq e.hom (toGroupoidsObj U))).map a ≫
        (restrictModulesToChartIso e U).inv.app G =
      (restrictModulesToChartIso e U).inv.app F ≫ (restrictModulesToChart e U).map a :=
  (restrictModulesToChartIso e U).inv.naturality a

set_option maxHeartbeats 1600000 in
/-- Forgetting the module comparison recovers the specified Cartesian and evaluation section comparison. -/
theorem restrictModulesToChartIso_toPresheaf {A : AlgebraicSpace S} {X : GroupoidsOver S}
    (e : A.toGroupoids ≌ X) (U : A.smallEtaleSite) (F : etaleModules X) :
    (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso
        ((restrictModulesToChartIso e U).app F) =
      restrictModulesToChartCanonicalSectionsIso e U F := by
  apply Iso.ext
  ext W m
  rfl

set_option maxHeartbeats 1600000 in
/-- Pullback commutes with equality transport of the two base schemes.
Both directions reduce to the identity comparison after substitution. -/
def smallEtaleSchemeModulePullbackIso {T₁ T₂ U₁ U₂ : Scheme.{u}}
    (h₁ : T₁ = U₁) (h₂ : T₂ = U₂) (f : T₁ ⟶ T₂) (g : U₁ ⟶ U₂)
    (hf : eqToHom h₁ ≫ g = f ≫ eqToHom h₂) :
    smallEtaleSchemeModuleTransport h₂ ⋙
        (Scheme.Etale.Small.ringedHom g).modulePullback.{u} ≅
      (Scheme.Etale.Small.ringedHom f).modulePullback.{u} ⋙
        smallEtaleSchemeModuleTransport h₁ := by
  cases h₁
  cases h₂
  have hfg : g = f := by simpa using hf
  subst g
  let i₁ : smallEtaleSchemeModuleTransport (rfl : T₁ = T₁) ≅ 𝟭 _ :=
    SheafOfModules.pushforwardId _
  let i₂ : smallEtaleSchemeModuleTransport (rfl : T₂ = T₂) ≅ 𝟭 _ :=
    SheafOfModules.pushforwardId _
  exact isoWhiskerRight i₂ _ ≪≫ Functor.leftUnitor _ ≪≫
    (Functor.rightUnitor _).symm ≪≫ isoWhiskerLeft _ i₁.symm

end ChartModules

end AlgebraicGeometry.GroupoidsOver
