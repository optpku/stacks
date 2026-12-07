module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Ideal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dominant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Unit

/-!
# Quasi-compact scheme-theoretic images

The kernel ideal of a quasi-compact morphism of algebraic spaces is quasi-coherent.
Its closed subspace is the scheme-theoretic image, formation of the image commutes
with étale base change, and the source maps densely into the image.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

private theorem map_eq_zero_iff_comp_adjunct
    {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    {L : C ⥤ D} {R : D ⥤ C} [L.Additive] (adj : L ⊣ R)
    {M B : C} {N : D} (e : L.obj B ≅ N) (a : M ⟶ B) :
    a ≫ adj.homEquiv B N e.hom = 0 ↔ L.map a = 0 := by
  constructor
  · intro ha
    apply (cancel_mono e.hom).mp
    rw [zero_comp]
    apply (adj.homEquiv M N).injective
    rw [Adjunction.homEquiv_naturality_left, ha, Adjunction.homAddEquiv_zero]
  · intro ha
    rw [← Adjunction.homEquiv_naturality_left, ha, zero_comp,
      Adjunction.homAddEquiv_zero]

private theorem structureUnit_homEquiv_app_general
    {P : RingedSite} {Q : RingedSite}
    [P.siteTopology.HasSheafCompose (forget RingCat)]
    [Q.siteTopology.HasSheafCompose (forget RingCat)]
    [P.siteTopology.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
    [Q.siteTopology.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
    (h : P.ToposHom Q) [(SheafOfModules.restrictScalars h.structureMap).IsRightAdjoint]
    (U : Q.carrierᵒᵖ) (x : Q.structureSheaf.obj.obj U) :
    ((h.moduleAdjunction.homEquiv _ _) h.modulePullbackUnitIso.hom).val.app U x =
      (((RingedSite.ToposHom.unitCarrierIso Q).inv ≫ h.underlyingDirectImageMap ≫
        h.toTopos.pushforward.map (RingedSite.ToposHom.unitCarrierIso P).hom ≫
        (RingedSite.ToposHom.ModulePushforward.forgetIso h).inv.app
          (SheafOfModules.unit P.structureSheaf)).hom.app U) x := by
  rw [RingedSite.ToposHom.modulePullbackUnitIso_hom]
  unfold RingedSite.ToposHom.modulePullbackObjUnitToUnit
  rw [Equiv.apply_symm_apply]
  rfl

universe uP vP uQ vQ w

section

variable {P : RingedSite.{uP, vP, w}} {Q : RingedSite.{uQ, vQ, w}}
variable [P.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [Q.siteTopology.HasSheafCompose (forget RingCat.{w})]
variable [P.siteTopology.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [Q.siteTopology.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable (h : P.ToposHom Q)

private theorem moduleForget_inv_eq_id (M : SheafOfModules.{w} P.structureSheaf) :
    (RingedSite.ToposHom.ModulePushforward.forgetIso h).inv.app M = 𝟙 _ := by
  simp [RingedSite.ToposHom.ModulePushforward.forgetIso,
    RingedSite.ToposHom.ModulePushforward.scalarForgetIso,
    MorphismOfTopoiIn.moduleDirectImageForgetIso,
    MorphismOfTopoiIn.internalModuleDirectImageForgetIso,
    Functor.mapModuleOfFiniteProductsForgetIso,
    Sheaf.InternalModule.fromInternalUnderlyingIso,
    Sheaf.InternalModule.toInternalForgetIso, Sheaf.InternalModule.fromToIso,
    Sheaf.InternalModule.Comparison.fromToAppIso,
    Sheaf.InternalModule.Comparison.fromToInv]
  erw [h.toTopos.pushforward.map_id]
  rfl

private theorem ringForget_eq_refl :
    h.toTopos.ringDirectImageForgetIso = Iso.refl _ := by
  ext R U x
  simp [MorphismOfTopoiIn.ringDirectImageForgetIso,
    MorphismOfTopoiIn.internalRingDirectImageForgetIso,
    Functor.mapRingOfFiniteProductsForgetIso,
    Sheaf.InternalRing.toInternalForgetIso,
    Sheaf.InternalRing.fromInternalForgetIso]
  erw [h.toTopos.pushforward.map_id]
  rfl

variable [(SheafOfModules.restrictScalars.{w} h.structureMap).IsRightAdjoint]

private theorem structureUnit_homEquiv_app_direct (U : Q.carrierᵒᵖ)
    (x : Q.structureSheaf.obj.obj U) :
    ((h.moduleAdjunction.homEquiv _ _) h.modulePullbackUnitIso.hom).val.app U x =
      (SheafOfModules.unitToPushforwardObjUnit
        (SheafOfModules.ChangeOfRings.homOverId h.directStructureMap)).val.app U x := by
  rw [structureUnit_homEquiv_app_general h, moduleForget_inv_eq_id]
  have hunit : (RingedSite.ToposHom.unitCarrierIso P).hom = 𝟙 _ := rfl
  rw [hunit]
  erw [h.toTopos.pushforward.map_id]
  change h.underlyingDirectImageMap.hom.app U x = h.directStructureMap.hom.app U x
  unfold RingedSite.ToposHom.underlyingDirectImageMap
  erw [ringForget_eq_refl h]
  rfl

private theorem unitMap_comp_eq_zero_iff
    {M : SheafOfModules.{w} Q.structureSheaf}
    (a : M ⟶ SheafOfModules.unit Q.structureSheaf) :
    a ≫ SheafOfModules.unitToPushforwardObjUnit
      (SheafOfModules.ChangeOfRings.homOverId h.directStructureMap) = 0 ↔
        h.modulePullback.map a = 0 := by
  letI := RingedSite.ToposHom.modulePushforward_additive h
  letI := h.moduleAdjunction.left_adjoint_additive
  let e := h.modulePullbackUnitIso
  have hc := structureUnit_homEquiv_app_direct h
  have hzero : a ≫ SheafOfModules.unitToPushforwardObjUnit
      (SheafOfModules.ChangeOfRings.homOverId h.directStructureMap) = 0 ↔
      a ≫ (h.moduleAdjunction.homEquiv _ _) e.hom = 0 := by
    constructor
    · intro ha
      ext U x
      change ((h.moduleAdjunction.homEquiv _ _) e.hom).val.app U (a.val.app U x) = 0
      rw [hc]
      exact congrArg (fun k ↦ k.val.app U x) ha
    · intro ha
      ext U x
      change (SheafOfModules.unitToPushforwardObjUnit
        (SheafOfModules.ChangeOfRings.homOverId h.directStructureMap)).val.app U
          (a.val.app U x) = 0
      rw [← hc]
      exact congrArg (fun k ↦ k.val.app U x) ha
  exact hzero.trans (map_eq_zero_iff_comp_adjunct h.moduleAdjunction e a)

end

set_option backward.isDefEq.respectTransparency false in
private theorem directStructureMap_eq_structureSheafMap {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (ringedToposHom f).directStructureMap = structureSheafMap f := by
  ext U x
  have hc := congrArg (fun k ↦ k.hom.app U x)
    (EtaleRingedTopos.underlyingDirectImageMap_eq_structureUnderlying f)
  simp only [RingedSite.ToposHom.underlyingDirectImageMap] at hc
  erw [ringForget_eq_refl (ringedToposHom f)] at hc
  change (ringedToposHom f).directStructureMap.hom.app U x =
    (EtaleRingedTopos.structureUnderlying f).hom.app U x at hc
  change (ringedToposHom f).directStructureMap.hom.app U x =
    ((EtaleRingedTopos.structureUnderlying f ≫
      (EtaleRingedTopos.forgetIso f).inv.app (structureSheaf X)).hom.app U) x
  erw [EtaleRingedTopos.forgetIso_eq_refl]
  exact hc

set_option backward.isDefEq.respectTransparency false in
/-- The adjunction detects annihilation by the structure-sheaf map. -/
private theorem idealSheafMap_comp_eq_zero_iff {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) {M : Y.Modules}
    (a : M ⟶ SheafOfModules.unit (structureSheaf Y)) :
    a ≫ idealSheafMap f = 0 ↔ (Modules.pullback f).map a = 0 := by
  have h := unitMap_comp_eq_zero_iff (ringedToposHom f) a
  erw [directStructureMap_eq_structureSheafMap f] at h
  exact h

/-- An ideal vanishes along a morphism exactly when it is contained in its
structure-sheaf kernel. -/
theorem vanishes_iff_le_idealSheafSubobject {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) (I : IdealSubobject Y) :
    vanishes f I ↔ I ≤ idealSheafSubobject f := by
  change (Modules.pullback f).map I.arrow = 0 ↔ I ≤ idealSheafSubobject f
  rw [← idealSheafMap_comp_eq_zero_iff]
  constructor
  · exact le_kernelSubobject _ _
  · intro h
    rw [← Subobject.ofLE_arrow h, Category.assoc, kernelSubobject_arrow_comp, comp_zero]

/-- A morphism vanishes on the kernel of `𝒪_Y ⟶ f_* 𝒪_X`. -/
theorem vanishes_idealSheafSubobject {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : vanishes f (idealSheafSubobject f) :=
  (vanishes_iff_le_idealSheafSubobject f _).mpr le_rfl

/-- A `T`-point of `X` composes with `f` to a point of `Y` along which the kernel
ideal of `f` vanishes. -/
private theorem vanishes_homOfPoint_idealSheafSubobject {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) {T : (Over S)ᵒᵖ}
    (h : X.functorOfPoints.obj T) :
    vanishes (homOfPoint (f.app T h)) (idealSheafSubobject f) := by
  have heq : homOfPoint (f.app T h) = homOfPoint h ≫ f :=
    (yonedaEquiv_symm_naturality_right T.unop f h).symm
  rw [heq]
  change (Modules.pullback (homOfPoint h ≫ f)).map
    (idealSheafSubobject f).arrow = 0
  have hf := vanishes_idealSheafSubobject f
  change (Modules.pullback f).map (idealSheafSubobject f).arrow = 0 at hf
  apply (cancel_epi ((Modules.pullbackCompIso (homOfPoint h) f).hom.app
    (idealSheafSubobject f).toModule)).mp
  rw [comp_zero, ← (Modules.pullbackCompIso (homOfPoint h) f).hom.naturality]
  change (Modules.pullback (homOfPoint h)).map
    ((Modules.pullback f).map (idealSheafSubobject f).arrow) ≫ _ = 0
  rw [hf, Functor.map_zero, zero_comp]

/-- The kernel of the structure-sheaf map of a quasi-compact morphism of algebraic
spaces is a quasi-coherent ideal sheaf on its target. -/
instance isQuasiCoherent_idealSheafSubobject_of_quasiCompact
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [QuasiCompact f] :
    IsQuasiCoherent (idealSheafSubobject f) :=
  sorry

/-- The pointwise factorization through the vanishing functor of the kernel ideal
commutes with restriction along morphisms of test schemes. -/
private theorem toIdealImage_naturality {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T') :
    X.functorOfPoints.map φ ≫
        TypeCat.ofHom (fun (h : X.functorOfPoints.obj T') ↦
          (⟨f.app T' h, vanishes_homOfPoint_idealSheafSubobject f h⟩ :
            (subschemeFunctor (idealSheafSubobject f)).obj T')) =
      TypeCat.ofHom (fun (h : X.functorOfPoints.obj T) ↦
        (⟨f.app T h, vanishes_homOfPoint_idealSheafSubobject f h⟩ :
          (subschemeFunctor (idealSheafSubobject f)).obj T)) ≫
        (subschemeFunctor (idealSheafSubobject f)).map φ := by
  apply ConcreteCategory.hom_ext
  intro h
  apply Subtype.ext
  exact f.naturality_apply φ h

/-- The scheme-theoretic image of a quasi-compact morphism is the closed
subspace cut out by the kernel of its structure-sheaf map. -/
noncomputable def schemeTheoreticImage
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [QuasiCompact f] :
    ClosedSubspace Y :=
  @ClosedSubspace.ofQuasiCoherentIdeal S Y (idealSheafSubobject f)
    (isQuasiCoherent_idealSheafSubobject_of_quasiCompact f)

/-- The scheme-theoretic image inclusion is the canonical inclusion of the
closed subspace cut out by the kernel ideal. -/
theorem schemeTheoreticImage_ι
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [QuasiCompact f] :
    (schemeTheoreticImage f).ι =
      subschemeFunctorι (idealSheafSubobject f) :=
  @ClosedSubspace.ofQuasiCoherentIdeal_ι S Y (idealSheafSubobject f)
    (isQuasiCoherent_idealSheafSubobject_of_quasiCompact f)

/-- The ideal sheaf of the scheme-theoretic image is the kernel of the
structure-sheaf map of the original morphism. -/
theorem schemeTheoreticImage_idealSheaf
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) [QuasiCompact f] :
    (schemeTheoreticImage f).idealSheaf = idealSheafSubobject f :=
  @ClosedSubspace.ofQuasiCoherentIdeal_idealSheaf S Y (idealSheafSubobject f)
    (isQuasiCoherent_idealSheafSubobject_of_quasiCompact f)

/-- The factorization of a quasi-compact morphism through the closed subspace cut
out by `Hom.idealSheafSubobject f`. -/
def toIdealImage {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [QuasiCompact f] : X ⟶ subscheme (idealSheafSubobject f) where
  app T := TypeCat.ofHom fun (h : X.functorOfPoints.obj T) ↦
    (⟨f.app T h, by exact vanishes_homOfPoint_idealSheafSubobject f h⟩ :
      (subschemeFunctor (idealSheafSubobject f)).obj T)
  naturality := by
    intro T T' φ
    exact toIdealImage_naturality f φ

/-- The underlying `T`-point of `toIdealImage f` is the image under `f`. -/
theorem toIdealImage_app {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] (T : (Over S)ᵒᵖ)
    (h : X.functorOfPoints.obj T) :
    ((toIdealImage f).app T h).val = f.app T h :=
  rfl

/-- `toIdealImage f` composed with the closed-subspace inclusion is `f`. -/
theorem toIdealImage_comp_subschemeι {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] :
    toIdealImage f ≫ subschemeι (idealSheafSubobject f) = f := by
  apply NatTrans.ext
  rfl

/-- The kernel-subscheme factorization of a quasi-compact morphism is a
scheme-theoretic image factorization. -/
instance instIsSchemeTheoreticImage_toIdealImage {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticImage f (toIdealImage f)
      (subschemeι (idealSheafSubobject f)) := by
  refine ⟨toIdealImage_comp_subschemeι f, inferInstance, ?_⟩
  intro Z' toZ' ι' _ hZ'
  have hv := (IsClosedImmersion.exists_lift_iff_vanishes ι' f).mp ⟨toZ', hZ'⟩
  have hle := (vanishes_iff_le_idealSheafSubobject f _).mp hv
  let W := schemeTheoreticImage f
  let Zc : ClosedSubspace Y := ⟨Z', ι', inferInstance⟩
  have hle' : Zc.idealSheaf ≤ W.idealSheaf := by
    rw [schemeTheoreticImage_idealSheaf]
    exact hle
  obtain ⟨k, hk⟩ := (ClosedSubspace.idealSheaf_le_iff W Zc).mp hle'
  change subscheme (idealSheafSubobject f) ⟶ Z' at k
  change k ≫ ι' = subschemeι (idealSheafSubobject f) at hk
  refine ⟨k, ⟨hk, ?_⟩, ?_⟩
  · apply (cancel_mono ι').mp
    rw [Category.assoc, hk, toIdealImage_comp_subschemeι, hZ']
  · intro l hl
    exact (cancel_mono ι').mp (hl.1.trans hk.symm)

/-- The canonical map from the source to the kernel subscheme of a quasi-compact
morphism is dominant. -/
instance instDominant_toIdealImage {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) [QuasiCompact f] : Dominant (toIdealImage f) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.Hom

namespace AlgebraicGeometry.AlgebraicSpace.IsSchemeTheoreticImage

/-- A scheme-theoretic image of a quasi-compact morphism has the same kernel
ideal sheaf as the original morphism. -/
theorem idealSheafSubobject_eq {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (toImage : X ⟶ Z) (ι : Z ⟶ Y) [QuasiCompact f]
    [IsSchemeTheoreticImage f toImage ι] :
    Hom.idealSheafSubobject ι = Hom.idealSheafSubobject f := by
  letI : IsClosedImmersion ι :=
    IsSchemeTheoreticImage.isClosedImmersion (f := f) (toImage := toImage)
  let Z' : ClosedSubspace Y := ⟨Z, ι, inferInstance⟩
  let W := Hom.schemeTheoreticImage f
  have hW : W.idealSheaf = Hom.idealSheafSubobject f :=
    Hom.schemeTheoreticImage_idealSheaf f
  change Z'.idealSheaf = Hom.idealSheafSubobject f
  rw [← hW]
  apply le_antisymm
  · apply (ClosedSubspace.idealSheaf_le_iff W Z').mpr
    obtain ⟨k, hk, _⟩ :=
      IsSchemeTheoreticImage.exists_lift (f := f) (toImage := Hom.toIdealImage f)
        (ι := subschemeι (Hom.idealSheafSubobject f)) toImage ι
        (IsSchemeTheoreticImage.fac (f := f) (toImage := toImage) (ι := ι))
    exact ⟨k, hk.1⟩
  · apply (ClosedSubspace.idealSheaf_le_iff Z' W).mpr
    obtain ⟨k, hk, _⟩ :=
      IsSchemeTheoreticImage.exists_lift (f := f) (toImage := toImage) (ι := ι)
        (Hom.toIdealImage f) (subschemeι (Hom.idealSheafSubobject f))
        (Hom.toIdealImage_comp_subschemeι f)
    exact ⟨k, hk.1⟩

/-- Any scheme-theoretic image of a quasi-compact morphism admits a unique
comparison over `Y` to the kernel subscheme. -/
theorem existsUnique_toIdealImage {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (toImage : X ⟶ Z) (ι : Z ⟶ Y) [QuasiCompact f]
    [IsSchemeTheoreticImage f toImage ι] :
    ∃! k : Z ⟶ subscheme (Hom.idealSheafSubobject f),
      k ≫ subschemeι (Hom.idealSheafSubobject f) = ι ∧
        toImage ≫ k = Hom.toIdealImage f := by
  exact IsSchemeTheoreticImage.exists_lift (f := f) (toImage := toImage) (ι := ι)
    (Hom.toIdealImage f) (subschemeι (Hom.idealSheafSubobject f))
    (Hom.toIdealImage_comp_subschemeι f)

/-- Scheme-theoretic images of quasi-compact morphisms commute with étale base
change, as a statement about the closed inverse image. -/
instance instOfInverseImageEtale_of_quasiCompact {S : Scheme.{u}}
    {X Y Z V : AlgebraicSpace S} (f : X ⟶ Y) (toImage : X ⟶ Z) (ι : Z ⟶ Y)
    [QuasiCompact f] [IsSchemeTheoreticImage f toImage ι]
    [IsClosedImmersion ι] (φ : V ⟶ Y) [Etale φ] [HasPullback f φ] :
    IsSchemeTheoreticImage (pullback.snd f φ)
      (pullbackToInverseImage f toImage ι φ) (inverseImageι φ ι) :=
  sorry

/-- Scheme-theoretic images of quasi-compact morphisms commute with étale base
change, as a statement about chosen pullbacks. -/
instance of_pullback_etale_of_quasiCompact {S : Scheme.{u}}
    {X Y Z V : AlgebraicSpace S} (f : X ⟶ Y) (toImage : X ⟶ Z) (ι : Z ⟶ Y)
    [QuasiCompact f] [IsSchemeTheoreticImage f toImage ι] (φ : V ⟶ Y)
    [Etale φ] [HasPullback f φ] [HasPullback ι φ] :
    IsSchemeTheoreticImage (pullback.snd f φ)
      (pullbackToImage f toImage ι φ) (pullback.snd ι φ) := by
  letI : IsClosedImmersion ι :=
    IsSchemeTheoreticImage.isClosedImmersion (f := f) (toImage := toImage)
  let p := inverseImage_isPullback φ ι
  let a : pullback ι φ ⟶ inverseImage φ ι :=
    p.lift (pullback.snd ι φ) (pullback.fst ι φ) pullback.condition.symm
  have ha : a ≫ inverseImageι φ ι = pullback.snd ι φ :=
    p.lift_fst _ _ _
  have hfac : pullbackToImage f toImage ι φ ≫ pullback.snd ι φ =
      pullback.snd f φ :=
    pullback.lift_snd _ _ _
  refine ⟨hfac, IsClosedImmersion.of_isPullback
    (IsPullback.of_hasPullback ι φ).flip, ?_⟩
  intro Z' toZ' ι' _ hZ'
  obtain ⟨k, hk, _⟩ := IsSchemeTheoreticImage.exists_lift
    (f := pullback.snd f φ) (toImage := pullbackToInverseImage f toImage ι φ)
    (ι := inverseImageι φ ι) toZ' ι' hZ'
  refine ⟨a ≫ k, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, hk.1, ha]
  · apply (cancel_mono ι').mp
    simpa only [Category.assoc, hk.1, ha, hZ'] using hfac
  · intro l hl
    apply (cancel_mono ι').mp
    rw [hl.1, Category.assoc, hk.1, ha]

/-- The factorization map from the source of a quasi-compact morphism to its
scheme-theoretic image is dominant. -/
theorem dominant_toImage {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
    (f : X ⟶ Y) (toImage : X ⟶ Z) (ι : Z ⟶ Y) [QuasiCompact f]
    [IsSchemeTheoreticImage f toImage ι] : Dominant toImage := by
  letI : IsClosedImmersion ι :=
    IsSchemeTheoreticImage.isClosedImmersion (f := f) (toImage := toImage)
  obtain ⟨k, hk, _⟩ := IsSchemeTheoreticImage.exists_lift
    (f := f) (toImage := Hom.toIdealImage f)
    (ι := subschemeι (Hom.idealSheafSubobject f)) toImage ι
    (IsSchemeTheoreticImage.fac (f := f) (toImage := toImage) (ι := ι))
  obtain ⟨l, hl, _⟩ := existsUnique_toIdealImage f toImage ι
  have hlk : l ≫ k = 𝟙 Z := by
    apply (cancel_mono ι).mp
    rw [Category.assoc, hk.1, hl.1, Category.id_comp]
  letI : Surjective k := ⟨fun z ↦ ⟨Points.map l z, by
    rw [← Points.map_comp, hlk, Points.map_id]⟩⟩
  letI : Dominant k := ⟨by
    intro τ _
    letI := τ
    exact (Surjective.spec k).denseRange⟩
  have hd : Dominant (Hom.toIdealImage f ≫ k) := Dominant.comp _ _
  rwa [hk.2] at hd

end AlgebraicGeometry.AlgebraicSpace.IsSchemeTheoreticImage
