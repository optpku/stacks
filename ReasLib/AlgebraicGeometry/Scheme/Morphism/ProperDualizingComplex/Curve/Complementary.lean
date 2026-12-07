module

public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Complementary
public import ReasLib.AlgebraicGeometry.Scheme.Gorenstein
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.IdealSheafOperations
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.ClosedImmersion.Complementary
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.RiemannRoch
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.ProjectionFormula
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Reduced
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Union

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.DerivedQCoh
open AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex
open AlgebraicGeometry.Scheme.Modules.ClosedImmersion
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

private theorem unitToPushforwardObjUnit_isIso {S T : Scheme.{u}} (f : T ⟶ S)
    [IsIso f] :
    IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :
      (SheafOfModules.unit S.ringCatSheaf : S.Modules) ⟶ _) := by
  apply Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ConcreteCategory.bijective_of_isIso (f.app U)

private theorem closedSubschemeStructureSheafOn_ker_tensor_isomorphic
    {S T : Scheme.{u}} (f : T ⟶ S) [IsClosedImmersion f]
    (F : S.Modules) [F.IsQuasicoherent] :
    IsIsomorphic (closedSubschemeStructureSheafOn f.ker ⊗ F)
      ((Modules.pushforward f).obj ((Modules.pullback f).obj F)) := by
  obtain ⟨e⟩ := Modules.affineProjectionFormula f (SheafOfModules.unit T.ringCatSheaf) F
  refine ⟨(tensorRight F).mapIso ?_ ≪≫ e ≪≫ (Modules.pushforward f).mapIso ?_⟩
  · exact (Modules.pushforward f.imageι).mapIso
      (@asIso f.image.Modules _ _ _
        (SheafOfModules.unitToPushforwardObjUnit f.toImage.toRingCatSheafHom)
        (unitToPushforwardObjUnit_isIso f.toImage)) ≪≫
      (Modules.pushforwardComp f.toImage f.imageι).app _ ≪≫
      (Modules.pushforwardCongr f.toImage_imageι).app _
  · exact tensorIso (RingedSpace.unitIsoTensorUnit T.toRingedSpace) (Iso.refl _) ≪≫ λ_ _

set_option backward.isDefEq.respectTransparency false in
/-- The sum inclusion of two disjoint subobjects is monic. -/
private theorem complementary_biprodDesc_mono {C : Type*} [Category* C] [Abelian C]
    {M : C} (I J : Subobject M) (h : I ⊓ J = ⊥) :
    Mono (biprod.desc I.arrow J.arrow) := by
  apply Preadditive.mono_of_cancel_zero
  intro Z f hf
  have hsum : (f ≫ biprod.fst) ≫ I.arrow + (f ≫ biprod.snd) ≫ J.arrow = 0 := by
    simpa only [biprod.desc_eq, Preadditive.comp_add, Category.assoc] using hf
  have he : (f ≫ biprod.fst) ≫ I.arrow = (-(f ≫ biprod.snd)) ≫ J.arrow := by
    simpa only [Preadditive.neg_comp] using (eq_neg_of_add_eq_zero_left hsum)
  have hz : (f ≫ biprod.fst) ≫ I.arrow = 0 := by
    have hfac : (I ⊓ J).Factors ((f ≫ biprod.fst) ≫ I.arrow) :=
      (Subobject.inf_factors _).2
        ⟨Subobject.factors_comp_arrow (f ≫ biprod.fst),
          (Subobject.factors_iff _ _).2 ⟨-(f ≫ biprod.snd), he.symm⟩⟩
    rwa [h, Subobject.bot_factors_iff_zero] at hfac
  apply biprod.hom_ext
  · apply (cancel_mono I.arrow).1
    simpa only [zero_comp] using hz
  · apply (cancel_mono J.arrow).1
    simpa only [hz, zero_add, zero_comp] using hsum

set_option backward.isDefEq.respectTransparency false in
/-- The zero ideal datum represents the zero module subobject. -/
private theorem complementary_toSubobject_bot (S : Scheme.{u}) :
    (⊥ : S.IdealSheafData).toSubobject = ⊥ := by
  let I : S.IdealSheafData := ⊥
  letI : IsIso I.directQuotientMap := by
    apply Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ConcreteCategory.bijective_of_isIso (I.subschemeι.app U)
  have hz : I.toSubobject.arrow ≫ I.directQuotientMap = 0 := by
    rw [← I.π_comp_toSubobjectCokernelIso_hom, ← Category.assoc,
      cokernel.condition, zero_comp]
  have ha : I.toSubobject.arrow = 0 := zero_of_comp_mono _ hz
  simpa only [Subobject.mk_arrow] using
    (Subobject.mk_eq_bot_iff_zero (f := I.toSubobject.arrow)).2 ha

set_option backward.isDefEq.respectTransparency false in
/-- Disjoint ideal modules identify with their sum, preserving its inclusion. -/
private theorem complementary_idealSum_iso {S : Scheme.{u}}
    (I J : S.IdealSheafData) (h : I ⊓ J = ⊥) :
    ∃ e : (I.toModule ⊞ J.toModule) ≅ (I ⊔ J).toModule,
      e.hom ≫ (I ⊔ J).toSubobject.arrow =
        biprod.desc I.toSubobject.arrow J.toSubobject.arrow := by
  let a := biprod.desc I.toSubobject.arrow J.toSubobject.arrow
  have hsub : I.toSubobject ⊓ J.toSubobject = ⊥ := by
    rw [← IdealSheafData.toSubobject_inf, h, complementary_toSubobject_bot]
  letI : Mono a := complementary_biprodDesc_mono _ _ hsub
  have hm : Subobject.mk a = (I ⊔ J).toSubobject := by
    rw [IdealSheafData.toSubobject_sup]
    apply le_antisymm
    · apply Subobject.mk_le_of_comm
        (biprod.desc (Subobject.ofLE _ _ le_sup_left) (Subobject.ofLE _ _ le_sup_right))
      apply biprod.hom_ext' <;> simp [a]
    · apply sup_le
      · exact Subobject.le_mk_of_comm biprod.inl (by simp [a])
      · exact Subobject.le_mk_of_comm biprod.inr (by simp [a])
  refine ⟨Subobject.isoOfMkEq a _ hm, ?_⟩
  exact Subobject.ofMkLE_arrow hm.le

set_option backward.isDefEq.respectTransparency false in
/-- For a closed immersion, the kernel-ideal comparison preserves the inclusion. -/
private theorem complementary_idealSheaf_ker_iso {S T : Scheme.{u}}
    (i : T ⟶ S) [IsClosedImmersion i] :
    ∃ e : RingedSpace.Hom.idealSheaf i.toShHom ≅ i.ker.toModule,
      e.hom ≫ i.ker.toSubobject.arrow = RingedSpace.Hom.idealSheafι i.toShHom := by
  change ∃ e : Subobject.underlying.obj i.kernelIdealSubobject ≅
      Subobject.underlying.obj i.ker.toSubobject,
    e.hom ≫ i.ker.toSubobject.arrow = i.kernelIdealSubobject.arrow
  rw [Hom.ker_toSubobject]
  exact ⟨Iso.refl _, by simp⟩

set_option backward.isDefEq.respectTransparency false in
/-- The specified complementary ideal-sum sequence is short exact for every flat module. -/
private theorem complementary_idealSumSequence_shortExact {S T : Scheme.{u}}
    (i : T ⟶ S) [IsClosedImmersion i] [IsReduced S]
    (F : S.Modules) [MonoidalCategory.IsFlat F] :
    (Modules.ClosedImmersion.complementaryIdealSumSequence i F).ShortExact := by
  let j := complementaryClosureι i
  let K := i.ker ⊔ j.ker
  have hs := complementary_idealSum_iso j.ker i.ker
    (by rw [inf_comm, complementaryClosure_ideal_inf_eq_bot])
  rw [sup_comm] at hs
  obtain ⟨eSum, hSum⟩ := hs
  obtain ⟨ej, hj⟩ := complementary_idealSheaf_ker_iso j
  obtain ⟨ei, hi⟩ := complementary_idealSheaf_ker_iso i
  let e₀ : (RingedSpace.Hom.idealSheaf j.toShHom ⊞
      RingedSpace.Hom.idealSheaf i.toShHom) ≅
      RingedSpace.Hom.idealSheaf K.subschemeι.toShHom :=
    biprod.mapIso ej ei ≪≫ eSum
  have h₀ : e₀.hom ≫ RingedSpace.Hom.idealSheafι K.subschemeι.toShHom =
      biprod.desc (RingedSpace.Hom.idealSheafι j.toShHom)
        (RingedSpace.Hom.idealSheafι i.toShHom) := by
    change ((biprod.mapIso ej ei).hom ≫ eSum.hom) ≫ K.toSubobject.arrow = _
    rw [Category.assoc, hSum]
    apply biprod.hom_ext' <;> simp [hj, hi]
  let G := tensorRight F
  letI : PreservesBinaryBiproducts G :=
    preservesBinaryBiproducts_of_preservesBinaryProducts G
  let e₁ := (G.mapBiprod (RingedSpace.Hom.idealSheaf j.toShHom)
    (RingedSpace.Hom.idealSheaf i.toShHom)).symm ≪≫ G.mapIso e₀
  have h₁ : e₁.hom ≫ G.map (RingedSpace.Hom.idealSheafι K.subschemeι.toShHom) =
      biprod.desc (G.map (RingedSpace.Hom.idealSheafι j.toShHom))
        (G.map (RingedSpace.Hom.idealSheafι i.toShHom)) := by
    change ((G.mapBiprod _ _).inv ≫ G.map e₀.hom) ≫ _ = _
    rw [Category.assoc, ← G.map_comp, h₀, biprod.mapBiprod_inv_map_desc]
  have hmap : e₁.hom ≫ Modules.ClosedImmersion.idealTensorMap K.subschemeι F =
      biprod.desc (Modules.ClosedImmersion.idealTensorMap j F)
        (Modules.ClosedImmersion.idealTensorMap i F) := by
    simp only [Modules.ClosedImmersion.idealTensorMap, tensorHom_id]
    change e₁.hom ≫ G.map (RingedSpace.Hom.idealSheafι K.subschemeι.toShHom) ≫
      (RingedSpace.unitIsoTensorUnit S.toRingedSpace).hom ▷ F ≫ (λ_ F).hom = _
    rw [← Category.assoc, h₁]
    apply biprod.hom_ext' <;>
      simp [G]
  let e : Modules.ClosedImmersion.complementaryIdealSumSequence i F ≅
      Modules.ClosedImmersion.sequence K.subschemeι F :=
    ShortComplex.isoMk e₁ (Iso.refl _) (Iso.refl _)
      (by simpa [Modules.ClosedImmersion.complementaryIdealSumSequence,
        Modules.ClosedImmersion.sequence, j, K] using hmap)
      (by simp [Modules.ClosedImmersion.complementaryIdealSumSequence,
        Modules.ClosedImmersion.sequence, j, K])
  exact ShortComplex.shortExact_of_iso e.symm
    (Modules.ClosedImmersion.sequence_shortExact K.subschemeι F)

set_option backward.isDefEq.respectTransparency false in
/-- An ideal disjoint from the kernel ideal still embeds after taking the closed quotient. -/
private theorem complementary_ideal_quotient_mono {S T : Scheme.{u}}
    (I : S.IdealSheafData) (f : T ⟶ S) [IsClosedImmersion f]
    (h : I ⊓ f.ker = ⊥) :
    Mono (I.toSubobject.arrow ≫
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  have hsub : I.toSubobject ⊓ f.kernelIdealSubobject = ⊥ := by
    rw [← Hom.ker_toSubobject, ← IdealSheafData.toSubobject_inf,
      h, complementary_toSubobject_bot]
  apply Preadditive.mono_of_cancel_zero
  intro Z g hg
  have hsame : (g ≫ I.toSubobject.arrow) ≫
      SheafOfModules.RingedSite.KernelIdeal.map
        (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom) = 0 := by
    ext U x
    exact congrArg (fun a ↦ a.val.app U x) hg
  have hfac : (I.toSubobject ⊓ f.kernelIdealSubobject).Factors
      (g ≫ I.toSubobject.arrow) :=
    (Subobject.inf_factors _).2
      ⟨Subobject.factors_comp_arrow g, kernelSubobject_factors _ _ hsame⟩
  have hz : g ≫ I.toSubobject.arrow = 0 := by
    rwa [hsub, Subobject.bot_factors_iff_zero] at hfac
  exact zero_of_comp_mono _ hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A disjoint ideal is the pushforward of its inverse-image ideal, with its specified inclusion. -/
private theorem complementary_ideal_pushforward {S T : Scheme.{u}}
    (I : S.IdealSheafData) (f : T ⟶ S) [IsClosedImmersion f]
    (h : I ⊓ f.ker = ⊥) :
    ∃ e : I.toModule ≅ (Modules.pushforward f).obj (I.comap f).toModule,
      e.hom ≫ (Modules.pushforward f).map (I.comap f).toSubobject.arrow =
        I.toSubobject.arrow ≫
          SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
  let ρ := f.toRingCatSheafHom
  let P := Modules.pushforward f
  let adj := SheafOfModules.pullbackPushforwardAdjunction ρ
  let η := adj.unit.app I.toModule
  let g := I.toSubobject.arrow ≫ SheafOfModules.unitToPushforwardObjUnit ρ
  letI : Mono g := complementary_ideal_quotient_mono I f h
  have hM : SheafOfModules.IsAnnihilatedByKernel ρ I.toModule := by
    intro U r m hr
    have hinj : Function.Injective (g.val.app U) :=
      (ModuleCat.mono_iff_injective
        ((SheafOfModules.evaluation S.ringCatSheaf U).map g)).mp inferInstance
    apply hinj
    rw [map_smul, map_zero]
    change (ρ.hom.app U r) * _ = 0
    rw [hr, zero_mul]
  letI : IsIso η :=
    (RingedSpace.IsClosedImmersion.mem_essImage_iff_isIso_unit_app (i := f.toShHom) I.toModule).mp
      ((RingedSpace.IsClosedImmersion.mem_essImage_iff (i := f.toShHom) I.toModule).mpr hM)
  let p := RingedSpace.IdealSubobject.pullbackMap I.toSubobject f.toShHom
  have hfac : η ≫ P.map p = g := by
    change adj.unit.app I.toModule ≫ (SheafOfModules.pushforward ρ).map
      ((SheafOfModules.pullback ρ).map I.toSubobject.arrow ≫
        SheafOfModules.pullbackObjUnitToUnit ρ) =
      I.toSubobject.arrow ≫ SheafOfModules.unitToPushforwardObjUnit ρ
    rw (config := { transparency := .all })
      [Functor.map_comp, ← Category.assoc, adj.unit_naturality, Category.assoc]
    congr 1
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit ρ
  letI : Mono (P.map p) := by
    have he : P.map p = inv η ≫ g := by
      rw [← hfac, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    rw [he]
    infer_instance
  let ff := RingedSpace.IsClosedImmersion.pushforwardFullyFaithful (i := f.toShHom)
  letI : P.Faithful := ff.faithful
  letI : Mono p := Functor.mono_of_mono_map P inferInstance
  let pf := RingedSpace.IdealSubobject.pullbackFactor I.toSubobject f.toShHom
  have hpf : pf ≫ (RingedSpace.IdealSubobject.pullback I.toSubobject f.toShHom).arrow = p :=
    imageSubobject_arrow_comp p
  letI : Mono pf := mono_of_mono_fac hpf
  letI : IsIso pf := isIso_of_mono_of_epi pf
  have hc := IdealSheafData.toSubobject_comap I f
  let ep := eqToIso (congrArg (fun J : T.IdealSubobject ↦ J.toModule) hc.symm)
  have hep : ep.hom ≫ (I.comap f).toSubobject.arrow =
      (RingedSpace.IdealSubobject.pullback I.toSubobject f.toShHom).arrow :=
    Subobject.arrow_congr _ _ hc.symm
  refine ⟨asIso η ≪≫ P.mapIso (asIso pf ≪≫ ep), ?_⟩
  change (η ≫ P.map (pf ≫ ep.hom)) ≫ P.map (I.comap f).toSubobject.arrow = g
  rw [Category.assoc, ← P.map_comp, Category.assoc, hep, hpf]
  exact hfac

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)
variable [h_proper : IsProper X.hom]
variable [h_gorenstein : Gorenstein X.left]
variable [h_X_reduced : IsReduced X.left]
variable [h_X_equidimensional : TopologicalSpace.EquidimensionalSpace X.left]
variable (h_X_dimension : topologicalKrullDim X.left = 1)
variable {Y : Scheme.{u}} (i : Y ⟶ X.left)
variable [h_i_closed : IsClosedImmersion i]
variable [h_Y_reduced : IsReduced Y]
variable [h_Y_equidimensional : TopologicalSpace.EquidimensionalSpace Y]
variable (h_Y_dimension : topologicalKrullDim Y = 1)

include h_proper h_gorenstein h_X_reduced h_X_equidimensional h_X_dimension
  h_i_closed h_Y_reduced h_Y_equidimensional h_Y_dimension

/-- A reduced one-dimensional closed subscheme of a Gorenstein proper curve is Cohen--Macaulay. -/
theorem cohenMacaulay_closedSubscheme : Scheme.CohenMacaulay Y := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (i ≫ X.hom)
  exact CohenMacaulay.of_isReduced_of_topologicalKrullDim_le_one Y h_Y_dimension.le

/-- The complementary closure of a reduced one-dimensional closed subscheme of a Gorenstein
proper curve is Cohen--Macaulay. -/
theorem cohenMacaulay_complementaryClosure :
    Scheme.CohenMacaulay (complementaryClosure i) := by
  letI : IsLocallyNoetherian (complementaryClosure i) :=
    LocallyOfFiniteType.isLocallyNoetherian (complementaryClosureι i ≫ X.hom)
  letI : IsReduced (complementaryClosure i) := by
    change IsReduced (i.ker.openComplement.ι.ker.subscheme)
    rw [Hom.ker_eq_vanishingIdeal_closure_range_of_isReduced]
    infer_instance
  have hdim := Topology.IsInducing.topologicalKrullDim_le
    (IsClosedImmersion.isClosedEmbedding (complementaryClosureι i)).isEmbedding.isInducing
  exact CohenMacaulay.of_isReduced_of_topologicalKrullDim_le_one _
    (hdim.trans h_X_dimension.le)

/-- The ideal sheaf of the closed subscheme is the pushforward of its restriction to the
complementary closure, compatibly with the ideal inclusion. -/
theorem idealSheaf_closedSubscheme_pushforward :
    ∃ e : i.ker.toModule ≅
        (Modules.pushforward (complementaryClosureι i)).obj
          (idealOnComplementaryClosure i).toModule,
      e.hom ≫ (Modules.pushforward (complementaryClosureι i)).map
          (idealOnComplementaryClosure i).toSubobject.arrow =
        (i.ker).toSubobject.arrow ≫ SheafOfModules.unitToPushforwardObjUnit
          (complementaryClosureι i).toRingCatSheafHom := by
  exact complementary_ideal_pushforward i.ker (complementaryClosureι i)
    (complementaryClosure_ideal_inf_eq_bot i)

/-- The ideal sheaf of the complementary closure is the pushforward of its restriction to the
closed subscheme, compatibly with the ideal inclusion. -/
theorem idealSheaf_complementaryClosure_pushforward :
    ∃ e : (complementaryClosureι i).ker.toModule ≅
        (Modules.pushforward i).obj (idealOnClosedSubscheme i).toModule,
      e.hom ≫ (Modules.pushforward i).map
          (idealOnClosedSubscheme i).toSubobject.arrow =
        (complementaryClosureι i).ker.toSubobject.arrow ≫
          SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom := by
  exact complementary_ideal_pushforward (complementaryClosureι i).ker i
    (by rw [inf_comm, complementaryClosure_ideal_inf_eq_bot])

/-- The dualizing module of the closed subscheme is the intersection ideal tensored with the
pullback of the ambient dualizing module. -/
theorem dualizingModule_closedSubscheme_isomorphic :
    IsIsomorphic (curveDualizingModule (i ≫ X.hom))
      ((idealOnClosedSubscheme i).toModule ⊗
        (Scheme.Modules.pullback i).obj (curveDualizingModule X.hom)) := sorry

/-- The pushforward of the dualizing module of the closed subscheme is the complementary ideal
tensored with the ambient dualizing module. -/
theorem pushforward_dualizingModule_closedSubscheme_isomorphic :
    IsIsomorphic
      ((Scheme.Modules.pushforward i).obj (curveDualizingModule (i ≫ X.hom)))
      ((complementaryClosureι i).ker.toModule ⊗ curveDualizingModule X.hom) := by
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_X_dimension⟩
  letI := (idealOnClosedSubscheme i).toModule_isQuasicoherent
  obtain ⟨e⟩ := dualizingModule_closedSubscheme_isomorphic
    X h_X_dimension i h_Y_dimension
  obtain ⟨f, _⟩ := idealSheaf_complementaryClosure_pushforward
    X h_X_dimension i h_Y_dimension
  obtain ⟨p⟩ := Modules.affineProjectionFormula i
    (idealOnClosedSubscheme i).toModule (curveDualizingModule X.hom)
  exact ⟨(Modules.pushforward i).mapIso e ≪≫ p.symm ≪≫
    (tensorRight (curveDualizingModule X.hom)).mapIso f.symm⟩

/-- The dualizing module of the complementary closure is its intersection ideal tensored with the
pullback of the ambient dualizing module. -/
theorem dualizingModule_complementaryClosure_isomorphic :
    IsIsomorphic (curveDualizingModule (complementaryClosureι i ≫ X.hom))
      ((idealOnComplementaryClosure i).toModule ⊗
        (Scheme.Modules.pullback (complementaryClosureι i)).obj
          (curveDualizingModule X.hom)) := sorry

/-- The pushforward of the dualizing module of the complementary closure is the ideal of the
closed subscheme tensored with the ambient dualizing module. -/
theorem pushforward_dualizingModule_complementaryClosure_isomorphic :
    IsIsomorphic
      ((Scheme.Modules.pushforward (complementaryClosureι i)).obj
        (curveDualizingModule (complementaryClosureι i ≫ X.hom)))
      (i.ker.toModule ⊗ curveDualizingModule X.hom) := by
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_X_dimension⟩
  letI := (idealOnComplementaryClosure i).toModule_isQuasicoherent
  obtain ⟨e⟩ := dualizingModule_complementaryClosure_isomorphic
    X h_X_dimension i h_Y_dimension
  obtain ⟨f, _⟩ := idealSheaf_closedSubscheme_pushforward
    X h_X_dimension i h_Y_dimension
  obtain ⟨p⟩ := Modules.affineProjectionFormula (complementaryClosureι i)
    (idealOnComplementaryClosure i).toModule (curveDualizingModule X.hom)
  exact ⟨(Modules.pushforward (complementaryClosureι i)).mapIso e ≪≫ p.symm ≪≫
    (tensorRight (curveDualizingModule X.hom)).mapIso f.symm⟩

/-- The Mayer--Vietoris structure-sheaf sequence tensored with the ambient dualizing module is
short exact. -/
theorem dualizingMayerVietoris_shortExact :
    ((schemeTheoreticUnionShortComplex i.ker (complementaryClosureι i).ker).map
      (tensorRight (curveDualizingModule X.hom))).ShortExact := by
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_X_dimension⟩
  exact (schemeTheoreticUnion_structureSheaf_shortExact
    i.ker (complementaryClosureι i).ker).map_of_exact _

/-- The ideal-tensor sequence for the complementary closure and the ambient dualizing module is
short exact. -/
theorem complementaryClosure_idealTensor_shortExact :
    (sequence (complementaryClosureι i)
      (curveDualizingModule X.hom)).ShortExact := by
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_X_dimension⟩
  exact sequence_shortExact _ _

/-- The ideal-tensor sequence for the closed subscheme and the ambient dualizing module is short
exact. -/
theorem closedSubscheme_idealTensor_shortExact :
    (sequence i (curveDualizingModule X.hom)).ShortExact := by
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_X_dimension⟩
  exact sequence_shortExact _ _

/-- The direct sum of the two ideal-tensor inclusions into the dualizing module, followed by
restriction to the intersection, is short exact. -/
theorem dualizingDirectSum_shortExact :
    (Modules.ClosedImmersion.complementaryIdealSumSequence i
      (curveDualizingModule X.hom)).ShortExact := by
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_X_dimension⟩
  exact complementary_idealSumSequence_shortExact i (curveDualizingModule X.hom)

/-- The ideal-tensor and restriction sequence on the closed subscheme is short exact. -/
theorem closedSubscheme_restrictedDualizing_shortExact :
    (sequence (idealOnClosedSubscheme i).subschemeι
      ((Modules.pullback i).obj (curveDualizingModule X.hom))).ShortExact := by
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_X_dimension⟩
  exact sequence_shortExact _ _

/-- The ideal-tensor and restriction sequence on the complementary closure is short exact. -/
theorem complementaryClosure_restrictedDualizing_shortExact :
    (sequence (idealOnComplementaryClosure i).subschemeι
      ((Modules.pullback (complementaryClosureι i)).obj
        (curveDualizingModule X.hom))).ShortExact := by
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_X_dimension⟩
  exact sequence_shortExact _ _

/-- The ideal-sum sequence identifies its first object with the two pushed-forward dualizing
modules and its third object with the intersection structure sheaf. -/
theorem dualizingDirectSum_objects :
    let S := Modules.ClosedImmersion.complementaryIdealSumSequence i
      (curveDualizingModule X.hom)
    IsIsomorphic S.X₁
        ((Modules.pushforward i).obj (curveDualizingModule (i ≫ X.hom)) ⊞
          (Modules.pushforward (complementaryClosureι i)).obj
            (curveDualizingModule (complementaryClosureι i ≫ X.hom))) ∧
      IsIsomorphic S.X₃ (complementaryIntersectionStructureSheaf i) := sorry

/-- The restricted sequence on the closed subscheme identifies its first and third objects with
the dualizing module and intersection structure sheaf. -/
theorem closedSubscheme_restrictedDualizing_objects :
    let S := sequence (idealOnClosedSubscheme i).subschemeι
      ((Modules.pullback i).obj (curveDualizingModule X.hom))
    IsIsomorphic S.X₁ (curveDualizingModule (i ≫ X.hom)) ∧
      IsIsomorphic S.X₃ (closedSubschemeStructureSheafOn (idealOnClosedSubscheme i)) := sorry

/-- The restricted sequence on the complementary closure identifies its first and third objects
with the dualizing module and intersection structure sheaf. -/
theorem complementaryClosure_restrictedDualizing_objects :
    let S := sequence (idealOnComplementaryClosure i).subschemeι
      ((Modules.pullback (complementaryClosureι i)).obj (curveDualizingModule X.hom))
    IsIsomorphic S.X₁ (curveDualizingModule (complementaryClosureι i ≫ X.hom)) ∧
      IsIsomorphic S.X₃ (closedSubschemeStructureSheafOn (idealOnComplementaryClosure i)) := sorry

/-- The first object of the Mayer--Vietoris row is the ambient dualizing module. -/
theorem dualizingMayerVietoris_left_isomorphic :
    let S := (schemeTheoreticUnionShortComplex i.ker (complementaryClosureι i).ker).map
      (tensorRight (curveDualizingModule X.hom))
    IsIsomorphic S.X₁ (curveDualizingModule X.hom) := by
  change IsIsomorphic
    (closedSubschemeStructureSheafOn (i.ker ⊓ (complementaryClosureι i).ker) ⊗
      curveDualizingModule X.hom) (curveDualizingModule X.hom)
  rw [complementaryClosure_ideal_inf_eq_bot i]
  let f := (⊥ : X.left.IdealSheafData).subschemeι
  letI := unitToPushforwardObjUnit_isIso f
  exact ⟨tensorIso ((asIso (SheafOfModules.unitToPushforwardObjUnit
    f.toRingCatSheafHom)).symm ≪≫ RingedSpace.unitIsoTensorUnit X.left.toRingedSpace)
    (Iso.refl _) ≪≫ λ_ _⟩

/-- The middle object of the Mayer--Vietoris row is the biproduct of the two restricted modules. -/
theorem dualizingMayerVietoris_middle_isomorphic :
    let S := (schemeTheoreticUnionShortComplex i.ker (complementaryClosureι i).ker).map
      (tensorRight (curveDualizingModule X.hom))
    IsIsomorphic S.X₂
      ((Modules.pushforward i).obj ((Modules.pullback i).obj (curveDualizingModule X.hom)) ⊞
        (Modules.pushforward (complementaryClosureι i)).obj
          ((Modules.pullback (complementaryClosureι i)).obj (curveDualizingModule X.hom))) := by
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_X_dimension⟩
  obtain ⟨eY⟩ := closedSubschemeStructureSheafOn_ker_tensor_isomorphic
    i (curveDualizingModule X.hom)
  obtain ⟨eZ⟩ := closedSubschemeStructureSheafOn_ker_tensor_isomorphic
    (complementaryClosureι i) (curveDualizingModule X.hom)
  exact ⟨PreservesLimitPair.iso (tensorRight (curveDualizingModule X.hom)) _ _ ≪≫
    (biprod.isoProd _ _).symm ≪≫ biprod.mapIso eY eZ⟩

/-- The third object of the Mayer--Vietoris row is the intersection structure sheaf. -/
theorem dualizingMayerVietoris_right_isomorphic :
    let S := (schemeTheoreticUnionShortComplex i.ker (complementaryClosureι i).ker).map
      (tensorRight (curveDualizingModule X.hom))
    IsIsomorphic S.X₃ (complementaryIntersectionStructureSheaf i) := by
  letI : Fact (topologicalKrullDim X.left = 1) := ⟨h_X_dimension⟩
  obtain ⟨e⟩ := Modules.affineProjectionFormula
    (i.ker ⊔ (complementaryClosureι i).ker).subschemeι
    (SheafOfModules.unit (i.ker ⊔ (complementaryClosureι i).ker).subscheme.ringCatSheaf)
    (curveDualizingModule X.hom)
  obtain ⟨t⟩ := (dualizingDirectSum_objects X h_X_dimension i h_Y_dimension).2
  exact ⟨e ≪≫ (Modules.pushforward
    (i.ker ⊔ (complementaryClosureι i).ker).subschemeι).mapIso
      (tensorIso (RingedSpace.unitIsoTensorUnit _) (Iso.refl _) ≪≫ λ_ _) ≪≫ t⟩

/-- The first object of the complementary-closure ideal-tensor row is the pushforward of the
dualizing module of the closed subscheme. -/
theorem complementaryClosure_idealTensor_left_isomorphic :
    IsIsomorphic (sequence (complementaryClosureι i) (curveDualizingModule X.hom)).X₁
      ((Modules.pushforward i).obj (curveDualizingModule (i ≫ X.hom))) := by
  obtain ⟨e⟩ := pushforward_dualizingModule_closedSubscheme_isomorphic
    X h_X_dimension i h_Y_dimension
  have h := congrArg (fun I : X.left.IdealSubobject ↦ I.toModule)
    (Hom.ker_toSubobject (complementaryClosureι i))
  exact ⟨(tensorIso (RingedSpace.Hom.kernelIdealIso
    (complementaryClosureι i).toShHom).symm (Iso.refl _)) ≪≫
    (tensorRight (curveDualizingModule X.hom)).mapIso (eqToIso h.symm) ≪≫ e.symm⟩

/-- The first object of the closed-subscheme ideal-tensor row is the pushforward of the dualizing
module of the complementary closure. -/
theorem closedSubscheme_idealTensor_left_isomorphic :
    IsIsomorphic (sequence i (curveDualizingModule X.hom)).X₁
      ((Modules.pushforward (complementaryClosureι i)).obj
        (curveDualizingModule (complementaryClosureι i ≫ X.hom))) := by
  obtain ⟨e⟩ := pushforward_dualizingModule_complementaryClosure_isomorphic
    X h_X_dimension i h_Y_dimension
  have h := congrArg (fun I : X.left.IdealSubobject ↦ I.toModule)
    (Hom.ker_toSubobject i)
  exact ⟨(tensorIso (RingedSpace.Hom.kernelIdealIso i.toShHom).symm (Iso.refl _)) ≪≫
    (tensorRight (curveDualizingModule X.hom)).mapIso (eqToIso h.symm) ≪≫ e.symm⟩

end AlgebraicGeometry.Scheme

end
