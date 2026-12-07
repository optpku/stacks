module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FreeFlatCover.Flat
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Definition
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.Algebra.Homology.ShortComplex.Pushout

/-!
# Existence obstructions for extensions on a first-order thickening

A prescribed infinitesimal map determines an Ext² class by a flat cover,
an injective embedding, and descent of the resulting quotient extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian (Ext)

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening.ModuleExtension

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable {𝒪' 𝒪 : Sheaf J CommRingCat.{max u v}} (π : 𝒪' ⟶ 𝒪)
variable [hπ : IsFirstOrderThickening π]
variable [HasFunctorialInjectives (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)]
variable [(SheafOfModules.restrictScalars (ringSheafMap π)).IsRightAdjoint]
variable [SheafOfModules.Localization.HasLowerShriek.{max u v} (ringSheaf J 𝒪')]

-- Concrete public data may depend on private proof certificates. This compiler
-- compatibility option keeps those certificates out of the reusable API.
set_option backward.privateInPublic true

namespace ExistenceObstructionConstruction

/-- The kernel sequence of the canonical free flat cover of a restricted module. -/
private def flatCoverKernelSequence
    (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :=
  ShortComplex.kernelSequence (FreeFlatCover.πApp ((restrictionAlong π).obj F))

/-- The kernel sequence of the canonical free flat cover is short exact. -/
private theorem flatCoverKernelSequence_shortExact
    (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
    (flatCoverKernelSequence π F).ShortExact := by
  apply ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact (FreeFlatCover.πApp ((restrictionAlong π).obj F)))
  · infer_instance
  · exact FreeFlatCover.epi_πApp ((restrictionAlong π).obj F)

set_option backward.isDefEq.respectTransparency false in
/-- The kernel ideal acts trivially on every module restricted from the quotient. -/
private theorem idealAction_restriction_eq_zero
    (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
    IdealSheaf.action (KernelIdeal.subobject π) ((restrictionAlong π).obj F) = 0 := by
  apply (cancel_epi (ModuleSheafification.tensorObjIso 𝒪'
    (KernelIdeal.sheaf π) ((restrictionAlong π).obj F)).inv).1
  apply (moduleSheafificationHomEquiv 𝒪' _ _).injective
  rw [moduleSheafificationHomEquiv_apply, moduleSheafificationHomEquiv_apply]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change TensorProduct (𝒪'.obj.obj U) ((KernelIdeal.sheaf π).val.obj U)
    (((restrictionAlong π).obj F).val.obj U) at t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simpa only [map_add, ht, ht']
  | tmul x y =>
    change (IdealSheaf.action (KernelIdeal.subobject π)
      ((restrictionAlong π).obj F)).val.app U (tensorSection 𝒪' U x y) = 0
    rw [IdealSheaf.action_tensorSection]
    have ht : tensorSection 𝒪' (F := unitModule J 𝒪')
        (G := (restrictionAlong π).obj F) U (KernelIdeal.ιApp π U x) y =
        KernelIdeal.ιApp π U x • tensorSection 𝒪' U (1 : 𝒪'.obj.obj U) y := by
      simpa using congrArg (fun f ↦ f y)
        ((tensorSectionLinear 𝒪' (unitModule J 𝒪')
          ((restrictionAlong π).obj F) U).map_smul (KernelIdeal.ιApp π U x)
            (1 : 𝒪'.obj.obj U))
    rw [ht, map_smul]
    change (π.hom.app U).hom (KernelIdeal.ιApp π U x) •
      (show F.val.obj U from
        (((unitIsoTensorUnit (J := J) (𝒪 := 𝒪') ▷ᵢ (restrictionAlong π).obj F) ≪≫
          λ_ ((restrictionAlong π).obj F)).hom.val.app U)
            (tensorSection 𝒪' U (1 : 𝒪'.obj.obj U) y)) = 0
    rw [show (π.hom.app U).hom (KernelIdeal.ιApp π U x) = 0 from
      KernelIdeal.ιApp_mem_sectionIdeal π U x, zero_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The kernel-ideal action on the free flat cover is killed by its covering map. -/
private theorem action_flatCover_comp_πApp
    (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
    IdealSheaf.action (KernelIdeal.subobject π)
          (FreeFlatCover.obj ((restrictionAlong π).obj F)) ≫
        FreeFlatCover.πApp ((restrictionAlong π).obj F) = 0 := by
  rw [← IdealSheaf.action_naturality, idealAction_restriction_eq_zero, comp_zero]

/-- The kernel-ideal action on the cover lifted to the kernel of its projection. -/
private def liftedIdealAction
    (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :=
  kernel.lift (FreeFlatCover.πApp ((restrictionAlong π).obj F))
    (IdealSheaf.action (KernelIdeal.subobject π)
      (FreeFlatCover.obj ((restrictionAlong π).obj F)))
    (action_flatCover_comp_πApp π F)

set_option backward.isDefEq.respectTransparency false in
/-- The lifted ideal action descends through the tensor of the kernel inclusion. -/
private theorem idealQuotientIncl_zero
    (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
    (tensorLeft (KernelIdeal.sheaf π)).map
        (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F))) ≫
      (liftedIdealAction π F ≫
        cokernel.π (IdealSheaf.action (KernelIdeal.subobject π)
          (kernel (FreeFlatCover.πApp ((restrictionAlong π).obj F))))) = 0 := by
  have h :
      (tensorLeft (KernelIdeal.sheaf π)).map
          (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F))) ≫
        liftedIdealAction π F =
      IdealSheaf.action (KernelIdeal.subobject π)
        (kernel (FreeFlatCover.πApp ((restrictionAlong π).obj F))) := by
    apply (cancel_mono (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F)))).1
    rw [Category.assoc, liftedIdealAction, kernel.lift_ι]
    exact IdealSheaf.action_naturality (KernelIdeal.subobject π) _
  rw [← Category.assoc, h, cokernel.condition]

/-- The comparison from the ideal tensor quotient to the kernel modulo ideal action. -/
private def idealQuotientIncl
    (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :=
  cokernel.desc
    ((tensorLeft (KernelIdeal.sheaf π)).map
      (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F))))
    (liftedIdealAction π F ≫
      cokernel.π (IdealSheaf.action (KernelIdeal.subobject π)
        (kernel (FreeFlatCover.πApp ((restrictionAlong π).obj F)))))
    (idealQuotientIncl_zero π F)

include hπ in
/-- The ideal quotient comparison is monomorphic after extension of scalars. -/
private theorem idealQuotientIncl_extendScalars_mono
    (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
    Mono ((ChangeOfRings.extendScalars (ringSheafMap π)).map
      (idealQuotientIncl π F)) := sorry

/-- The prescribed infinitesimal map expressed over the source ring sheaf. -/
private def restrictedComparison
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :
    moduleTensor (KernelIdeal.sheaf π) ((restrictionAlong π).obj F) ⟶
      (restrictionAlong π).obj K :=
  moduleTensorMap (restrictIdealModuleIso hπ.isSquareZero).inv (𝟙 _) ≫
    Restriction.tensorComparison π (ideal π) F ≫ (restrictionAlong π).map c

/-- Tensoring the cover projection and applying the prescribed map kills the kernel tensor. -/
private theorem idealQuotientToKernel_comp_zero
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :
    (tensorLeft (KernelIdeal.sheaf π)).map
        (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F))) ≫
      ((tensorLeft (KernelIdeal.sheaf π)).map
          (FreeFlatCover.πApp ((restrictionAlong π).obj F)) ≫
        restrictedComparison π F K c) = 0 := by
  rw [← Category.assoc, ← (tensorLeft (KernelIdeal.sheaf π)).map_comp]
  rw [kernel.condition]
  rw [Functor.map_zero, zero_comp]

/-- The map from the ideal tensor quotient to the prescribed coefficient module. -/
private def idealQuotientToKernel
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :=
  cokernel.desc
    ((tensorLeft (KernelIdeal.sheaf π)).map
      (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F))))
    ((tensorLeft (KernelIdeal.sheaf π)).map
        (FreeFlatCover.πApp ((restrictionAlong π).obj F)) ≫
      restrictedComparison π F K c)
    (idealQuotientToKernel_comp_zero π F K c)

/-- The extension of the ideal quotient map into an injective coefficient module. -/
private def liftThroughInjective
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) [Injective K]
    (c : moduleTensor (ideal π) F ⟶ K) :=
  -- The canonical factorization API requires its monomorphism certificate explicitly.
  @Injective.factorThru (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) _
    K _ _ ‹Injective K›
    ((ChangeOfRings.extendScalars (ringSheafMap π)).map (idealQuotientToKernel π F K c) ≫
      (ChangeOfRings.extendRestrictAdjunction (ringSheafMap π)).counit.app K)
    ((ChangeOfRings.extendScalars (ringSheafMap π)).map (idealQuotientIncl π F))
    (idealQuotientIncl_extendScalars_mono π F)

/-- The map from the flat-cover kernel into an injective coefficient module. -/
private def injectiveKernelMap
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) [Injective K]
    (c : moduleTensor (ideal π) F ⟶ K) :=
  cokernel.π (IdealSheaf.action (KernelIdeal.subobject π)
      (kernel (FreeFlatCover.πApp ((restrictionAlong π).obj F)))) ≫
    (ChangeOfRings.extendRestrictAdjunction (ringSheafMap π)).unit.app _ ≫
    (restrictionAlong π).map (liftThroughInjective π F K c)

set_option backward.isDefEq.respectTransparency false in
/-- The injective extension agrees with the prescribed map on the lifted ideal action. -/
private theorem liftedIdealAction_comp_injectiveKernelMap
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) [Injective K]
    (c : moduleTensor (ideal π) F ⟶ K) :
    liftedIdealAction π F ≫ injectiveKernelMap π F K c =
      (tensorLeft (KernelIdeal.sheaf π)).map
        (FreeFlatCover.πApp ((restrictionAlong π).obj F)) ≫ restrictedComparison π F K c := by
  let adj := ChangeOfRings.extendRestrictAdjunction (ringSheafMap π)
  let q := cokernel.π ((tensorLeft (KernelIdeal.sheaf π)).map
    (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F))))
  have hi : q ≫ idealQuotientIncl π F = liftedIdealAction π F ≫
      cokernel.π (IdealSheaf.action (KernelIdeal.subobject π)
        (kernel (FreeFlatCover.πApp ((restrictionAlong π).obj F)))) := by
    exact cokernel.π_desc _ _ _
  have hg : q ≫ idealQuotientToKernel π F K c =
      (tensorLeft (KernelIdeal.sheaf π)).map
        (FreeFlatCover.πApp ((restrictionAlong π).obj F)) ≫ restrictedComparison π F K c := by
    exact cokernel.π_desc _ _ _
  have hf : (ChangeOfRings.extendScalars (ringSheafMap π)).map (idealQuotientIncl π F) ≫
      liftThroughInjective π F K c =
      (ChangeOfRings.extendScalars (ringSheafMap π)).map (idealQuotientToKernel π F K c) ≫
        adj.counit.app K := by
    letI := idealQuotientIncl_extendScalars_mono π F
    exact Injective.comp_factorThru _ _
  calc
    liftedIdealAction π F ≫ injectiveKernelMap π F K c =
        q ≫ idealQuotientIncl π F ≫ adj.unit.app _ ≫
          (restrictionAlong π).map (liftThroughInjective π F K c) := by
      dsimp only [injectiveKernelMap]
      simpa only [adj, cokernel, coequalizer, colimit, Category.assoc] using congrArg
        (fun z ↦ z ≫ adj.unit.app _ ≫
          (restrictionAlong π).map (liftThroughInjective π F K c)) hi.symm
    _ = q ≫ adj.unit.app _ ≫ (restrictionAlong π).map
        ((ChangeOfRings.extendScalars (ringSheafMap π)).map (idealQuotientIncl π F) ≫
          liftThroughInjective π F K c) := by
      rw (config := { transparency := .all })
        [Functor.map_comp, adj.unit_naturality_assoc (idealQuotientIncl π F)]
      rfl
    _ = q ≫ adj.unit.app _ ≫ (restrictionAlong π).map
        ((ChangeOfRings.extendScalars (ringSheafMap π)).map (idealQuotientToKernel π F K c) ≫
          adj.counit.app K) := by rw [hf]
    _ = q ≫ idealQuotientToKernel π F K c := by
      rw (config := { transparency := .all })
        [Functor.map_comp, adj.unit_naturality_assoc (idealQuotientToKernel π F K c),
        adj.right_triangle_components, Category.comp_id]
    _ = _ := hg

/-- The inclusion into the pushout with injective coefficients. -/
private def injectiveEnvelopeIncl
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) [Injective K]
    (c : moduleTensor (ideal π) F ⟶ K) :=
  pushout.inl (injectiveKernelMap π F K c)
    (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F)))

/-- The quotient projection from the pushout with injective coefficients. -/
private def injectiveEnvelopeProj
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) [Injective K]
    (c : moduleTensor (ideal π) F ⟶ K) :
    pushout (injectiveKernelMap π F K c)
        (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F))) ⟶
      (restrictionAlong π).obj F :=
  pushout.desc 0 (FreeFlatCover.πApp ((restrictionAlong π).obj F)) (by simp)

/-- The inclusion and projection of the injective pushout compose to zero. -/
private theorem injectiveEnvelopeSequence_zero
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) [Injective K]
    (c : moduleTensor (ideal π) F ⟶ K) :
    injectiveEnvelopeIncl π F K c ≫ injectiveEnvelopeProj π F K c = 0 := by
  dsimp [injectiveEnvelopeIncl, injectiveEnvelopeProj]
  rw [pushout.inl_desc]

/-- The pushout of the flat-cover kernel sequence with injective coefficients. -/
private def injectiveEnvelopeSequence
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) [Injective K]
    (c : moduleTensor (ideal π) F ⟶ K) :=
  ShortComplex.mk (injectiveEnvelopeIncl π F K c) (injectiveEnvelopeProj π F K c)
    (injectiveEnvelopeSequence_zero π F K c)

/-- The injective pushout sequence is short exact. -/
private theorem injectiveEnvelopeSequence_shortExact
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) [Injective K]
    (c : moduleTensor (ideal π) F ⟶ K) :
    (injectiveEnvelopeSequence π F K c).ShortExact := by
  apply ShortComplex.shortExact_of_isPushout
    (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F)))
    (FreeFlatCover.πApp ((restrictionAlong π).obj F))
    (kernel.condition _)
    (flatCoverKernelSequence_shortExact π F)
    (injectiveKernelMap π F K c)
    (pushout.inr (injectiveKernelMap π F K c)
      (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F))))
    (pushout.inl (injectiveKernelMap π F K c)
      (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F))))
    ((IsPushout.of_isColimit (pushoutIsPushout (injectiveKernelMap π F K c)
      (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F))))).flip)
    (injectiveEnvelopeProj π F K c)
    (by
      dsimp [injectiveEnvelopeProj]
      rw [pushout.inr_desc])
    (injectiveEnvelopeSequence_zero π F K c)

set_option backward.isDefEq.respectTransparency false in
/-- The infinitesimal map of the injective pushout is the prescribed map. -/
private theorem injectiveEnvelopeSequence_infMap
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) [Injective K]
    (c : moduleTensor (ideal π) F ⟶ K) :
    infMap hπ.isSquareZero
      (ofMaps π K (injectiveEnvelopeSequence π F K c).X₂ F
        (injectiveEnvelopeSequence π F K c).f (injectiveEnvelopeSequence π F K c).g
        (injectiveEnvelopeSequence π F K c).zero
        (injectiveEnvelopeSequence_shortExact π F K c)) = c := by
  let E := ofMaps π K (injectiveEnvelopeSequence π F K c).X₂ F
    (injectiveEnvelopeSequence π F K c).f (injectiveEnvelopeSequence π F K c).g
    (injectiveEnvelopeSequence π F K c).zero
    (injectiveEnvelopeSequence_shortExact π F K c)
  let T := tensorLeft (KernelIdeal.sheaf π)
  let j := pushout.inr (injectiveKernelMap π F K c)
    (kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F)))
  have hj : j ≫ E.p = FreeFlatCover.πApp ((restrictionAlong π).obj F) :=
    pushout.inr_desc _ _ _
  have hjT : T.map (FreeFlatCover.πApp ((restrictionAlong π).obj F)) =
      T.map j ≫ T.map E.p :=
    (congrArg (fun f ↦ T.map f) hj).symm.trans (T.map_comp j E.p)
  have hi : injectiveKernelMap π F K c ≫ E.ι =
      kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F)) ≫ j :=
    pushout.condition
  have hdesc : T.map E.p ≫ infMapPushforward E = actionLift E := by
    letI := tensor_p_epi E
    exact (tensorSequence_exact E).g_desc _ _
  have hlift : actionLift E ≫ E.ι = IdealSheaf.action (KernelIdeal.subobject π) E.middle := by
    letI := E.shortExact.mono_f
    exact E.shortExact.exact.lift_f _ _
  have haction : T.map E.p ≫ infMapPushforward E ≫ E.ι =
      IdealSheaf.action (KernelIdeal.subobject π) E.middle := by
    rw [← Category.assoc, hdesc, hlift]
  have hcover : liftedIdealAction π F ≫
      kernel.ι (FreeFlatCover.πApp ((restrictionAlong π).obj F)) =
      IdealSheaf.action (KernelIdeal.subobject π)
        (FreeFlatCover.obj ((restrictionAlong π).obj F)) :=
    kernel.lift_ι _ _ _
  have hPush : infMapPushforward E = restrictedComparison π F K c := by
    letI := E.shortExact.mono_f
    apply (cancel_epi (T.map (FreeFlatCover.πApp ((restrictionAlong π).obj F)))).1
    apply (cancel_mono E.ι).1
    calc
      (T.map (FreeFlatCover.πApp ((restrictionAlong π).obj F)) ≫ infMapPushforward E) ≫ E.ι =
          T.map j ≫ IdealSheaf.action (KernelIdeal.subobject π) E.middle := by
        rw [hjT]
        rw (config := { transparency := .all })
          [Category.assoc, Category.assoc, haction]
      _ = IdealSheaf.action (KernelIdeal.subobject π)
          (FreeFlatCover.obj ((restrictionAlong π).obj F)) ≫ j :=
        IdealSheaf.action_naturality _ j
      _ = (liftedIdealAction π F ≫ injectiveKernelMap π F K c) ≫ E.ι := by
        rw [Category.assoc, hi, ← Category.assoc, hcover]
      _ = _ := by rw [liftedIdealAction_comp_injectiveKernelMap]
  let e := tensorComparison_idealIso hπ.isSquareZero E
  let eI := restrictIdealModuleIso hπ.isSquareZero
  have hR : (restrictionAlong π).map (infMap hπ.isSquareZero E) =
      e.inv ≫ moduleTensorMap eI.hom (𝟙 _) ≫ infMapPushforward E := by
    apply SheafOfModules.hom_ext
    rfl
  have hTensor : moduleTensorMap eI.hom (𝟙 ((restrictionAlong π).obj F)) ≫
      moduleTensorMap eI.inv (𝟙 ((restrictionAlong π).obj F)) = 𝟙 _ := by
    simp [moduleTensorMap]
  have h : (restrictionAlong π).map (infMap hπ.isSquareZero E) =
      (restrictionAlong π).map c := by
    rw [hR, hPush]
    dsimp only [restrictedComparison]
    change e.inv ≫ moduleTensorMap eI.hom (𝟙 ((restrictionAlong π).obj F)) ≫
      moduleTensorMap eI.inv (𝟙 ((restrictionAlong π).obj F)) ≫
        e.hom ≫ (restrictionAlong π).map c = (restrictionAlong π).map c
    rw (config := { transparency := .all })
      [← Category.assoc (moduleTensorMap eI.hom (𝟙 _)), hTensor, Category.id_comp]
    change e.inv ≫ e.hom ≫ (restrictionAlong π).map c = (restrictionAlong π).map c
    simp
  apply SheafOfModules.hom_ext
  apply (PresheafOfModules.restrictScalars (ringSheafMap π).hom).map_injective
  exact congrArg SheafOfModules.Hom.val h

/-- The cokernel sequence of the chosen injective embedding. -/
private def injectiveCokernelSequence
    (K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :=
  ShortComplex.cokernelSequence (HasFunctorialInjectives.ι.app K)

/-- The cokernel sequence of the chosen injective embedding is short exact. -/
private theorem injectiveCokernelSequence_shortExact
    (K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) :
    (injectiveCokernelSequence K).ShortExact := by
  apply ShortComplex.ShortExact.mk'
    (ShortComplex.cokernelSequence_exact (HasFunctorialInjectives.ι.app K))
  exact HasFunctorialInjectives.mono_app K
  infer_instance

/-- The inclusion of the injective cokernel into the quotient pushout. -/
private def envelopePushoutIncl
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :=
  pushout.inl ((restrictionAlong π).map (cokernel.π (HasFunctorialInjectives.ι.app K)))
    (injectiveEnvelopeSequence π F (HasFunctorialInjectives.obj K)
      (c ≫ HasFunctorialInjectives.ι.app K)).f

/-- The quotient projection from the pushout by the injective-cokernel map. -/
private def envelopePushoutProj
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :
    pushout ((restrictionAlong π).map (cokernel.π (HasFunctorialInjectives.ι.app K)))
        (injectiveEnvelopeSequence π F (HasFunctorialInjectives.obj K)
          (c ≫ HasFunctorialInjectives.ι.app K)).f ⟶ (restrictionAlong π).obj F :=
  pushout.desc 0
    (injectiveEnvelopeSequence π F (HasFunctorialInjectives.obj K)
      (c ≫ HasFunctorialInjectives.ι.app K)).g
    (by
      rw [comp_zero]
      exact (injectiveEnvelopeSequence π F (HasFunctorialInjectives.obj K)
        (c ≫ HasFunctorialInjectives.ι.app K)).zero.symm)

/-- The inclusion and projection of the quotient pushout compose to zero. -/
private theorem envelopePushoutSequence_zero
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :
    envelopePushoutIncl π F K c ≫ envelopePushoutProj π F K c = 0 := by
  dsimp [envelopePushoutIncl, envelopePushoutProj]
  rw [pushout.inl_desc]

/-- The injective envelope pushed out along its coefficient cokernel. -/
private def envelopePushoutSequence
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :=
  ShortComplex.mk (envelopePushoutIncl π F K c) (envelopePushoutProj π F K c)
    (envelopePushoutSequence_zero π F K c)

set_option backward.isDefEq.respectTransparency false in
/-- The quotient pushout sequence is short exact. -/
private theorem envelopePushoutSequence_shortExact
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :
    (envelopePushoutSequence π F K c).ShortExact := by
  let S := injectiveEnvelopeSequence π F (HasFunctorialInjectives.obj K)
    (c ≫ HasFunctorialInjectives.ι.app K)
  apply ShortComplex.shortExact_of_isPushout S.f S.g S.zero
    (injectiveEnvelopeSequence_shortExact π F (HasFunctorialInjectives.obj K)
      (c ≫ HasFunctorialInjectives.ι.app K))
    ((restrictionAlong π).map (cokernel.π (HasFunctorialInjectives.ι.app K)))
    (pushout.inr ((restrictionAlong π).map (cokernel.π (HasFunctorialInjectives.ι.app K)))
      S.f)
    (pushout.inl ((restrictionAlong π).map (cokernel.π (HasFunctorialInjectives.ι.app K)))
      S.f)
    ((IsPushout.of_isColimit (pushoutIsPushout
      ((restrictionAlong π).map (cokernel.π (HasFunctorialInjectives.ι.app K))) S.f)).flip)
    (envelopePushoutProj π F K c)
    (by
      dsimp [envelopePushoutProj]
      rw [pushout.inr_desc])
    (envelopePushoutSequence_zero π F K c)

set_option backward.isDefEq.respectTransparency false in
/-- The infinitesimal map of the quotient pushout vanishes. -/
private theorem envelopePushoutSequence_infMap_eq_zero
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :
    infMap hπ.isSquareZero
      (ofMaps π (cokernel (HasFunctorialInjectives.ι.app K))
        (envelopePushoutSequence π F K c).X₂ F
        (envelopePushoutSequence π F K c).f (envelopePushoutSequence π F K c).g
        (envelopePushoutSequence π F K c).zero
        (envelopePushoutSequence_shortExact π F K c)) = 0 := by
  let E := ofMaps π (HasFunctorialInjectives.obj K)
    (injectiveEnvelopeSequence π F (HasFunctorialInjectives.obj K)
      (c ≫ HasFunctorialInjectives.ι.app K)).X₂ F
    (injectiveEnvelopeSequence π F (HasFunctorialInjectives.obj K)
      (c ≫ HasFunctorialInjectives.ι.app K)).f
    (injectiveEnvelopeSequence π F (HasFunctorialInjectives.obj K)
      (c ≫ HasFunctorialInjectives.ι.app K)).g
    (injectiveEnvelopeSequence π F (HasFunctorialInjectives.obj K)
      (c ≫ HasFunctorialInjectives.ι.app K)).zero
    (injectiveEnvelopeSequence_shortExact π F (HasFunctorialInjectives.obj K)
      (c ≫ HasFunctorialInjectives.ι.app K))
  let D := ofMaps π (cokernel (HasFunctorialInjectives.ι.app K))
    (envelopePushoutSequence π F K c).X₂ F
    (envelopePushoutSequence π F K c).f (envelopePushoutSequence π F K c).g
    (envelopePushoutSequence π F K c).zero
    (envelopePushoutSequence_shortExact π F K c)
  let k := cokernel.π (HasFunctorialInjectives.ι.app K)
  let j := pushout.inr ((restrictionAlong π).map k) E.ι
  let T := tensorLeft (KernelIdeal.sheaf π)
  have hi : (restrictionAlong π).map k ≫ D.ι = E.ι ≫ j := pushout.condition
  have hp : j ≫ D.p = E.p := pushout.inr_desc _ _ _
  have hdesc (A : Extension π) : T.map A.p ≫ infMapPushforward A = actionLift A := by
    letI := tensor_p_epi A
    exact (tensorSequence_exact A).g_desc _ _
  have hlift (A : Extension π) : actionLift A ≫ A.ι =
      IdealSheaf.action (KernelIdeal.subobject π) A.middle := by
    letI := A.shortExact.mono_f
    exact A.shortExact.exact.lift_f _ _
  have hPush : infMapPushforward E ≫ (restrictionAlong π).map k = infMapPushforward D := by
    letI : Epi (T.map E.p) := tensor_p_epi E
    letI : Mono D.ι := D.shortExact.mono_f
    apply (cancel_epi (T.map E.p)).1
    apply (cancel_mono D.ι).1
    calc
      (T.map E.p ≫ (infMapPushforward E ≫ (restrictionAlong π).map k)) ≫ D.ι =
          actionLift E ≫ (restrictionAlong π).map k ≫ D.ι := by
        rw [← Category.assoc (T.map E.p), hdesc]
        simp only [Category.assoc]
      _ = IdealSheaf.action (KernelIdeal.subobject π) E.middle ≫ j := by
        rw [hi, ← Category.assoc, hlift]
      _ = T.map j ≫ IdealSheaf.action (KernelIdeal.subobject π) D.middle :=
        (IdealSheaf.action_naturality _ j).symm
      _ = (T.map j ≫ T.map D.p) ≫ infMapPushforward D ≫ D.ι := by
        rw [← hlift D, ← hdesc D]
        simp only [Category.assoc]
      _ = (T.map E.p ≫ infMapPushforward D) ≫ D.ι := by
        rw [← T.map_comp, hp, Category.assoc]
  have hNat : infMap hπ.isSquareZero E ≫ k = infMap hπ.isSquareZero D := by
    have hE : (restrictionAlong π).map (infMap hπ.isSquareZero E) =
        (tensorComparison_idealIso hπ.isSquareZero E).inv ≫
          moduleTensorMap (restrictIdealModuleIso hπ.isSquareZero).hom (𝟙 _) ≫
            infMapPushforward E := by
      apply SheafOfModules.hom_ext
      rfl
    have hD : (restrictionAlong π).map (infMap hπ.isSquareZero D) =
        (tensorComparison_idealIso hπ.isSquareZero D).inv ≫
          moduleTensorMap (restrictIdealModuleIso hπ.isSquareZero).hom (𝟙 _) ≫
            infMapPushforward D := by
      apply SheafOfModules.hom_ext
      rfl
    have h : (restrictionAlong π).map (infMap hπ.isSquareZero E ≫ k) =
        (restrictionAlong π).map (infMap hπ.isSquareZero D) := by
      rw [Functor.map_comp, hE, hD]
      simp only [Category.assoc]
      rw [hPush]
      rfl
    apply SheafOfModules.hom_ext
    apply (PresheafOfModules.restrictScalars (ringSheafMap π).hom).map_injective
    exact congrArg SheafOfModules.Hom.val h
  have hE : infMap hπ.isSquareZero E = c ≫ HasFunctorialInjectives.ι.app K :=
    injectiveEnvelopeSequence_infMap π F (HasFunctorialInjectives.obj K)
      (c ≫ HasFunctorialInjectives.ι.app K)
  change infMap hπ.isSquareZero D = 0
  rw [← hNat, hE, Category.assoc]
  dsimp only [k]
  rw [cokernel.condition, comp_zero]

/-- The inclusion into the descended quotient module. -/
private def descendedIncl
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :=
  (restrictHomEquivOfIsLocallySurjective (ringSheafMap π)
      (cokernel (HasFunctorialInjectives.ι.app K))
      ((ChangeOfRings.extendScalars (ringSheafMap π)).obj
        (envelopePushoutSequence π F K c).X₂)).symm
    ((envelopePushoutSequence π F K c).f ≫
      (ChangeOfRings.extendRestrictAdjunction (ringSheafMap π)).unit.app _)

/-- The projection from the descended quotient module. -/
private def descendedProj
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :=
  (ChangeOfRings.extendScalars (ringSheafMap π)).map
      (envelopePushoutSequence π F K c).g ≫
    (ChangeOfRings.extendRestrictAdjunction (ringSheafMap π)).counit.app F

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion and projection of the descended sequence compose to zero. -/
private theorem descendedSequence_zero
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :
    descendedIncl π F K c ≫ descendedProj π F K c = 0 := by
  let adj := ChangeOfRings.extendRestrictAdjunction (ringSheafMap π)
  have hIncl : (restrictionAlong π).map (descendedIncl π F K c) =
      (envelopePushoutSequence π F K c).f ≫ adj.unit.app _ := by
    apply SheafOfModules.hom_ext
    rfl
  have h : (restrictionAlong π).map
      (descendedIncl π F K c ≫ descendedProj π F K c) = 0 := by
    rw [Functor.map_comp, hIncl]
    dsimp only [descendedProj]
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw (config := { transparency := .all })
      [adj.unit_naturality_assoc (envelopePushoutSequence π F K c).g,
        adj.right_triangle_components, Category.comp_id]
    exact (envelopePushoutSequence π F K c).zero
  apply SheafOfModules.hom_ext
  apply (PresheafOfModules.restrictScalars (ringSheafMap π).hom).map_injective
  exact congrArg SheafOfModules.Hom.val h

/-- The scalar-descended quotient sequence over the target ring sheaf. -/
private def descendedSequence
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :=
  ShortComplex.mk (descendedIncl π F K c) (descendedProj π F K c)
    (descendedSequence_zero π F K c)

/-- The descended quotient sequence is short exact. -/
private theorem descendedSequence_shortExact
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :
    (descendedSequence π F K c).ShortExact := sorry

end ExistenceObstructionConstruction

variable [HasExt.{w} (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)]

/-- The Ext² obstruction obtained by composing the descended quotient extension
with the chosen injective-cokernel extension. -/
def existenceObstruction
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) : Ext F K 2 :=
  (ExistenceObstructionConstruction.descendedSequence_shortExact π F K c).extClass.comp
    (ExistenceObstructionConstruction.injectiveCokernelSequence_shortExact K).extClass (rfl : 1 + 1 = 2)

/-- The existence obstruction vanishes exactly when a short exact sequence with
the prescribed infinitesimal map exists over the source ring sheaf. -/
theorem existenceObstruction_eq_zero_iff
    (F K : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪)
    (c : moduleTensor (ideal π) F ⟶ K) :
    existenceObstruction π F K c = 0 ↔
      ∃ (M : ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪')
        (a : (restrictionAlong π).obj K ⟶ M)
        (b : M ⟶ (restrictionAlong π).obj F) (hab : a ≫ b = 0)
        (hS : (ShortComplex.mk a b hab).ShortExact),
        infMap hπ.isSquareZero (ofMaps π K M F a b hab hS) = c := sorry

end SheafOfModules.RingedSite.FirstOrderThickening.ModuleExtension
