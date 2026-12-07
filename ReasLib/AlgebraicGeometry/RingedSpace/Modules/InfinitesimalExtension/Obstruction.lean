module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import ReasLib.Algebra.Homology.ShortComplex.Pushout
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Abelian.CommSq
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Action.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealMul
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat.Generators
public import ReasLib.AlgebraicGeometry.RingedSpace.Modules.InfinitesimalExtension

/-!
# Obstructions to infinitesimal module extensions

A prescribed ideal-action comparison determines an explicit degree-two Ext class by
composing a descended quotient extension with an injective-presentation extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian (Ext)
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open SheafOfModules.RingedSite.IdealSheaf
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules

variable {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsFirstOrderThickening i]

/-- Pushforward comparison maps correspond bijectively to intrinsic ideal-action maps. -/
noncomputable def infinitesimalComparisonEquiv (F K : X.Modules) :
    (kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) ≃
      (idealModule i ⊗ F ⟶ K) :=
  ((pullbackPushforwardAdjunction i).homEquiv
    (kernelIdealSheaf i ⊗ (i _*).obj F) K).symm.trans
    (Iso.homCongr
      ((Functor.Monoidal.μIso (pullback i) (kernelIdealSheaf i) ((i _*).obj F)).symm ≪≫
        tensorIso (Iso.refl (idealModule i))
          (@asIso _ _ _ _ ((pullbackPushforwardAdjunction i).counit.app F)
            (instIsIso_counit_app (i := i) (F := F))))
      (Iso.refl K))

/-- The comparison-map equivalence acts by restricting along the thickening. -/
theorem infinitesimalComparisonEquiv_apply (F K : X.Modules)
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    infinitesimalComparisonEquiv i F K c = infinitesimalMap_restrict i c := by
  simp only [infinitesimalComparisonEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Adjunction.homEquiv_counit, Iso.trans_inv, Iso.symm_inv, tensorIso_inv,
    Iso.refl_inv, Iso.refl_hom, Category.comp_id, Category.assoc,
    infinitesimalMap_restrict]
  rfl

-- Lean module compatibility: the exposed constructors must be able to use the
-- private sequence data and proof certificates without exporting their names.
set_option backward.privateInPublic true

namespace InfinitesimalExtension

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The canonical local-section cover of the pushforward of a module. -/
private noncomputable def flatCover (F : X.Modules) : X'.Modules :=
  sectionFlatCover ((i _*).obj F)

/-- The canonical covering module is flat. -/
private instance flatCover_isFlat (F : X.Modules) : (flatCover i F).IsFlat :=
  sectionFlatCover_isFlat ((i _*).obj F)

/-- The canonical covering epimorphism onto the pushforward module. -/
private noncomputable def flatCover_π (F : X.Modules) : flatCover i F ⟶ (i _*).obj F :=
  sectionFlatCoverπ ((i _*).obj F)

/-- The canonical covering morphism is an epimorphism. -/
private instance flatCover_π_epi (F : X.Modules) : Epi (flatCover_π i F) :=
  sectionFlatCoverπ_epi ((i _*).obj F)

/-- The kernel sequence of the canonical flat covering epimorphism. -/
private noncomputable def flatCoverKernelExtension (F : X.Modules) : ShortComplex X'.Modules :=
  ShortComplex.kernelSequence (flatCover_π i F)

/-- The kernel sequence of the covering epimorphism is short exact. -/
private theorem flatCoverKernelExtension_shortExact (F : X.Modules) :
    (flatCoverKernelExtension i F).ShortExact := by
  refine { exact := ShortComplex.kernelSequence_exact _, mono_f := ?_, epi_g := ?_ }
  all_goals dsimp [flatCoverKernelExtension]; infer_instance

/-- The kernel ideal acts trivially on itself. Square zero gives sectionwise
annihilation, so scalar descent identifies the ideal with its reduction. -/
private theorem kernelIdeal_action_zero :
    action (kernelIdealSubobject i) (kernelIdealSheaf i) = 0 := by
  let hI : SheafOfModules.IsAnnihilatedByKernel (toRingCatSheafHom i)
      (kernelIdealSheaf i) := by
    intro U r m hr
    have h := (IsFirstOrderThickening.square_zero (i := i)).isAnnihilated
    exact h U (x := m) (a := ⟨r, by
      have hs := SheafOfModules.RingedSite.KernelIdeal.sections_eq_sectionIdeal
        (commRingSheafPushforwardMap i) U
      rw [hs]
      exact hr⟩)
  letI : IsIso ((pullbackPushforwardAdjunction i).unit.app (kernelIdealSheaf i)) :=
    ⟨⟨ScalarDescent.unitInv i _ hI, ScalarDescent.unit_comp_unitInv i _ hI,
      ScalarDescent.unitInv_comp_unit i _ hI⟩⟩
  apply (cancel_mono ((pullbackPushforwardAdjunction i).unit.app (kernelIdealSheaf i))).mp
  rw [zero_comp]
  exact action_comp_π i
    (0 : (i _*).obj ((i ^*).obj (kernelIdealSheaf i)) ⟶ kernelIdealSheaf i)
    ((pullbackPushforwardAdjunction i).unit.app (kernelIdealSheaf i))

/-- Square zero kills the ideal action on `I ⊗ M`. -/
private theorem kernelIdeal_tensor_action_zero (M : X'.Modules) :
    action (kernelIdealSubobject i) (kernelIdealSheaf i ⊗ M) = 0 := by
  change action (kernelIdealSubobject i) ((tensorRight M).obj (kernelIdealSheaf i)) = 0
  apply (cancel_epi (α_ (Subobject.underlying.obj (kernelIdealSubobject i))
    (kernelIdealSheaf i) M).hom).mp
  simpa only [kernelIdeal_action_zero, Functor.map_zero, comp_zero] using
    action_tensorRight (kernelIdealSubobject i) (kernelIdealSheaf i) M

/-- A quotient of a module with zero ideal action still has zero ideal action. -/
private theorem kernelAction_cokernel_zero {A B : X'.Modules} (f : A ⟶ B)
    (hB : action (kernelIdealSubobject i) B = 0) :
    action (kernelIdealSubobject i) (cokernel f) = 0 := by
  apply (cancel_epi ((tensorLeft (kernelIdealSheaf i)).map (cokernel.π f))).mp
  simpa only [hB, zero_comp, comp_zero] using
    action_naturality (kernelIdealSubobject i) (cokernel.π f)

/-- The quotient `M/IM` is annihilated by the ideal. -/
private theorem kernelAction_quotient_zero (M : X'.Modules) :
    action (kernelIdealSubobject i)
      (cokernel (action (kernelIdealSubobject i) M)) = 0 := by
  apply (cancel_epi ((tensorLeft (kernelIdealSheaf i)).map
    (cokernel.π (action (kernelIdealSubobject i) M)))).mp
  simpa only [cokernel.condition, comp_zero] using
    action_naturality (kernelIdealSubobject i)
      (cokernel.π (action (kernelIdealSubobject i) M))

/-- Reduction is invertible on a module with zero ideal action: the image of
`I ⊗ M ⟶ M` is the kernel of the reduction unit, so that kernel vanishes.
Only the canonical image-to-kernel comparison is used. -/
private theorem kernelAction_unit_isIso (M : X'.Modules)
    (hM : action (kernelIdealSubobject i) M = 0) :
    IsIso ((pullbackPushforwardAdjunction i).unit.app M) := by
  have himage : image.ι (action (kernelIdealSubobject i) M) = 0 := by
    apply (cancel_epi (factorThruImage (action (kernelIdealSubobject i) M))).mp
    simpa only [image.fac, comp_zero] using hM
  have hkernel : kernel.ι ((pullbackPushforwardAdjunction i).unit.app M) = 0 := by
    apply (cancel_epi (imageToIdealMul i M)).mp
    simpa only [imageToIdealMul, idealMul, kernel.lift_ι, comp_zero] using himage
  letI : Mono ((pullbackPushforwardAdjunction i).unit.app M) :=
    Abelian.mono_of_kernel_ι_eq_zero _ hkernel
  letI : Epi ((pullbackPushforwardAdjunction i).unit.app M) := instEpi_unit_app i
  exact isIso_of_mono_of_epi _

/-- Zero ideal action implies kernel annihilation. The canonical reduction unit
 identifies the module with a pushforward; this converts the categorical action condition
 to the sectionwise condition needed by the explicit scalar-descent construction. -/
private theorem kernelAction_annihilated (M : X'.Modules)
    (hM : action (kernelIdealSubobject i) M = 0) :
    SheafOfModules.IsAnnihilatedByKernel (toRingCatSheafHom i) M := by
  letI := kernelAction_unit_isIso i M hM
  exact (SheafOfModules.IsAnnihilatedByKernel.iff_of_iso (toRingCatSheafHom i)
    (asIso ((pullbackPushforwardAdjunction i).unit.app M))).mpr
      (SheafOfModules.IsAnnihilatedByKernel.of_pushforward (toRingCatSheafHom i)
        ((i ^*).obj M))

/-- Scalar descent preserves a monomorphism between modules annihilated by the kernel.
No assertion that general module pullback preserves monomorphisms is used. -/
private theorem pullback_mono_of_kernelAction_zero {A B : X'.Modules} (f : A ⟶ B)
    [Mono f] (hA : action (kernelIdealSubobject i) A = 0)
    (hB : action (kernelIdealSubobject i) B = 0) : Mono ((i ^*).map f) := by
  letI := kernelAction_unit_isIso i A hA
  letI := kernelAction_unit_isIso i B hB
  have h := (pullbackPushforwardAdjunction i).unit.naturality f
  have hfac : (i _*).map ((i ^*).map f) =
      inv ((pullbackPushforwardAdjunction i).unit.app A) ≫ f ≫
        (pullbackPushforwardAdjunction i).unit.app B := by
    apply (cancel_epi ((pullbackPushforwardAdjunction i).unit.app A)).mp
    simpa only [IsIso.hom_inv_id_assoc, Functor.id_map, Functor.comp_map] using h.symm
  haveI : Mono ((i _*).map ((i ^*).map f)) := by
    rw [hfac]
    infer_instance
  letI : (i _*).Faithful :=
    (thickeningPushforwardFullyFaithful i (IsThickening.c_locallySurjective (i := i))).faithful
  exact (i _*).mono_of_mono_map inferInstance

/-- Flatness identifies `I ⊗ H'` with its image `IH'` in the cover. -/
private theorem flatCover_action_mono (F : X.Modules) :
    Mono (action (kernelIdealSubobject i) (flatCover i F)) := by
  letI : CategoryTheory.MonoidalCategory.IsFlat (flatCover i F) :=
    SheafOfModules.IsFlat.ringedSite _
  haveI : Mono ((tensorRight (flatCover i F)).map (kernelIdealSubobject i).arrow) :=
    inferInstance
  change Mono (((tensorRight (flatCover i F)).map (kernelIdealSubobject i).arrow) ≫ _)
  infer_instance

/-- The inclusion `IH' ⊆ J`, since the quotient is an `O_X`-module. -/
private noncomputable def idealCoverToKernel (F : X.Modules) :
    kernelIdealSheaf i ⊗ flatCover i F ⟶ kernel (flatCover_π i F) :=
  kernel.lift (flatCover_π i F) (action (kernelIdealSubobject i) (flatCover i F))
    (action_comp_π i (0 : (i _*).obj F ⟶ flatCover i F) (flatCover_π i F))

/-- The lifted inclusion of `IH'` in `J` is monic because its composite into `H'` is monic. -/
private theorem idealCoverToKernel_mono (F : X.Modules) :
    Mono (idealCoverToKernel i F) := by
  letI := flatCover_action_mono i F
  exact mono_of_mono_fac (kernel.lift_ι _ _ _)

/-- The image of `I ⊗ J` in `IH'` is exactly the same `IJ` as in `J`. -/
private theorem idealCoverToKernel_naturality (F : X.Modules) :
    (tensorLeft (kernelIdealSheaf i)).map (kernel.ι (flatCover_π i F)) ≫
        idealCoverToKernel i F =
      action (kernelIdealSubobject i) (kernel (flatCover_π i F)) := by
  apply (cancel_mono (kernel.ι (flatCover_π i F))).mp
  simp only [Category.assoc, idealCoverToKernel, kernel.lift_ι]
  exact action_naturality (kernelIdealSubobject i) (kernel.ι (flatCover_π i F))

/-- The ideal action lifted to the kernel annihilates the tensor of the kernel inclusion
after passage to the ideal quotient. -/
private theorem idealQuotientIncl_zero (F : X.Modules) :
    (tensorLeft (kernelIdealSheaf i)).map (kernel.ι (flatCover_π i F)) ≫
      (kernel.lift (flatCover_π i F) (action (kernelIdealSubobject i) (flatCover i F))
        (action_comp_π i (0 : (i _*).obj F ⟶ flatCover i F) (flatCover_π i F)) ≫
        cokernel.π (action (kernelIdealSubobject i) (kernel (flatCover_π i F)))) = 0 := by
  change ((tensorLeft (kernelIdealSheaf i)).map (kernel.ι (flatCover_π i F)) ≫
    idealCoverToKernel i F) ≫ _ = 0
  rw [idealCoverToKernel_naturality, cokernel.condition]

/-- The comparison from the ideal quotient of the cover to the ideal quotient of its kernel. -/
private noncomputable def idealQuotientIncl (F : X.Modules) :
    cokernel ((tensorLeft (kernelIdealSheaf i)).map (kernel.ι (flatCover_π i F))) ⟶
      cokernel (action (kernelIdealSubobject i) (kernel (flatCover_π i F))) :=
  cokernel.desc
    ((tensorLeft (kernelIdealSheaf i)).map (kernel.ι (flatCover_π i F)))
    (kernel.lift (flatCover_π i F) (action (kernelIdealSubobject i) (flatCover i F))
        (action_comp_π i (0 : (i _*).obj F ⟶ flatCover i F) (flatCover_π i F)) ≫
      cokernel.π (action (kernelIdealSubobject i) (kernel (flatCover_π i F))))
    (idealQuotientIncl_zero i F)

/-- Taking quotients by the same `IJ` gives the inclusion `IH'/IJ ⟶ J/IJ`. -/
private theorem idealQuotientIncl_mono (F : X.Modules) :
    Mono (idealQuotientIncl i F) := by
  letI := idealCoverToKernel_mono i F
  have sq : IsPullback
      ((tensorLeft (kernelIdealSheaf i)).map (kernel.ι (flatCover_π i F)))
      (𝟙 _) (idealCoverToKernel i F)
      (action (kernelIdealSubobject i) (kernel (flatCover_π i F))) :=
    IsPullback.of_vert_isIso_mono ⟨by
      simpa using idealCoverToKernel_naturality i F⟩
  haveI := Abelian.mono_cokernel_map_of_isPullback sq
  have heq : idealQuotientIncl i F = cokernel.map _ _ _ _ sq.w := by
    apply (cancel_epi (cokernel.π _)).mp
    simp only [idealQuotientIncl, cokernel.map, cokernel.π_desc]
    rfl
  rw [heq]
  infer_instance

/-- Pullback of `IH'/IJ ⟶ J/IJ` is monic. Square zero kills `I ⊗ H'`, hence its
quotient; `J/IJ` is killed by definition. Scalar descent therefore identifies this particular
pullback with a monomorphism of modules over the quotient structure sheaf. -/
theorem idealQuotientIncl_pullback_mono (F : X.Modules) :
    Mono ((i ^*).map (idealQuotientIncl i F)) := by
  letI := idealQuotientIncl_mono i F
  exact pullback_mono_of_kernelAction_zero i _
    (kernelAction_cokernel_zero i _ (kernelIdeal_tensor_action_zero i _))
    (kernelAction_quotient_zero i _)

/-- The tensor of the kernel inclusion is annihilated by the prescribed comparison. -/
private theorem idealQuotientToKernel_comp_zero (F K : X.Modules)
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    (tensorLeft (kernelIdealSheaf i)).map (kernel.ι (flatCover_π i F)) ≫
      ((tensorLeft (kernelIdealSheaf i)).map (flatCover_π i F) ≫ c) = 0 := by
  rw [← Category.assoc, ← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp]

/-- The map from the ideal quotient of the cover induced by a comparison map. -/
private noncomputable def idealQuotientToKernel (F K : X.Modules)
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    cokernel ((tensorLeft (kernelIdealSheaf i)).map (kernel.ι (flatCover_π i F))) ⟶
      (i _*).obj K :=
  cokernel.desc
    ((tensorLeft (kernelIdealSheaf i)).map (kernel.ι (flatCover_π i F)))
    ((tensorLeft (kernelIdealSheaf i)).map (flatCover_π i F) ≫ c)
    (idealQuotientToKernel_comp_zero i F K c)

/-- The quotient map recovers the prescribed comparison after tensoring the cover map. -/
private theorem idealQuotientToKernel_spec (F K : X.Modules)
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    cokernel.π ((tensorLeft (kernelIdealSheaf i)).map (kernel.ι (flatCover_π i F))) ≫
        idealQuotientToKernel i F K c =
      (tensorLeft (kernelIdealSheaf i)).map (flatCover_π i F) ≫ c := by
  exact cokernel.π_desc _ _ _

variable (F K : X.Modules)

/-- The kernel map obtained by extending the ideal-quotient map into an injective module. -/
private noncomputable def injectiveKernelMap [Injective K]
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    kernel (flatCover_π i F) ⟶ (i _*).obj K :=
  have := idealQuotientIncl_pullback_mono i F
  let g : _ ⟶ K := (i ^*).map (idealQuotientToKernel i F K c) ≫
    (pullbackPushforwardAdjunction i).counit.app K
  let γ := Injective.factorThru g ((i ^*).map (idealQuotientIncl i F))
  cokernel.π (action (kernelIdealSubobject i) (kernel (flatCover_π i F))) ≫
    (pullbackPushforwardAdjunction i).unit.app
      (cokernel (action (kernelIdealSubobject i) (kernel (flatCover_π i F)))) ≫
      (i _*).map γ

set_option maxHeartbeats 1600000 in
/-- The injective lift extends exactly the prescribed map on `IH'`. -/
private theorem injectiveKernelMap_spec [Injective K]
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    idealCoverToKernel i F ≫ injectiveKernelMap i F K c =
      (tensorLeft (kernelIdealSheaf i)).map (flatCover_π i F) ≫ c := by
  letI := idealQuotientIncl_pullback_mono i F
  let a := pullbackPushforwardAdjunction i
  let qA := cokernel.π ((tensorLeft (kernelIdealSheaf i)).map (kernel.ι (flatCover_π i F)))
  let qB := cokernel.π (action (kernelIdealSubobject i) (kernel (flatCover_π i F)))
  let γ := Injective.factorThru (J := K)
    ((i ^*).map (idealQuotientToKernel i F K c) ≫ a.counit.app K)
    ((i ^*).map (idealQuotientIncl i F))
  have hq : idealCoverToKernel i F ≫ qB = qA ≫ idealQuotientIncl i F := by
    simp only [qA, idealQuotientIncl, cokernel.π_desc]
    rfl
  change idealCoverToKernel i F ≫ qB ≫ a.unit.app _ ≫ (i _*).map γ = _
  rw [← Category.assoc, ← Category.assoc, hq]
  simp only [Category.assoc]
  erw [← a.unit_naturality_assoc (idealQuotientIncl i F)]
  rw [← (i _*).map_comp, Injective.comp_factorThru (J := K)]
  erw [Functor.map_comp, a.unit_naturality_assoc (idealQuotientToKernel i F K c)]
  simp only [Functor.id_map, Functor.comp_map, Category.assoc,
    a.right_triangle_components, Category.comp_id]
  exact idealQuotientToKernel_spec i F K c

/-- The inclusion of the injective module in the pushout of the flat-cover kernel sequence. -/
private noncomputable def injectiveEnvelopeSequence_ι [Injective K]
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :=
  pushout.inl (injectiveKernelMap i F K c) (kernel.ι (flatCover_π i F))

/-- The projection from the injective pushout to the quotient module. -/
private noncomputable def injectiveEnvelopeSequence_π [Injective K]
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    pushout (injectiveKernelMap i F K c) (kernel.ι (flatCover_π i F)) ⟶ (i _*).obj F :=
  pushout.desc 0 (flatCover_π i F) (by simp)

/-- The two maps of the injective pushout sequence compose to zero. -/
private theorem injectiveEnvelopeSequence_zero [Injective K]
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    injectiveEnvelopeSequence_ι i F K c ≫ injectiveEnvelopeSequence_π i F K c = 0 := by
  exact pushout.inl_desc _ _ _

/-- The pushout sequence associated to an injective coefficient module. -/
private noncomputable def injectiveEnvelopeSequence [Injective K]
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) : ShortComplex X'.Modules :=
  ShortComplex.mk (injectiveEnvelopeSequence_ι i F K c)
    (injectiveEnvelopeSequence_π i F K c) (injectiveEnvelopeSequence_zero i F K c)

/-- The injective pushout sequence is short exact. -/
private theorem injectiveEnvelopeSequence_shortExact [Injective K]
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    (injectiveEnvelopeSequence i F K c).ShortExact := by
  exact ShortComplex.shortExact_of_isPushout _ _ _
    (flatCoverKernelExtension_shortExact i F) _ _ _
    (IsPushout.of_hasPushout _ _).flip _ (pushout.inr_desc _ _ _)
    (injectiveEnvelopeSequence_zero i F K c)

/-- The ideal-action comparison of the injective pushout is the prescribed map. -/
private theorem injectiveEnvelopeSequence_infMap [Injective K]
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    infinitesimalMap i (injectiveEnvelopeSequence i F K c).f
      (injectiveEnvelopeSequence i F K c).g (injectiveEnvelopeSequence i F K c).zero
      (injectiveEnvelopeSequence_shortExact i F K c) = c := by
  let h := injectiveEnvelopeSequence_shortExact i F K c
  letI := h.mono_f
  apply (cancel_epi ((tensorLeft (kernelIdealSheaf i)).map (flatCover_π i F))).mp
  apply (cancel_mono (injectiveEnvelopeSequence i F K c).f).mp
  have hj : pushout.inr (injectiveKernelMap i F K c) (kernel.ι (flatCover_π i F)) ≫
      (injectiveEnvelopeSequence i F K c).g = flatCover_π i F := pushout.inr_desc _ _ _
  have haction :
      (tensorLeft (kernelIdealSheaf i)).map (flatCover_π i F) ≫
        infinitesimalMap i (injectiveEnvelopeSequence i F K c).f
          (injectiveEnvelopeSequence i F K c).g (injectiveEnvelopeSequence i F K c).zero
          (injectiveEnvelopeSequence_shortExact i F K c) ≫
            (injectiveEnvelopeSequence i F K c).f =
      action (kernelIdealSubobject i) (flatCover i F) ≫
        pushout.inr (injectiveKernelMap i F K c) (kernel.ι (flatCover_π i F)) := by
    conv_lhs => arg 1; rw [← hj, Functor.map_comp]
    simp only [Category.assoc]
    rw [infinitesimalMap_fac]
    exact action_naturality (kernelIdealSubobject i) _
  simp only [Category.assoc]
  rw [haction]
  rw [← kernel.lift_ι (flatCover_π i F)
    (action (kernelIdealSubobject i) (flatCover i F))
    (action_comp_π i (0 : (i _*).obj F ⟶ flatCover i F) (flatCover_π i F))]
  change (idealCoverToKernel i F ≫ kernel.ι (flatCover_π i F)) ≫ _ = _
  rw [Category.assoc, ← pushout.condition, ← Category.assoc, injectiveKernelMap_spec]
  rfl

/-- An infinitesimal extension with injective coefficient module, constructed by pushing out
the kernel sequence of a flat cover along an injective lift. -/
noncomputable def ofInjective [Injective K]
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    InfinitesimalExtension i F K c :=
  of (injectiveEnvelopeSequence i F K c).X₂ (injectiveEnvelopeSequence i F K c).f
    (injectiveEnvelopeSequence i F K c).g (injectiveEnvelopeSequence i F K c).zero
    (injectiveEnvelopeSequence_shortExact i F K c) (injectiveEnvelopeSequence_infMap i F K c)

/-- The injective construction is short exact and has its prescribed infinitesimal map. -/
theorem ofInjective_spec [Injective K]
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    (ShortComplex.mk (ofInjective i F K c).ι (ofInjective i F K c).π
        (ofInjective i F K c).w).ShortExact ∧
      infinitesimalMap i (ofInjective i F K c).ι (ofInjective i F K c).π
        (ofInjective i F K c).w (ofInjective i F K c).shortExact = c :=
  ⟨(ofInjective i F K c).shortExact, (ofInjective i F K c).infMap_eq⟩

/-- The cokernel sequence of the functorial injective embedding. -/
private noncomputable def injectiveCokernelExtension : ShortComplex X.Modules :=
  ShortComplex.cokernelSequence (HasFunctorialInjectives.ι.app K)

/-- The cokernel sequence of the injective embedding is short exact. -/
private theorem injectiveCokernelExtension_shortExact :
    (injectiveCokernelExtension K).ShortExact := by
  refine { exact := ShortComplex.cokernelSequence_exact _, mono_f := ?_, epi_g := ?_ }
  all_goals dsimp [injectiveCokernelExtension]; infer_instance

/-- The infinitesimal extension obtained after embedding the coefficient in an injective. -/
private noncomputable def injectiveEnvelope
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :=
  ofInjective i F (HasFunctorialInjectives.obj K)
    (c ≫ (i _*).map (HasFunctorialInjectives.ι.app K))

/-- The inclusion of the coefficient quotient in the envelope pushout. -/
private noncomputable def envelopePushoutExtension_ι
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :=
  pushout.inl ((i _*).map (cokernel.π (HasFunctorialInjectives.ι.app K)))
    (injectiveEnvelope i F K c).ι

/-- The quotient projection out of the envelope pushout. -/
private noncomputable def envelopePushoutExtension_π
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    pushout ((i _*).map (cokernel.π (HasFunctorialInjectives.ι.app K)))
      (injectiveEnvelope i F K c).ι ⟶ (i _*).obj F :=
  pushout.desc 0 (injectiveEnvelope i F K c).π (by
    rw [comp_zero, (injectiveEnvelope i F K c).w])

/-- The envelope-pushout inclusion and projection compose to zero. -/
private theorem envelopePushoutExtension_zero
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    envelopePushoutExtension_ι i F K c ≫ envelopePushoutExtension_π i F K c = 0 := by
  exact pushout.inl_desc _ _ _

/-- The envelope pushed out along the injective-presentation quotient. -/
private noncomputable def envelopePushoutExtension
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) : ShortComplex X'.Modules :=
  ShortComplex.mk (envelopePushoutExtension_ι i F K c)
    (envelopePushoutExtension_π i F K c) (envelopePushoutExtension_zero i F K c)

/-- The envelope pushout sequence is short exact. -/
private theorem envelopePushoutExtension_shortExact
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    (envelopePushoutExtension i F K c).ShortExact := by
  exact ShortComplex.shortExact_of_isPushout _ _ _
    (injectiveEnvelope i F K c).shortExact _ _ _
    (IsPushout.of_hasPushout _ _).flip _ (pushout.inr_desc _ _ _)
    (envelopePushoutExtension_zero i F K c)

/-- The ideal-action comparison of the envelope pushout vanishes. -/
private theorem envelopePushoutExtension_infMap_eq_zero
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    infinitesimalMap i (envelopePushoutExtension i F K c).f
      (envelopePushoutExtension i F K c).g (envelopePushoutExtension i F K c).zero
      (envelopePushoutExtension_shortExact i F K c) = 0 := by
  have hnat := infinitesimalMap_naturality i
    (injectiveEnvelope i F K c).ι (injectiveEnvelope i F K c).π
    (injectiveEnvelope i F K c).w (injectiveEnvelope i F K c).shortExact
    (envelopePushoutExtension i F K c).f (envelopePushoutExtension i F K c).g
    (envelopePushoutExtension i F K c).zero (envelopePushoutExtension_shortExact i F K c)
    ((i _*).map (cokernel.π (HasFunctorialInjectives.ι.app K)))
    (pushout.inr _ _) (𝟙 _) (pushout.condition).symm (by simp [envelopePushoutExtension,
      envelopePushoutExtension_π])
  rw [(injectiveEnvelope i F K c).infMap_eq,
    (tensorLeft (kernelIdealSheaf i)).map_id, Category.id_comp] at hnat
  simpa only [Category.assoc, ← Functor.map_comp,
    cokernel.condition, Functor.map_zero, comp_zero] using hnat.symm

/-- The counit-conjugated inclusion in the descended quotient sequence. -/
private noncomputable def quotientObstructionExtension_ι
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :=
  (asIso ((pullbackPushforwardAdjunction i).counit.app
    (cokernel (HasFunctorialInjectives.ι.app K)))).inv ≫
      (i ^*).map (envelopePushoutExtension i F K c).f

/-- The counit-conjugated projection in the descended quotient sequence. -/
private noncomputable def quotientObstructionExtension_π
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :=
  (i ^*).map (envelopePushoutExtension i F K c).g ≫
    (asIso ((pullbackPushforwardAdjunction i).counit.app F)).hom

/-- The descended quotient inclusion and projection compose to zero. -/
private theorem quotientObstructionExtension_zero
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    quotientObstructionExtension_ι i F K c ≫ quotientObstructionExtension_π i F K c = 0 := by
  simp only [quotientObstructionExtension_ι, quotientObstructionExtension_π,
    Category.assoc, ← Functor.map_comp_assoc, ShortComplex.zero,
    Functor.map_zero, zero_comp, comp_zero]

/-- The descended quotient sequence over the original ringed space. -/
private noncomputable def quotientObstructionExtension
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) : ShortComplex X.Modules :=
  ShortComplex.mk (quotientObstructionExtension_ι i F K c)
    (quotientObstructionExtension_π i F K c) (quotientObstructionExtension_zero i F K c)

/-- The descended quotient sequence is short exact, since the envelope pushout has zero
ideal-action comparison. -/
private theorem quotientObstructionExtension_shortExact
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    (quotientObstructionExtension i F K c).ShortExact := by
  let S := envelopePushoutExtension i F K c
  have hpushout : S.ShortExact := envelopePushoutExtension_shortExact i F K c
  have hzero : action (kernelIdealSubobject i) S.X₂ = 0 :=
    action_eq_zero_of_infinitesimalMap_eq_zero i S.f S.g S.zero hpushout
      (envelopePushoutExtension_infMap_eq_zero i F K c)
  have hM := kernelAction_annihilated i S.X₂ hzero
  have hQ := ScalarDescent.pullback_shortExact i S hpushout
    (SheafOfModules.IsAnnihilatedByKernel.of_pushforward (toRingCatSheafHom i)
      (cokernel (HasFunctorialInjectives.ι.app K))) hM
  let e : S.map (i ^*) ≅ quotientObstructionExtension i F K c :=
    ShortComplex.isoMk
      (asIso ((pullbackPushforwardAdjunction i).counit.app
        (cokernel (HasFunctorialInjectives.ι.app K)))) (Iso.refl _)
      (asIso ((pullbackPushforwardAdjunction i).counit.app F))
      (by simp [quotientObstructionExtension, quotientObstructionExtension_ι, S])
      (by simp [quotientObstructionExtension, quotientObstructionExtension_π, S])
  exact ShortComplex.shortExact_of_iso e hQ

/-- The annihilation certificate used to construct the quotient's actual scalar descent. -/
private theorem quotientObstruction_annihilated
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    SheafOfModules.IsAnnihilatedByKernel (toRingCatSheafHom i)
      (envelopePushoutExtension i F K c).X₂ :=
  kernelAction_annihilated i _
    (action_eq_zero_of_infinitesimalMap_eq_zero i _ _ _
      (envelopePushoutExtension_shortExact i F K c)
      (envelopePushoutExtension_infMap_eq_zero i F K c))

/-- The comparison from the unchanged pullback middle term to the module obtained by
 locally lifting and gluing scalars on the annihilated envelope quotient. -/
private noncomputable def quotientObstructionScalarDescentIso
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    (quotientObstructionExtension i F K c).X₂ ≅
      ScalarDescent.descend i (envelopePushoutExtension i F K c).X₂
        (quotientObstruction_annihilated i F K c) :=
  ScalarDescent.pullbackIso i _ (quotientObstruction_annihilated i F K c)

/-- The quotient sequence with the actual scalar-descent module in the middle. Its maps
 are the original counit-conjugated maps transported by the specified comparison. -/
private noncomputable def scalarDescendedQuotientExtension
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) : ShortComplex X.Modules :=
  ShortComplex.mk
    ((quotientObstructionExtension i F K c).f ≫
      (quotientObstructionScalarDescentIso i F K c).hom)
    ((quotientObstructionScalarDescentIso i F K c).inv ≫
      (quotientObstructionExtension i F K c).g)
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc, ShortComplex.zero])

/-- Comparison of actual scalar descent with the original pullback/counit sequence. -/
private noncomputable def quotientObstructionExtension_descentIso
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    quotientObstructionExtension i F K c ≅ scalarDescendedQuotientExtension i F K c :=
  ShortComplex.isoMk (Iso.refl _) (quotientObstructionScalarDescentIso i F K c) (Iso.refl _)
    (by simp [scalarDescendedQuotientExtension])
    (by simp [scalarDescendedQuotientExtension])

/-- The explicitly descended quotient is an extension over the reduced structure sheaf. -/
private theorem scalarDescendedQuotientExtension_shortExact
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    (scalarDescendedQuotientExtension i F K c).ShortExact :=
  ShortComplex.shortExact_of_iso (quotientObstructionExtension_descentIso i F K c)
    (quotientObstructionExtension_shortExact i F K c)

variable [HasExt.{u} X.Modules]

/-- The degree-two obstruction obtained by composing the descended quotient class with
the injective-presentation class. -/
noncomputable def existenceObstruction
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) : Ext F K 2 :=
  (quotientObstructionExtension_shortExact i F K c).extClass.comp
    (injectiveCokernelExtension_shortExact K).extClass (rfl : 1 + 1 = 2)

/-- The existence obstruction is the Yoneda composite of the quotient and presentation classes. -/
theorem existenceObstruction_eq
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    existenceObstruction i F K c =
      (quotientObstructionExtension_shortExact i F K c).extClass.comp
        (injectiveCokernelExtension_shortExact K).extClass (rfl : 1 + 1 = 2) := rfl

/-- Vanishing of the obstruction supplies a section of the descended quotient projection. -/
private theorem exists_section_of_eq_zero
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) :
    ∃ s : F ⟶ (quotientObstructionExtension i F K c).X₂,
      s ≫ (quotientObstructionExtension i F K c).g = 𝟙 F := by
  have hQ := quotientObstructionExtension_shortExact i F K c
  have hK := injectiveCokernelExtension_shortExact K
  letI : Injective (injectiveCokernelExtension K).X₂ := by
    change Injective (HasFunctorialInjectives.obj K)
    infer_instance
  obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₃ F hK hQ.extClass rfl h
  have hz : hQ.extClass = 0 := by
    rw [← he, Ext.eq_zero_of_injective e, Ext.zero_comp]
  obtain ⟨s, hs⟩ := Ext.covariant_sequence_exact₃ F hQ (Ext.mk₀ (𝟙 F)) rfl (by
    simpa only [Ext.mk₀_id_comp] using hz)
  refine ⟨Ext.homEquiv₀ s, ?_⟩
  apply (Ext.mk₀_bijective _ _).injective
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
  exact hs

/-- A section of the descended quotient projection supplied by obstruction vanishing. -/
private noncomputable def vanishingSection
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) :=
  (exists_section_of_eq_zero i F K c h).choose

/-- The chosen vanishing section is a genuine section of the descended quotient. -/
private theorem vanishingSection_spec
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) :
    vanishingSection i F K c h ≫ (quotientObstructionExtension i F K c).g = 𝟙 F :=
  (exists_section_of_eq_zero i F K c h).choose_spec

/-- The envelope map to the quotient by the chosen section. -/
private noncomputable def vanishingMap
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) :=
  pushout.inr ((i _*).map (cokernel.π (HasFunctorialInjectives.ι.app K)))
    (injectiveEnvelope i F K c).ι ≫
      (pullbackPushforwardAdjunction i).unit.app (envelopePushoutExtension i F K c).X₂ ≫
        (i _*).map (cokernel.π (vanishingSection i F K c h))

/-- The original coefficient inclusion is annihilated by the quotient-by-section map. -/
private theorem ofVanishing_lift_condition
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) :
    ((i _*).map (HasFunctorialInjectives.ι.app K) ≫ (injectiveEnvelope i F K c).ι) ≫
      vanishingMap i F K c h = 0 := sorry

/-- The original coefficient inclusion lifted to the kernel of the quotient-by-section map. -/
private noncomputable def vanishingInclusion
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) :=
  kernel.lift (vanishingMap i F K c h)
    ((i _*).map (HasFunctorialInjectives.ι.app K) ≫ (injectiveEnvelope i F K c).ι)
    (ofVanishing_lift_condition i F K c h)

/-- The quotient projection restricted to the kernel of the quotient-by-section map. -/
private noncomputable def vanishingProjection
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) :=
  kernel.ι (vanishingMap i F K c h) ≫ (injectiveEnvelope i F K c).π

/-- The reconstructed kernel inclusion and quotient projection compose to zero. -/
private theorem ofVanishing_zero
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) :
    vanishingInclusion i F K c h ≫ vanishingProjection i F K c h = 0 := sorry

/-- The sequence reconstructed as the kernel of the quotient-by-section map is short exact. -/
private theorem ofVanishing_shortExact
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) :
    (ShortComplex.mk (vanishingInclusion i F K c h) (vanishingProjection i F K c h)
      (ofVanishing_zero i F K c h)).ShortExact := sorry

/-- The reconstructed kernel sequence has the prescribed ideal-action comparison. -/
private theorem ofVanishing_infMap
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) :
    infinitesimalMap i (vanishingInclusion i F K c h) (vanishingProjection i F K c h)
      (ofVanishing_zero i F K c h) (ofVanishing_shortExact i F K c h) = c := sorry

/-- An infinitesimal extension reconstructed from obstruction vanishing as the kernel of
the envelope map to the quotient by a splitting of the descended sequence. -/
noncomputable def ofVanishing
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) : InfinitesimalExtension i F K c :=
  of (kernel (vanishingMap i F K c h)) (vanishingInclusion i F K c h)
    (vanishingProjection i F K c h) (ofVanishing_zero i F K c h)
    (ofVanishing_shortExact i F K c h) (ofVanishing_infMap i F K c h)

/-- The extension reconstructed from vanishing has the prescribed infinitesimal map. -/
theorem ofVanishing_spec
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K)
    (h : existenceObstruction i F K c = 0) :
    infinitesimalMap i (ofVanishing i F K c h).ι (ofVanishing i F K c h).π
      (ofVanishing i F K c h).w (ofVanishing i F K c h).shortExact = c :=
  (ofVanishing i F K c h).infMap_eq

/-- The existence obstruction vanishes for an injective coefficient module. -/
theorem existenceObstruction_eq_zero_of_injective [Injective K]
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    existenceObstruction i F K c = 0 := sorry

/-- The existence obstruction vanishes exactly when an infinitesimal extension with the
prescribed ideal-action comparison exists. -/
theorem existenceObstruction_eq_zero_iff
    (c : kernelIdealSheaf i ⊗ (i _*).obj F ⟶ (i _*).obj K) :
    existenceObstruction i F K c = 0 ↔ Nonempty (InfinitesimalExtension i F K c) := sorry

end InfinitesimalExtension
end AlgebraicGeometry.RingedSpace.Modules
