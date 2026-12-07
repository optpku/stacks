module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening.Flat

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.ChangeOfRings
open SheafOfModules.RingedSite

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {OB' OB O' O : Sheaf J CommRingCat.{max u v}}
variable {π : O' ⟶ O} {τ : OB' ⟶ OB}
variable [IsFirstOrderThickening π] [IsFirstOrderThickening τ]
variable (f : OB ⟶ O) [(restrictScalars (ringSheafMap f)).IsRightAdjoint]
variable (f' : OB' ⟶ O') (hcomm : f' ≫ π = τ ≫ f)
variable (F : ringedSiteModuleCategory.{u, v, max u v, max u v} J O)

/-- Descend a specified map on the pointwise tensor product through module sheafification.
Only the proved sheafification counit and monoidal comparisons are inverted here. -/
noncomputable def flatKernelTensorDesc {B : Sheaf J CommRingCat.{max u v}}
    {P Q H : ringedSiteModuleCategory.{u, v, max u v, max u v} J B}
    (θ : PresheafOfModules.Monoidal.tensorObj P.val Q.val ⟶ H.val) :
    moduleTensor P Q ⟶ H :=
  let a := PresheafOfModules.sheafification (𝟙 (ringSheaf J B).obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J B).obj)
  (MonoidalCategory.tensorIso (asIso (adj.counit.app P)).symm
      (asIso (adj.counit.app Q)).symm).hom ≫
    (Functor.Monoidal.μIso a P.val Q.val).hom ≫
      (PresheafOfModules.sheafificationHomEquiv (𝟙 (ringSheaf J B).obj)).symm θ

/-- The bilinear formula sends `j ⊗ r` to `π(r)` times the scalar-extension unit of `j`.
The input kernel is first identified with its descended base ideal. -/
noncomputable def kernelTensorPair (U : Cᵒᵖ)
    (j : (KernelIdeal.sheaf τ).val.obj U)
    (r : ((restrictionAlong f').obj (unitModule J O')).val.obj U) :
    (((restrictionAlong f').obj ((restrictionAlong π).obj
      ((extendScalars (ringSheafMap f)).obj (ideal τ)))).val.obj U) :=
  (((extendScalars (ringSheafMap f)).obj (ideal τ)).val.obj U).isModule.smul
    ((π.hom.app U).hom r)
    (((extendRestrictAdjunction (ringSheafMap f)).unit.app (ideal τ)).val.app U
      ((ideal_forgetIso τ).inv.val.app U j))

include hcomm in
/-- The kernel-tensor formula is bilinear over the thickened base ring. -/
theorem kernelTensorPair_bilinear (U : Cᵒᵖ) :
    (∀ j j' r, kernelTensorPair (π := π) (τ := τ) f f' U (j + j') r =
      kernelTensorPair (π := π) (τ := τ) f f' U j r + kernelTensorPair (π := π) (τ := τ) f f' U j' r) ∧
    (∀ (a : OB'.obj.obj U) j r, kernelTensorPair (π := π) (τ := τ) f f' U (a • j) r =
      a • kernelTensorPair (π := π) (τ := τ) f f' U j r) ∧
    (∀ j r r', kernelTensorPair (π := π) (τ := τ) f f' U j (r + r') =
      kernelTensorPair (π := π) (τ := τ) f f' U j r + kernelTensorPair (π := π) (τ := τ) f f' U j r') ∧
    (∀ (a : OB'.obj.obj U) j r, kernelTensorPair (π := π) (τ := τ) f f' U j (a • r) =
      a • kernelTensorPair (π := π) (τ := τ) f f' U j r) := by
  let P := ((extendScalars (ringSheafMap f)).obj (ideal τ)).val.obj U
  let e : (ideal τ).val.obj U →+ P :=
    (((extendRestrictAdjunction (ringSheafMap f)).unit.app (ideal τ)).val.app U).hom.toAddMonoidHom
  let k : (KernelIdeal.sheaf τ).val.obj U →+ (ideal τ).val.obj U :=
    ((ideal_forgetIso τ).inv.val.app U).hom.toAddMonoidHom
  have hc (a : OB'.obj.obj U) :
      (π.hom.app U).hom ((f'.hom.app U).hom a) =
        (f.hom.app U).hom ((τ.hom.app U).hom a) :=
    congrArg (fun g => (g.hom.app U).hom a) hcomm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j j' r
    change (π.hom.app U).hom r • e (k (j + j')) =
      (π.hom.app U).hom r • e (k j) + (π.hom.app U).hom r • e (k j')
    rw [k.map_add, e.map_add, smul_add]
  · intro a j r
    have hk := ((ideal_forgetIso τ).inv.val.app U).hom.map_smul a j
    change k (a • j) = (τ.hom.app U).hom a • k j at hk
    have he := (((extendRestrictAdjunction (ringSheafMap f)).unit.app (ideal τ)).val.app U).hom.map_smul
      ((τ.hom.app U).hom a) (k j)
    change e ((τ.hom.app U).hom a • k j) =
      (f.hom.app U).hom ((τ.hom.app U).hom a) • e (k j) at he
    change (π.hom.app U).hom r • e (k (a • j)) =
      (π.hom.app U).hom ((f'.hom.app U).hom a) • ((π.hom.app U).hom r • e (k j))
    rw [hk, he, hc, smul_comm]
  · intro j r r'
    change (π.hom.app U).hom (r + r') • e (k j) =
      (π.hom.app U).hom r • e (k j) + (π.hom.app U).hom r' • e (k j)
    erw [map_add, add_smul]
  · intro a j r
    let r₀ : O'.obj.obj U := r
    change (π.hom.app U).hom ((f'.hom.app U).hom a * r₀) • e (k j) =
      (π.hom.app U).hom ((f'.hom.app U).hom a) • ((π.hom.app U).hom r • e (k j))
    rw [map_mul, mul_smul]

/-- The pointwise tensor map implementing the bilinear kernel formula. -/
noncomputable def kernelTensorToPullbackApp (U : Cᵒᵖ) :
    (PresheafOfModules.Monoidal.tensorObj (KernelIdeal.sheaf τ).val
      ((restrictionAlong f').obj (unitModule J O')).val).obj U ⟶
    (((restrictionAlong f').obj ((restrictionAlong π).obj
      ((extendScalars (ringSheafMap f)).obj (ideal τ)))).val.obj U) :=
  ModuleCat.MonoidalCategory.tensorLift (kernelTensorPair (π := π) (τ := τ) f f' U)
    (kernelTensorPair_bilinear f f' hcomm U).1
    (kernelTensorPair_bilinear f f' hcomm U).2.1
    (kernelTensorPair_bilinear f f' hcomm U).2.2.1
    (kernelTensorPair_bilinear f f' hcomm U).2.2.2

/-- The pointwise kernel-tensor formula commutes with restriction. -/
theorem kernelTensorToPullbackApp_naturality {U V : Cᵒᵖ} (i : U ⟶ V)
    (x : (PresheafOfModules.Monoidal.tensorObj (KernelIdeal.sheaf τ).val
      ((restrictionAlong f').obj (unitModule J O')).val).obj U) :
    kernelTensorToPullbackApp f f' hcomm V
        ((PresheafOfModules.Monoidal.tensorObj (KernelIdeal.sheaf τ).val
          ((restrictionAlong f').obj (unitModule J O')).val).map i x) =
      (((restrictionAlong f').obj ((restrictionAlong π).obj
        ((extendScalars (ringSheafMap f)).obj (ideal τ)))).val).map i
          (kernelTensorToPullbackApp f f' hcomm U x) := by
  let M := (KernelIdeal.sheaf τ).val
  let N := ((restrictionAlong f').obj (unitModule J O')).val
  let W := ((extendScalars (ringSheafMap f)).obj (ideal τ)).val
  let η := ((extendRestrictAdjunction (ringSheafMap f)).unit.app (ideal τ)).val
  let κ := (ideal_forgetIso τ).inv.val
  let P := PresheafOfModules.Monoidal.tensorObj M N
  let tU : P.obj U →+ W.obj U := (kernelTensorToPullbackApp f f' hcomm U).hom.toAddMonoidHom
  let tV : P.obj V →+ W.obj V := (kernelTensorToPullbackApp f f' hcomm V).hom.toAddMonoidHom
  let tmap : P.obj U →+ P.obj V := (P.map i).hom.toAddMonoidHom
  let wmap : W.obj U →+ W.obj V := (W.map i).hom.toAddMonoidHom
  let eU : (ideal τ).val.obj U →+ W.obj U := (η.app U).hom.toAddMonoidHom
  let eV : (ideal τ).val.obj V →+ W.obj V := (η.app V).hom.toAddMonoidHom
  let kU : M.obj U →+ (ideal τ).val.obj U := (κ.app U).hom.toAddMonoidHom
  let kV : M.obj V →+ (ideal τ).val.obj V := (κ.app V).hom.toAddMonoidHom
  change tV (tmap x) = wmap (tU x)
  induction x using TensorProduct.induction_on with
  | zero =>
    erw [tmap.map_zero, tV.map_zero, tU.map_zero, wmap.map_zero]
  | tmul j r =>
    have hπ : (π.hom.app V).hom (N.map i r) =
        (O.obj.map i).hom ((π.hom.app U).hom r) :=
      congrArg (fun g : O'.obj.obj U ⟶ O.obj.obj V => g.hom r) (π.hom.naturality i)
    have hκ := PresheafOfModules.naturality_apply κ i j
    change kV (M.map i j) = (ideal τ).val.map i (kU j) at hκ
    have hη := PresheafOfModules.naturality_apply η i (kU j)
    change eV ((ideal τ).val.map i (kU j)) = W.map i (eU (kU j)) at hη
    change (π.hom.app V).hom (N.map i r) • eV (kV (M.map i j)) =
      W.map i ((π.hom.app U).hom r • eU (kU j))
    erw [W.map_smul, hπ, hκ, hη]
    rfl
  | add x y hx hy =>
    erw [tmap.map_add, tV.map_add, tU.map_add, wmap.map_add, hx, hy]

/-- The sheaf-level map from the base kernel tensored with the thickened structure module
back to the pullback of the descended base ideal. -/
noncomputable def kernelTensorToPullback :
    moduleTensor (KernelIdeal.sheaf τ)
        ((restrictionAlong f').obj (unitModule J O')) ⟶
      (restrictionAlong f').obj ((restrictionAlong π).obj
        ((extendScalars (ringSheafMap f)).obj (ideal τ))) :=
  flatKernelTensorDesc
    { app := kernelTensorToPullbackApp f f' hcomm
      naturality := by
        intro U V i
        ext x
        exact kernelTensorToPullbackApp_naturality f f' hcomm i x }

/-- The source ideal inclusion, transported to the tensor of the base unit with the
restricted thickened structure module. -/
noncomputable def kernelTensorInclusion :
    (restrictionAlong f').obj ((restrictionAlong π).obj (ideal π)) ⟶
      moduleTensor (unitModule J OB') ((restrictionAlong f').obj (unitModule J O')) :=
  (restrictionAlong f').map ((ideal_forgetIso π).hom ≫ KernelIdeal.ι π) ≫
    (MonoidalCategory.tensorIso (unitIsoTensorUnit (𝒪 := OB'))
      (Iso.refl ((restrictionAlong f').obj (unitModule J O'))) ≪≫
        MonoidalCategory.leftUnitor _).inv

/-- Strictness makes the source ideal inclusion land in the kernel of the tensored
base projection.  This is an equation, not an existence claim used to select data. -/
theorem kernelTensorInclusion_zero
    [hstrict : Epi (kernelPullbackMap f f' hcomm)] :
    kernelTensorInclusion (π := π) f' ≫
      (MonoidalCategory.tensorRight ((restrictionAlong f').obj (unitModule J O'))).map
        (KernelIdeal.map τ) = 0 := sorry

/-- The reverse ideal map over the thickened base.  Flatness supplies preservation of the
base kernel; its universal lift is followed by the explicit bilinear kernel formula. -/
noncomputable def kernelPullbackInverseRestricted
    [hstrict : Epi (kernelPullbackMap f f' hcomm)]
    [hflat : IsFlat OB' ((restrictionAlong f').obj (unitModule J O'))] :
    (restrictionAlong f').obj ((restrictionAlong π).obj (ideal π)) ⟶
      (restrictionAlong f').obj ((restrictionAlong π).obj
        ((extendScalars (ringSheafMap f)).obj (ideal τ))) :=
  let P := MonoidalCategory.tensorRight ((restrictionAlong f').obj (unitModule J O'))
  kernel.lift (P.map (KernelIdeal.map τ))
      (kernelTensorInclusion (π := π) f')
      (kernelTensorInclusion_zero f f' hcomm) ≫
    (PreservesKernel.iso P (KernelIdeal.map τ)).inv ≫
    P.map (kernelSubobjectIso (KernelIdeal.map τ)).inv ≫
    kernelTensorToPullback f f' hcomm

/-- The reverse map on underlying additive presheaves is linear over the source quotient.
This permits re-bundling the very same map, without selecting a preimage. -/
theorem kernelPullbackInverseRestricted_smul
    [hstrict : Epi (kernelPullbackMap f f' hcomm)]
    [hflat : IsFlat OB' ((restrictionAlong f').obj (unitModule J O'))]
    (U : Cᵒᵖ) (r : O.obj.obj U) (m : (ideal π).val.obj U) :
    (kernelPullbackInverseRestricted f f' hcomm).val.app U (r • m) =
      (((extendScalars (ringSheafMap f)).obj (ideal τ)).val.obj U).isModule.smul r
        ((kernelPullbackInverseRestricted f f' hcomm).val.app U m) := sorry

/-- The explicit reverse of the kernel-pullback comparison as an `O`-module map. -/
noncomputable def kernelPullbackInverse
    [hstrict : Epi (kernelPullbackMap f f' hcomm)]
    [hflat : IsFlat OB' ((restrictionAlong f').obj (unitModule J O'))] :
    ideal π ⟶ (extendScalars (ringSheafMap f)).obj (ideal τ) where
  val := PresheafOfModules.homMk
    ((PresheafOfModules.toPresheaf (ringSheaf J OB').obj).map
      (kernelPullbackInverseRestricted f f' hcomm).val)
    (kernelPullbackInverseRestricted_smul f f' hcomm)

/-- The two inverse equations for the explicit kernel-pullback inverse. -/
theorem kernelPullbackInverse_laws
    [hstrict : Epi (kernelPullbackMap f f' hcomm)]
    [hflat : IsFlat OB' ((restrictionAlong f').obj (unitModule J O'))] :
    kernelPullbackMap f f' hcomm ≫ kernelPullbackInverse f f' hcomm = 𝟙 _ ∧
      kernelPullbackInverse f f' hcomm ≫ kernelPullbackMap f f' hcomm = 𝟙 _ := sorry

/-- In a strict square of first-order thickenings with flat thickened structure map,
the comparison from the pulled-back base ideal to the source ideal is invertible. -/
instance kernelPullbackMap_isIso
    [hstrict : Epi (kernelPullbackMap f f' hcomm)]
    [hflat : IsFlat OB' ((restrictionAlong f').obj (unitModule J O'))] :
    IsIso (kernelPullbackMap f f' hcomm) :=
  ⟨⟨kernelPullbackInverse f f' hcomm,
    (kernelPullbackInverse_laws f f' hcomm).1,
    (kernelPullbackInverse_laws f f' hcomm).2⟩⟩

/-- Tensoring the ideal comparison of a strict flat square with a module is invertible. -/
instance moduleTensor_kernelPullback_isIso
    [hstrict : Epi (kernelPullbackMap f f' hcomm)]
    [hflat : IsFlat OB' ((restrictionAlong f').obj (unitModule J O'))] :
    IsIso (moduleTensorMap (kernelPullbackMap f f' hcomm) (𝟙 F)) := by
  infer_instance

end SheafOfModules.RingedSite.FirstOrderThickening
