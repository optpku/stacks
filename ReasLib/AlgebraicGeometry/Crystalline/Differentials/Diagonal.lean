module

public import ReasLib.AlgebraicGeometry.Crystalline.Diagonal
public import ReasLib.AlgebraicGeometry.Crystalline.Differentials.Affine
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.Kernel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Crystalline
open CrystallineModuleSheaf DividedPowers DividedPowerScheme.RelativeDifferentials
open KaehlerDifferential.DeRham
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

@[expose] public section

universe u

variable {S : Scheme.{u}} {I : S.IdealSheafData}
variable {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
variable {h_compatible :
    ∀ (V : S.affineOpens) (f : Γ(S, V)),
      (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
        (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

namespace AlgebraicGeometry.Scheme.Crystalline.Diagonal

-- Export this private proof dependency for use in exposed data definitions.
set_option backward.privateInPublic true in
/-- The two projections of a self-product cone pull the same opens of `T` back
along the same open of `T(1)`. -/
private theorem preimage_le
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1))
    (U : T.obj.1.thickening.Opens) :
    π0.hom.thickening ⁻¹ᵁ U ≤ π1.hom.thickening ⁻¹ᵁ U := by
  letI : IsOpenImmersion T.obj.1.source.hom := T.property
  letI : IsThickening T1.obj.1.inclusion := T1.obj.1.inclusion_isThickening
  have hs : π0.hom.source.left = π1.hom.source.left := by
    apply (cancel_mono T.obj.1.source.hom).mp
    exact π0.hom.source.w.trans π1.hom.source.w.symm
  have hc : T1.obj.1.inclusion ≫ π0.hom.thickening =
      T1.obj.1.inclusion ≫ π1.hom.thickening := by
    rw [← π0.hom.source_comm, ← π1.hom.source_comm, hs]
  intro x hx
  obtain ⟨y, rfl⟩ := T1.obj.1.inclusion.surjective x
  have he := congrArg (fun f : T1.obj.1.source.left ⟶ T.obj.1.thickening => f y) hc
  change π1.hom.thickening (T1.obj.1.inclusion y) ∈ U
  change π0.hom.thickening (T1.obj.1.inclusion y) ∈ U at hx
  exact (show π0.hom.thickening (T1.obj.1.inclusion y) =
    π1.hom.thickening (T1.obj.1.inclusion y) from he) ▸ hx

-- Export this private proof dependency for use in exposed data definitions.
set_option backward.privateInPublic true in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The difference `π1^*(a) - π0^*(a)` lies in the diagonal kernel ideal. -/
private theorem diff_mem_sectionIdeal
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1))
    {U : (T.obj.1.thickening.Opens)ᵒᵖ}
    (a : T.obj.1.thickening.presheaf.obj U) :
    let V : T1.obj.1.thickening.Opens := π0.hom.thickening ⁻¹ᵁ U.unop
    let a0 := π0.hom.thickening.appLE U.unop V le_rfl a
    let a1 := π1.hom.thickening.appLE U.unop V
      (preimage_le π0 π1 hprod U.unop) a
    a1 - a0 ∈
      KernelIdeal.sectionIdeal
        (RingedSpace.Hom.commRingSheafPushforwardMap
          (ideal π0 π1 hprod).subschemeι.toShHom)
        (op V) := by
  let Δ := (diag π0 π1 hprod).hom.thickening
  letI : IsClosedImmersion Δ := isClosedImmersion π0 π1 hprod
  let V := π0.hom.thickening ⁻¹ᵁ U.unop
  have h0 : Δ ≫ π0.hom.thickening = 𝟙 T.obj.1.thickening :=
    congrArg (fun f : T ⟶ T => f.hom.thickening)
      (hprod.fac (BinaryFan.mk (𝟙 T) (𝟙 T)) ⟨WalkingPair.left⟩)
  have h1 : Δ ≫ π1.hom.thickening = 𝟙 T.obj.1.thickening :=
    congrArg (fun f : T ⟶ T => f.hom.thickening)
      (hprod.fac (BinaryFan.mk (𝟙 T) (𝟙 T)) ⟨WalkingPair.right⟩)
  have hk : KernelIdeal.sectionIdeal
        (RingedSpace.Hom.commRingSheafPushforwardMap
          (ideal π0 π1 hprod).subschemeι.toShHom) (op V) =
      KernelIdeal.sectionIdeal
        (RingedSpace.Hom.commRingSheafPushforwardMap Δ.toShHom) (op V) := by
    have hK := congrArg (fun K => SheafOfModules.RingedSite.IdealSheaf.sections K (op V))
      (Scheme.Hom.ker_toSubobject Δ)
    exact (KernelIdeal.sections_eq_sectionIdeal
      (RingedSpace.Hom.commRingSheafPushforwardMap
        (ideal π0 π1 hprod).subschemeι.toShHom) (op V)).symm.trans
      (hK.trans (KernelIdeal.sections_eq_sectionIdeal
        (RingedSpace.Hom.commRingSheafPushforwardMap Δ.toShHom) (op V)))
  dsimp only
  rw [hk]
  change Δ.app V
      (π1.hom.thickening.appLE U.unop V (preimage_le π0 π1 hprod U.unop) a -
        π0.hom.thickening.appLE U.unop V le_rfl a) = 0
  rw [map_sub, sub_eq_zero]
  have happ : π1.hom.thickening.appLE U.unop V
          (preimage_le π0 π1 hprod U.unop) ≫ Δ.app V =
      π0.hom.thickening.appLE U.unop V le_rfl ≫ Δ.app V := by
    simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, h0, h1]
  exact congrArg (fun f : Γ(T.obj.1.thickening, U.unop) ⟶
    Γ(T.obj.1.thickening, Δ ⁻¹ᵁ V) => f a) happ

-- Export this private proof dependency for use in exposed data definitions.
set_option backward.privateInPublic true in
/-- The original open of `T` is contained in the diagonal pullback of the
corresponding open of `T(1)`. -/
private theorem le_diag_preimage
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1))
    (U : T.obj.1.thickening.Opens) :
    U ≤ (diag π0 π1 hprod).hom.thickening ⁻¹ᵁ
      (π0.hom.thickening ⁻¹ᵁ U) := by
  have h : (diag π0 π1 hprod).hom.thickening ≫ π0.hom.thickening =
      𝟙 T.obj.1.thickening :=
    congrArg (fun f : T ⟶ T => f.hom.thickening)
      (hprod.fac (BinaryFan.mk (𝟙 T) (𝟙 T)) ⟨WalkingPair.left⟩)
  rw [← Scheme.Hom.comp_preimage, h]
  exact le_rfl

-- Private proof lemmas supply only erased laws in this exposed data definition.
set_option backward.privateInPublic true in
/-- The class of `π1^*(a) - π0^*(a)` in the pullback of `𝒦 / 𝒦^[2]`. -/
noncomputable def differenceClass
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1))
    {U : (T.obj.1.thickening.Opens)ᵒᵖ}
    (a : T.obj.1.thickening.presheaf.obj U) :
    ((Scheme.Modules.pullback
        (diag π0 π1 hprod).hom.thickening).obj
      (quotient π0 π1 hprod)).val.obj U :=
  let Δth := (diag π0 π1 hprod).hom.thickening
  let V : T1.obj.1.thickening.Opens := π0.hom.thickening ⁻¹ᵁ U.unop
  let a0 := π0.hom.thickening.appLE U.unop V le_rfl a
  let a1 := π1.hom.thickening.appLE U.unop V
    (preimage_le π0 π1 hprod U.unop) a
  let Kiso := (ideal π0 π1 hprod).toModuleIso
  let Kinv := Kiso.inv
  let Kapp := Kinv.val.app (op V)
  let y :=
    Kapp
      ((KernelIdeal.sectionsIso
          (RingedSpace.Hom.commRingSheafPushforwardMap
            (ideal π0 π1 hprod).subschemeι.toShHom)
          (op V)).inv
        ⟨a1 - a0, (diff_mem_sectionIdeal π0 π1 hprod a)⟩)
  let z :=
    (cokernel.π (secondOrderInclusion π0 π1 hprod)).val.app (op V) y
  let zPush :=
    ((Scheme.Modules.pullbackPushforwardAdjunction Δth).unit.app
        (quotient π0 π1 hprod)).val.app (op V) z
  ((Scheme.Modules.pullback Δth).obj
      (quotient π0 π1 hprod)).val.map
    (homOfLE (le_diag_preimage π0 π1 hprod U.unop)).op zPush

-- Export this private proof dependency for use in exposed data definitions.
set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
/-- Difference classes are additive on sections. -/
private theorem differenceClass_add
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1))
    {U : (T.obj.1.thickening.Opens)ᵒᵖ} (a b : T.obj.1.thickening.presheaf.obj U) :
    differenceClass π0 π1 hprod (a + b) =
      differenceClass π0 π1 hprod a + differenceClass π0 π1 hprod b := by
  let V : T1.obj.1.thickening.Opens := π0.hom.thickening ⁻¹ᵁ U.unop
  let δ (c : T.obj.1.thickening.presheaf.obj U) :
      KernelIdeal.sectionIdeal
        (RingedSpace.Hom.commRingSheafPushforwardMap
          (ideal π0 π1 hprod).subschemeι.toShHom) (op V) :=
    ⟨π1.hom.thickening.appLE U.unop V (preimage_le π0 π1 hprod U.unop) c -
      π0.hom.thickening.appLE U.unop V le_rfl c,
      diff_mem_sectionIdeal π0 π1 hprod c⟩
  have hδ : δ (a + b) = δ a + δ b := by
    apply Subtype.ext
    dsimp only [δ]
    simp only [map_add, Submodule.coe_add]
    abel
  dsimp only [differenceClass]
  rw [show (⟨_, diff_mem_sectionIdeal π0 π1 hprod (a + b)⟩ :
    KernelIdeal.sectionIdeal
      (RingedSpace.Hom.commRingSheafPushforwardMap
        (ideal π0 π1 hprod).subschemeι.toShHom) (op V)) = δ a + δ b from hδ]
  simp +instances only [map_add]
  try rfl

-- Export this private proof dependency for use in exposed data definitions.
set_option backward.privateInPublic true in
/-- Difference classes satisfy the Leibniz rule. -/
private theorem derivation_mul
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1))
    {U : (T.obj.1.thickening.Opens)ᵒᵖ} (a b : T.obj.1.thickening.presheaf.obj U) :
    differenceClass π0 π1 hprod (a * b) =
      a • differenceClass π0 π1 hprod b + b • differenceClass π0 π1 hprod a := sorry

-- Export this private proof dependency for use in exposed data definitions.
set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The inverse kernel-sections comparison commutes with restriction. -/
private theorem kernelSections_inv_map
    {Y Z : Scheme.{u}} (f : Z ⟶ Y)
    {U V : Y.Opensᵒᵖ} (ρ : U ⟶ V)
    (a : KernelIdeal.sectionIdeal
      (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom) U)
    (b : KernelIdeal.sectionIdeal
      (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom) V)
    (h : Y.presheaf.map ρ a.val = b.val) :
    (RingedSpace.Hom.kernelIdealSheaf f.toShHom).val.map ρ
      ((KernelIdeal.sectionsIso _ U).inv a) =
      (KernelIdeal.sectionsIso _ V).inv b := by
  let π := RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom
  apply KernelIdeal.ιApp_injective π V
  have hn := PresheafOfModules.naturality_apply (KernelIdeal.ι π).val ρ
    ((KernelIdeal.sectionsIso π U).inv a)
  have hcU : KernelIdeal.ιApp π U ((KernelIdeal.sectionsIso π U).inv a) = a.val :=
    (KernelIdeal.sectionsIso_hom_coe π U _).symm.trans
      (congrArg Subtype.val (Iso.inv_hom_id_apply (KernelIdeal.sectionsIso π U) a))
  have hcV : KernelIdeal.ιApp π V ((KernelIdeal.sectionsIso π V).inv b) = b.val :=
    (KernelIdeal.sectionsIso_hom_coe π V _).symm.trans
      (congrArg Subtype.val (Iso.inv_hom_id_apply (KernelIdeal.sectionsIso π V) b))
  exact hn.trans ((congrArg (fun x => Y.presheaf.map ρ x) hcU).trans (h.trans hcV.symm))

-- Export this private proof dependency for use in exposed data definitions.
set_option backward.privateInPublic true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Difference classes commute with restriction of sections. -/
private theorem derivation_map
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1))
    {U V : (T.obj.1.thickening.Opens)ᵒᵖ} (ρ : U ⟶ V)
    (a : T.obj.1.thickening.presheaf.obj U) :
    differenceClass π0 π1 hprod (T.obj.1.thickening.presheaf.map ρ a) =
      ((Scheme.Modules.pullback (diag π0 π1 hprod).hom.thickening).obj
        (quotient π0 π1 hprod)).val.map ρ (differenceClass π0 π1 hprod a) := by
  let Δ := (diag π0 π1 hprod).hom.thickening
  let W (U : (T.obj.1.thickening.Opens)ᵒᵖ) := π0.hom.thickening ⁻¹ᵁ U.unop
  let τ : op (W U) ⟶ op (W V) :=
    ((Opens.map π0.hom.thickening.base).map ρ.unop).op
  let δ (U : (T.obj.1.thickening.Opens)ᵒᵖ)
      (a : T.obj.1.thickening.presheaf.obj U) :
      KernelIdeal.sectionIdeal
        (RingedSpace.Hom.commRingSheafPushforwardMap
          (ideal π0 π1 hprod).subschemeι.toShHom) (op (W U)) :=
    ⟨π1.hom.thickening.appLE U.unop (W U) (preimage_le π0 π1 hprod U.unop) a -
      π0.hom.thickening.appLE U.unop (W U) le_rfl a,
      diff_mem_sectionIdeal π0 π1 hprod a⟩
  have hδ : T1.obj.1.thickening.presheaf.map τ (δ U a).val =
      (δ V (T.obj.1.thickening.presheaf.map ρ a)).val := by
    dsimp only [δ]
    rw [map_sub]
    congr 1
    · have h := (Scheme.Hom.appLE_map π1.hom.thickening
          (preimage_le π0 π1 hprod U.unop) τ).trans
        (Scheme.Hom.map_appLE π1.hom.thickening
          (preimage_le π0 π1 hprod V.unop) ρ).symm
      exact congrArg (fun f : Γ(T.obj.1.thickening, U.unop) ⟶
        Γ(T1.obj.1.thickening, W V) => f a) h
    · have h := (Scheme.Hom.appLE_map π0.hom.thickening le_rfl τ).trans
        (Scheme.Hom.map_appLE π0.hom.thickening le_rfl ρ).symm
      exact congrArg (fun f : Γ(T.obj.1.thickening, U.unop) ⟶
        Γ(T1.obj.1.thickening, W V) => f a) h
  have hk := kernelSections_inv_map (ideal π0 π1 hprod).subschemeι τ
    (δ U a) (δ V (T.obj.1.thickening.presheaf.map ρ a)) hδ
  let k := (ideal π0 π1 hprod).toModuleIso.inv ≫
    cokernel.π (secondOrderInclusion π0 π1 hprod) ≫
    (Scheme.Modules.pullbackPushforwardAdjunction Δ).unit.app (quotient π0 π1 hprod)
  let z := (KernelIdeal.sectionsIso
    (RingedSpace.Hom.commRingSheafPushforwardMap
      (ideal π0 π1 hprod).subschemeι.toShHom) (op (W U))).inv (δ U a)
  have hn := PresheafOfModules.naturality_apply k.val τ z
  let M := (Scheme.Modules.pullback Δ).obj (quotient π0 π1 hprod)
  let rU := (homOfLE (le_diag_preimage π0 π1 hprod U.unop)).op
  let rV := (homOfLE (le_diag_preimage π0 π1 hprod V.unop)).op
  have hh := congrArg (fun x => M.val.map rV x) hn
  dsimp only [differenceClass]
  rw [← hk]
  refine hh.trans ?_
  change M.val.map rV
      (M.val.map (((Opens.map Δ.base).map τ.unop).op) (k.val.app (op (W U)) z)) =
    M.val.map ρ (M.val.map rU (k.val.app (op (W U)) z))
  let σ : op (Δ ⁻¹ᵁ W U) ⟶ op (Δ ⁻¹ᵁ W V) :=
    ((Opens.map Δ.base).map τ.unop).op
  let y := k.val.app (op (W U)) z
  calc
    M.val.map rV (M.val.map σ y) = M.val.map (σ ≫ rV) y :=
      (PresheafOfModules.map_comp_apply M.val σ rV y).symm
    _ = M.val.map (rU ≫ ρ) y :=
      PresheafOfModules.congr_map_apply M.val
        (show σ ≫ rV = rU ≫ ρ from Subsingleton.elim _ _) y
    _ = M.val.map ρ (M.val.map rU y) :=
      PresheafOfModules.map_comp_apply M.val rU ρ y

-- Export this private proof dependency for use in exposed data definitions.
set_option backward.privateInPublic true in
/-- Difference classes vanish on sections coming from the base. -/
private theorem derivation_app
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1))
    {U : (T.obj.1.thickening.Opens)ᵒᵖ}
    (a : ((TopCat.Sheaf.pullback CommRingCat.{u}
      T.obj.1.thickeningToBase.toShHom.hom.base).obj S.sheaf).obj.obj U) :
    differenceClass π0 π1 hprod
      ((RingedSpace.Hom.inverseImageStructureSheafHomComm
        T.obj.1.thickeningToBase.toShHom).hom.app U a) = 0 := sorry

-- Private proof lemmas supply only erased laws in this exposed data definition.
set_option backward.privateInPublic true in
/-- The difference of the projections is a relative derivation into the diagonal
pullback of the divided-power conormal module. -/
noncomputable def derivation
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1)) :
    RingedSpace.Hom.derivations T.obj.1.thickeningToBase.toShHom
      ((Scheme.Modules.pullback (diag π0 π1 hprod).hom.thickening).obj
        (quotient π0 π1 hprod)) where
  d {_U} := AddMonoidHom.mk' (fun a ↦ differenceClass π0 π1 hprod a)
    (differenceClass_add π0 π1 hprod)
  d_mul := derivation_mul π0 π1 hprod
  d_map := derivation_map π0 π1 hprod
  d_app := derivation_app π0 π1 hprod

/-- The derivation induced by the conormal quotient satisfies the divided-power relation. -/
theorem relative_isDividedPower
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1)) :
    DividedPowerScheme.RelativeDifferentials.IsDividedPower
      (CrystallineObject.toDividedPowerScheme T.obj.1
        (T.obj.1.ideal.toModule_isQuasicoherent)) S T.obj.1.thickeningToBase
      ((d[T.obj.1.thickeningToBase.toShHom]).postcomp
        (RingedSpace.Hom.differentialDesc T.obj.1.thickeningToBase.toShHom
          (derivation π0 π1 hprod)).val) := sorry

/-- The diagonal conormal quotient represents divided-power-compatible relative derivations. -/
theorem relative_universal
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1)) :
    ∀ (M : T.obj.1.thickening.Modules)
      (D : DividedPowerScheme.RelativeDifferentials.Derivation
        (CrystallineObject.toDividedPowerScheme T.obj.1
          (T.obj.1.ideal.toModule_isQuasicoherent)) S T.obj.1.thickeningToBase M),
      ∃! q : ((Scheme.Modules.pullback (diag π0 π1 hprod).hom.thickening).obj
        (quotient π0 π1 hprod)) ⟶ M,
        (d[T.obj.1.thickeningToBase.toShHom]).postcomp
          (RingedSpace.Hom.differentialDesc T.obj.1.thickeningToBase.toShHom
            (derivation π0 π1 hprod) ≫ q).val = D.toDerivation := sorry

/-- The diagonal conormal module, pulled back along the diagonal, is an explicit
owner of divided-power relative differentials. -/
noncomputable def relativeDifferentials
    {T T1 : smallCrystallineSite S I γ h_compatible X x₀}
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1)) :
    DividedPowerScheme.RelativeDifferentials
      (CrystallineObject.toDividedPowerScheme T.obj.1
        (T.obj.1.ideal.toModule_isQuasicoherent)) S T.obj.1.thickeningToBase :=
  DividedPowerScheme.RelativeDifferentials.of _ _ _
    ((Scheme.Modules.pullback (diag π0 π1 hprod).hom.thickening).obj
        (quotient π0 π1 hprod))
    (RingedSpace.Hom.differentialDesc T.obj.1.thickeningToBase.toShHom
      (derivation π0 π1 hprod))
    (relative_isDividedPower π0 π1 hprod) (relative_universal π0 π1 hprod)

end AlgebraicGeometry.Scheme.Crystalline.Diagonal

open AlgebraicGeometry.Scheme.Crystalline.Diagonal

/-- Crystalline differentials are canonically isomorphic to the diagonal pullback
of the divided-power conormal module. -/
noncomputable def CrystallineDifferentials.diagonalKernel
    (p : ℕ) [Fact (Nat.Prime p)]
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (h_I_quasiCoherent : I.toModule.IsQuasicoherent)
    (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
    (T T1 : smallCrystallineSite S I γ h_compatible X x₀)
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1))
    (Ω_XS : CrystallineDifferentials S I γ h_compatible X x₀) :
    Ω_XS.module.obj T.obj.1 ≅
      (Scheme.Modules.pullback (diag π0 π1 hprod).hom.thickening).obj
        (quotient π0 π1 hprod) :=
  @asIso _ _ _ _
    (Ω_XS.comparison T.obj.1 (T.obj.1.ideal.toModule_isQuasicoherent)
      (relativeDifferentials π0 π1 hprod))
    (CrystallineDifferentials.comparison_isIso p S I γ h_compatible
      h_I_quasiCoherent s X x₀ h_p T (T.obj.1.ideal.toModule_isQuasicoherent)
      Ω_XS (relativeDifferentials π0 π1 hprod))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine crystalline thickening, the diagonal comparison identifies difference
classes with the universal ring-level divided-power differential, compatibly with the
affine description of crystalline differentials. -/
theorem CrystallineDifferentials.diagonalKernel_spec
    (p : ℕ) [Fact (Nat.Prime p)]
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (h_I_quasiCoherent : I.toModule.IsQuasicoherent)
    (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
    (T T1 : smallCrystallineSite S I γ h_compatible X x₀)
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1))
    (Ω_XS : CrystallineDifferentials S I γ h_compatible X x₀)
    [IsAffine T.obj.1.thickening]
    (V : S.affineOpens)
    (hTV : (⊤ : T.obj.1.thickening.Opens) ≤ T.obj.1.thickeningToBase ⁻¹ᵁ V.1) :
    let W : T.obj.1.thickening.affineOpens := ⟨⊤, isAffineOpen_top T.obj.1.thickening⟩
    let iso :=
      CrystallineDifferentials.diagonalKernel p S I γ h_compatible
        h_I_quasiCoherent s X x₀ h_p T T1 π0 π1 hprod Ω_XS
    ∃ eΩ : Γ(Ω_XS.module.obj T.obj.1, ⊤) ≃ₗ[Γ(T.obj.1.thickening, ⊤)]
        dividedPowerDifferential
          (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom (T.obj.1.gamma W),
      (∀ a : Γ(T.obj.1.thickening, ⊤),
          eΩ (((Ω_XS.derivation.component T.obj.1).app (op ⊤)).d a) =
            dividedPowerDifferentialDerivation
              (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom
              (T.obj.1.gamma W) a) ∧
      ∀ a : Γ(T.obj.1.thickening, ⊤),
        eΩ ((iso.inv.app ⊤)
          (differenceClass π0 π1 hprod a)) =
          dividedPowerDifferentialDerivation
            (T.obj.1.thickeningToBase.appLE V.1 W.1 hTV).hom
            (T.obj.1.gamma W) a := by
  obtain ⟨eΩ, heΩ, _⟩ :=
    CrystallineDifferentials.existsUnique_affineSectionsLinearEquiv
      (p := p) (s := s) (h_p := h_p) (h_I_quasiCoherent := h_I_quasiCoherent)
      Ω_XS T V hTV
  refine ⟨eΩ, heΩ, ?_⟩
  intro a
  let iso := CrystallineDifferentials.diagonalKernel p S I γ h_compatible
    h_I_quasiCoherent s X x₀ h_p T T1 π0 π1 hprod Ω_XS
  have h := congrArg
    (fun D : RingedSpace.Hom.derivations T.obj.1.thickeningToBase.toShHom
        (relativeDifferentials π0 π1 hprod).module => D.d a)
    (Ω_XS.comparison_derivation T.obj.1 T.obj.1.ideal.toModule_isQuasicoherent
      (relativeDifferentials π0 π1 hprod))
  have hd : iso.hom.app ⊤ ((Ω_XS.derivation.component T.obj.1).d a) =
      differenceClass π0 π1 hprod a :=
    h.trans (RingedSpace.Hom.differentialDesc_fac_app
      T.obj.1.thickeningToBase.toShHom (AlgebraicGeometry.Scheme.Crystalline.Diagonal.derivation π0 π1 hprod) a)
  change eΩ (iso.inv.app ⊤ (differenceClass π0 π1 hprod a)) = _
  rw [← hd]
  have hi : iso.inv.app ⊤ (iso.hom.app ⊤ ((Ω_XS.derivation.component T.obj.1).d a)) =
      (Ω_XS.derivation.component T.obj.1).d a := by
    exact congrArg (fun f => f ((Ω_XS.derivation.component T.obj.1).d a))
      (congrArg (fun f => f.app ⊤) iso.hom_inv_id)
  rw [hi]
  exact heΩ a

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the diagonal-kernel comparison on the universal crystalline
derivation: `d_{X/S}(a)` maps to the class of `π1^*(a) - π0^*(a)` in
`𝒦 / 𝒦^[2]`. -/
theorem CrystallineDifferentials.diagonalKernel_apply
    (p : ℕ) [Fact (Nat.Prime p)]
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (h_I_quasiCoherent : I.toModule.IsQuasicoherent)
    (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
    (T T1 : smallCrystallineSite S I γ h_compatible X x₀)
    (π0 π1 : T1 ⟶ T) (hprod : IsLimit (BinaryFan.mk π0 π1))
    (Ω_XS : CrystallineDifferentials S I γ h_compatible X x₀)
    (a : Γ(T.obj.1.thickening, ⊤)) :
    ((CrystallineDifferentials.diagonalKernel p S I γ h_compatible
          h_I_quasiCoherent s X x₀ h_p T T1 π0 π1 hprod Ω_XS).hom.app ⊤)
        (((Ω_XS.derivation.component T.obj.1).app (op ⊤)).d a) =
      differenceClass π0 π1 hprod a := by
  have h := congrArg
    (fun D : RingedSpace.Hom.derivations T.obj.1.thickeningToBase.toShHom
        (relativeDifferentials π0 π1 hprod).module => D.d a)
    (Ω_XS.comparison_derivation T.obj.1 T.obj.1.ideal.toModule_isQuasicoherent
      (relativeDifferentials π0 π1 hprod))
  exact h.trans (RingedSpace.Hom.differentialDesc_fac_app
    T.obj.1.thickeningToBase.toShHom (AlgebraicGeometry.Scheme.Crystalline.Diagonal.derivation π0 π1 hprod) a)

