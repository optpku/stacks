module

public import ReasLib.AlgebraicGeometry.RingedSpace.InverseImage
public import ReasLib.Topology.Sheaves.CommRing.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition

/-! # Pullback of square-zero relative algebra extensions -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.RingedSpace AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Thickening
open SheafOfModules.RingedSite
open TopologicalSpace Opposite
open scoped AlgebraicGeometry DerivedExt RingedSpaceDerivedPullback

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening.Solution

variable {S X Y : RingedSpace.{u}} {f : X ⟶ S}
variable {F : X.Modules} {G : Y.Modules}
variable (g : Y ⟶ X)

/-- The fibre-product sheaf of rings `i⁻¹ 𝒪_{Y'} ×_{𝒪_Y} g⁻¹ 𝒪_X`. -/
def pullbackAlongSheaf (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    TopCat.Sheaf CommRingCat.{u} Y :=
  Limits.pullback (inverseImageStructureSheafHomComm SY.i)
    (inverseImageStructureSheafHomComm g)

/-- The ringed space with underlying space Y and structure sheaf 𝒪'_2. -/
def pullbackAlongSpace (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    RingedSpace.{u} :=
  (pullbackAlongSheaf g SY).toRingedSpace

/-- The structure-sheaf projection `𝒪'_2 ⟶ g⁻¹ 𝒪_X`. -/
def pullbackAlongISharp (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    pullbackAlongSheaf g SY ⟶
      (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).obj X.sheaf :=
  Limits.pullback.snd (inverseImageStructureSheafHomComm SY.i)
    (inverseImageStructureSheafHomComm g)

/-- The first-order thickening `(Y, g⁻¹ 𝒪_X) ⟶ (Y, 𝒪'_2)`. -/
def pullbackAlongI (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    inverseImageSpace g ⟶ pullbackAlongSpace g SY :=
  InducedCategory.homMk
    { base := 𝟙 Y.carrier
      c := (pullbackAlongISharp g SY).hom }

/-- Sections of a sheaf pullback are determined by their two components. -/
private theorem pullbackAlong_sections_ext {A B Q : TopCat.Sheaf CommRingCat.{u} Y}
    (π : A ⟶ Q) (ρ : B ⟶ Q) (U : (Opens Y)ᵒᵖ)
    (x y : (Limits.pullback π ρ).obj.obj U)
    (hfst : (Limits.pullback.fst π ρ).hom.app U x =
      (Limits.pullback.fst π ρ).hom.app U y)
    (hsnd : (Limits.pullback.snd π ρ).hom.app U x =
      (Limits.pullback.snd π ρ).hom.app U y) : x = y := by
  let E := sheafToPresheaf (Opens.grothendieckTopology Y) CommRingCat.{u} ⋙
    (CategoryTheory.evaluation ((Opens Y)ᵒᵖ) CommRingCat.{u}).obj U
  apply Concrete.isLimit_ext _ (isLimitOfPreserves E (limit.isLimit (cospan π ρ))) x y
  rintro (_ | _ | _)
  · have h := congrArg (π.hom.app U) hfst
    have hw := limit.w (cospan π ρ) WalkingCospan.Hom.inl
    have hx := congrArg (fun k => (E.map k) x) hw
    have hy := congrArg (fun k => (E.map k) y) hw
    exact hx.symm.trans (h.trans hy)
  · exact hfst
  · exact hsnd

set_option backward.isDefEq.respectTransparency false in
/-- The thickening `pullbackAlongI` is first-order. -/
private theorem pullbackAlong_i_isFirstOrder
    (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    IsFirstOrderThickening (pullbackAlongI g SY) := by
  let π := inverseImageStructureSheafHomComm SY.i
  let ρ := inverseImageStructureSheafHomComm g
  have hsq : KernelIdeal.IsSquareZero
      (commRingSheafPushforwardMap (pullbackAlongI g SY)) := by
    intro U
    rw [pow_two]
    refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
    intro x hx y hy
    change x * y = 0
    have hmem (z : (pullbackAlongSheaf g SY).obj.obj U)
        (hz : (pullbackAlongISharp g SY).hom.app U z = 0) :
        (Limits.pullback.fst π ρ).hom.app U z ∈ KernelIdeal.sectionIdeal π U := by
      have hp := congrArg (fun k => k.hom.app U z)
        (Limits.pullback.condition (f := π) (g := ρ))
      change π.hom.app U ((Limits.pullback.fst π ρ).hom.app U z) =
        ρ.hom.app U ((pullbackAlongISharp g SY).hom.app U z) at hp
      change π.hom.app U ((Limits.pullback.fst π ρ).hom.app U z) = 0
      exact hp.trans ((congrArg (ρ.hom.app U) hz).trans (map_zero _))
    apply pullbackAlong_sections_ext π ρ U
    · change ((Limits.pullback.fst π ρ).hom.app U).hom (x * y) =
        ((Limits.pullback.fst π ρ).hom.app U).hom 0
      rw [map_mul, map_zero]
      have hm := Ideal.mul_mem_mul (hmem x hx) (hmem y hy)
      rw [← pow_two, @inverseImage_isSquareZero _ _ SY.i SY.i_isFirstOrder U] at hm
      exact hm
    · change ((pullbackAlongISharp g SY).hom.app U).hom (x * y) =
        ((pullbackAlongISharp g SY).hom.app U).hom 0
      rw [map_mul, map_zero]
      change (pullbackAlongISharp g SY).hom.app U x = 0 at hx
      rw [hx, zero_mul]
  refine
    { base_isIso := ?_
      c_locallySurjective := ?_
      kernel_locallyNilpotent := ?_
      square_zero := hsq }
  · change IsIso (𝟙 Y.carrier)
    infer_instance
  · letI : Sheaf.IsLocallySurjective π :=
      @instInverseImage_isLocallySurjective _ _ SY.i SY.i_isFirstOrder.toIsThickening
    constructor
    intro U s
    have hle : CategoryTheory.Presheaf.imageSieve π.hom (ρ.hom.app (op U) s) ≤
        CategoryTheory.Presheaf.imageSieve (pullbackAlongI g SY).hom.c s := by
      intro V j hj
      obtain ⟨a, ha⟩ := hj
      have hn := ConcreteCategory.congr_hom (ρ.hom.naturality j.op) s
      refine ⟨TopCat.Sheaf.CommRing.pullbackSectionMk π ρ (op V) a
        (((TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).obj X.sheaf).obj.map j.op s)
        (ha.trans hn.symm), ?_⟩
      exact TopCat.Sheaf.CommRing.pullbackSectionMk_snd π ρ _ _ _ _
    exact (Opens.grothendieckTopology Y).superset_covering hle
      (CategoryTheory.Presheaf.imageSieve_mem (Opens.grothendieckTopology Y) π.hom (ρ.hom.app (op U) s))
  · intro U s hs x hx
    have hs' : s ∈ KernelIdeal.sectionIdeal
        (commRingSheafPushforwardMap (pullbackAlongI g SY)) (op U) := by
      simpa only [KernelIdeal.sections_eq_sectionIdeal] using hs
    have ht : s ^ 2 = 0 := by
      have hm := Ideal.mul_mem_mul hs' hs'
      rw [← pow_two, hsq (op U)] at hm
      exact (pow_two s).trans hm
    refine ⟨2, ?_⟩
    change (((pullbackAlongSpace g SY).presheaf.germ U x hx).hom s) ^ 2 = 0
    rw [← map_pow, ht, map_zero]

/-- The structure-sheaf projection `𝒪'_2 ⟶ i⁻¹ 𝒪_{Y'}`. -/
def pullbackAlongFst (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    pullbackAlongSheaf g SY ⟶ inverseImageX' SY :=
  Limits.pullback.fst (inverseImageStructureSheafHomComm SY.i)
    (inverseImageStructureSheafHomComm g)

/-- Transport along equality of morphisms preserves the adjoint structure map. -/
private theorem inverseImageStructureMap_congr {T Z : RingedSpace.{u}}
    {a b : T ⟶ Z} (h : a = b) :
    (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (congrArg (fun k : T ⟶ Z => k.hom.base) h)).hom.app Z.sheaf ≫
      inverseImageStructureSheafHomComm b = inverseImageStructureSheafHomComm a := by
  subst b
  simp [TopCat.Sheaf.pullbackCongr]

set_option backward.isDefEq.respectTransparency false in
/-- The two structure maps into the fibre product have equal reductions. -/
private theorem pullbackAlongSSharp_condition (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    structureMap SY ≫ inverseImageStructureSheafHomComm SY.i =
      ((Hom.StructureSheaf.compIso g f).inv ≫
        (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).map
          (inverseImageStructureSheafHomComm f)) ≫ inverseImageStructureSheafHomComm g := by
  have hcomp (a : Y ⟶ SY.space) (b : SY.space ⟶ S) :
      (Hom.StructureSheaf.compIso a b).inv ≫
        (TopCat.Sheaf.pullback CommRingCat.{u} a.hom.base).map
          (inverseImageStructureSheafHomComm b) ≫ inverseImageStructureSheafHomComm a =
        inverseImageStructureSheafHomComm (a ≫ b) := by
    rw [show (TopCat.Sheaf.pullback CommRingCat.{u} a.hom.base).map
        (inverseImageStructureSheafHomComm b) ≫ inverseImageStructureSheafHomComm a =
      Hom.StructureSheaf.compositeMap a b from rfl,
      Hom.StructureSheaf.compositeMap_eq, Iso.inv_hom_id_assoc]
  have hright : ((Hom.StructureSheaf.compIso g f).inv ≫
      (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).map
        (inverseImageStructureSheafHomComm f)) ≫ inverseImageStructureSheafHomComm g =
      inverseImageStructureSheafHomComm (g ≫ f) := by
    rw [Category.assoc, show (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).map
        (inverseImageStructureSheafHomComm f) ≫ inverseImageStructureSheafHomComm g =
      Hom.StructureSheaf.compositeMap g f from rfl,
      Hom.StructureSheaf.compositeMap_eq, Iso.inv_hom_id_assoc]
  rw [hright]
  unfold structureMap inverseImageS'ToX'
  simp only [Category.assoc]
  rw [hcomp]
  have ht := inverseImageStructureMap_congr SY.commutes.symm
  have he : (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (congrArg (fun k : Y ⟶ S => k.hom.base) SY.commutes)).inv.app S.sheaf ≫
      inverseImageStructureSheafHomComm (SY.i ≫ SY.f') =
      inverseImageStructureSheafHomComm ((g ≫ f) ≫ 𝟙 S) := by
    simpa [TopCat.Sheaf.pullbackCongr] using ht
  rw [show (inverseImageS'IsoComposite SY).inv =
      (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
        (congrArg (fun k : Y ⟶ S => k.hom.base) SY.commutes)).inv.app S.sheaf from rfl,
    he]
  exact inverseImageStructureMap_congr (Category.comp_id (g ≫ f)).symm

/-- The structure map `(g ≫ f)⁻¹ 𝒪_S ⟶ 𝒪'_2` induced by the two maps to
`i⁻¹ 𝒪_{Y'}` and `g⁻¹ 𝒪_X`. -/
@[no_expose] def pullbackAlongSSharp (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    (TopCat.Sheaf.pullback CommRingCat.{u} (g ≫ f).hom.base).obj S.sheaf ⟶
      pullbackAlongSheaf g SY :=
  Limits.pullback.lift (structureMap SY)
    ((Hom.StructureSheaf.compIso g f).inv ≫
      (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).map
        (inverseImageStructureSheafHomComm f))
    (pullbackAlongSSharp_condition g SY)

/-- The morphism of ringed spaces `(Y, 𝒪'_2) ⟶ S`. -/
def pullbackAlongF' (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    pullbackAlongSpace g SY ⟶ S :=
  InducedCategory.homMk
    { base := (g ≫ f).hom.base
      c :=
        ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
            (g ≫ f).hom.base).homEquiv S.sheaf (pullbackAlongSheaf g SY)
          (pullbackAlongSSharp g SY)).hom }

/-- The first component of a kernel section reduces to zero. -/
private theorem pullbackAlongKernelToPushforward_mem (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (x : (Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.obj U) :
    (pullbackAlongFst g SY).hom.app U
      (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) U x) ∈ KernelIdeal.sectionIdeal (inverseImageStructureSheafHomComm SY.i) U := by
  let a := KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) U x
  have hx : (pullbackAlongISharp g SY).hom.app U a = 0 :=
    KernelIdeal.ιApp_mem_sectionIdeal
      (commRingSheafPushforwardMap (pullbackAlongI g SY)) U x
  have hp := congrArg (fun k => k.hom.app U a)
    (Limits.pullback.condition (f := inverseImageStructureSheafHomComm SY.i)
      (g := inverseImageStructureSheafHomComm g))
  change (inverseImageStructureSheafHomComm SY.i).hom.app U
      ((pullbackAlongFst g SY).hom.app U a) =
    (inverseImageStructureSheafHomComm g).hom.app U
      ((pullbackAlongISharp g SY).hom.app U a) at hp
  change (inverseImageStructureSheafHomComm SY.i).hom.app U
    ((pullbackAlongFst g SY).hom.app U a) = 0
  exact hp.trans ((congrArg ((inverseImageStructureSheafHomComm g).hom.app U) hx).trans
    (map_zero _))

/-- The first component of a fibre-product kernel section, identified with the coefficient. -/
@[expose] private def pullbackAlongKernelToPushforwardApp (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (x : (Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.obj U) :
    G.val.obj U :=
  (SY.kernelIso.hom).val.app U
                  ((@targetModuleToIdealModule _ _ SY.i SY.i_isFirstOrder).val.app U
                    (((@inverseImage_isSquareZero _ _ SY.i SY.i_isFirstOrder).targetModuleForgetIso
                          (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
            (inverseImageStructureSheafHomComm SY.i) inferInstance
            (@instInverseImage_isLocallySurjective _ _ SY.i SY.i_isFirstOrder.toIsThickening))).inv.hom.app U
                      ((KernelIdeal.sectionsIso
                            (inverseImageStructureSheafHomComm SY.i) U).inv
                        ⟨(pullbackAlongFst g SY).hom.app U
                            (KernelIdeal.ιApp
                              (commRingSheafPushforwardMap (pullbackAlongI g SY)) U x),
                          pullbackAlongKernelToPushforward_mem g SY U x⟩)))

/-- The section map preserves addition. -/
private theorem pullbackAlongKernelToPushforward_map_add (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (x y : (Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.obj U) :
    pullbackAlongKernelToPushforwardApp g SY U (x + y) = pullbackAlongKernelToPushforwardApp g SY U x + pullbackAlongKernelToPushforwardApp g SY U y := by
  have h :
      (⟨(pullbackAlongFst g SY).hom.app U
          (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) U (x + y)),
        pullbackAlongKernelToPushforward_mem g SY U (x + y)⟩ :
        KernelIdeal.sectionIdeal (inverseImageStructureSheafHomComm SY.i) U) =
      ⟨(pullbackAlongFst g SY).hom.app U
          (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) U x),
        pullbackAlongKernelToPushforward_mem g SY U x⟩ +
      ⟨(pullbackAlongFst g SY).hom.app U
          (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) U y),
        pullbackAlongKernelToPushforward_mem g SY U y⟩ := by
    apply Subtype.ext
    simp only [KernelIdeal.ιApp, map_add]
    exact map_add ((pullbackAlongFst g SY).hom.app U).hom _ _
  let e := (@inverseImage_isSquareZero _ _ SY.i SY.i_isFirstOrder).targetModuleForgetIso
    (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
      (inverseImageStructureSheafHomComm SY.i) inferInstance
      (@instInverseImage_isLocallySurjective _ _ SY.i SY.i_isFirstOrder.toIsThickening))
  let L : KernelIdeal.sectionIdeal (inverseImageStructureSheafHomComm SY.i) U →+
      G.val.obj U :=
    (SY.kernelIso.hom.val.app U).hom.toAddMonoidHom.comp
      (((@targetModuleToIdealModule _ _ SY.i SY.i_isFirstOrder).val.app U).hom.toAddMonoidHom.comp
        ((e.inv.hom.app U).hom.comp
          (KernelIdeal.sectionsIso (inverseImageStructureSheafHomComm SY.i) U).inv.hom.toAddMonoidHom))
  exact (congrArg L h).trans (map_add L _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Taking the inverse section comparison recovers the specified kernel section. -/
private theorem kernelSections_inv_ιApp {A Q : TopCat.Sheaf CommRingCat.{u} Y}
    (π : A ⟶ Q) (U : (Opens Y)ᵒᵖ) (x : KernelIdeal.sectionIdeal π U) :
    KernelIdeal.ιApp π U ((KernelIdeal.sectionsIso π U).inv x) = x.1 := by
  have hi := Iso.inv_hom_id_apply (KernelIdeal.sectionsIso π U) x
  have hc := KernelIdeal.sectionsIso_hom_coe π U ((KernelIdeal.sectionsIso π U).inv x)
  exact hc.symm.trans (congrArg Subtype.val hi)

/-- Kernel inclusions commute with restrictions on sections. -/
private theorem kernelιApp_naturality {A Q : TopCat.Sheaf CommRingCat.{u} Y}
    (π : A ⟶ Q) {U V : (Opens Y)ᵒᵖ} (ρ : U ⟶ V)
    (x : (KernelIdeal.sheaf π).val.obj U) :
    KernelIdeal.ιApp π V ((KernelIdeal.sheaf π).val.map ρ x) =
      A.obj.map ρ (KernelIdeal.ιApp π U x) :=
  PresheafOfModules.naturality_apply (KernelIdeal.ι π).val ρ x

/-- Kernel inclusions preserve scalar multiplication on sections. -/
private theorem kernelιApp_smul {A Q : TopCat.Sheaf CommRingCat.{u} Y}
    (π : A ⟶ Q) (U : (Opens Y)ᵒᵖ) (r : A.obj.obj U)
    (x : (KernelIdeal.sheaf π).val.obj U) :
    KernelIdeal.ιApp π U (r • x) = r * KernelIdeal.ιApp π U x :=
  ((KernelIdeal.ι π).val.app U).hom.map_smul r x

set_option backward.isDefEq.respectTransparency false in
/-- The additive section maps commute with restrictions. -/
private theorem pullbackAlongKernelToPushforward_naturality (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    {U V : (Opens Y)ᵒᵖ} (ρ : U ⟶ V) :
    (Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.presheaf.map ρ ≫
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (pullbackAlongKernelToPushforwardApp g SY V)
        (pullbackAlongKernelToPushforward_map_add g SY V)) =
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (pullbackAlongKernelToPushforwardApp g SY U)
        (pullbackAlongKernelToPushforward_map_add g SY U)) ≫
        (((pullbackAlongI g SY) _*).obj (restrictToInverseImage g G)).val.presheaf.map ρ := by
  let π := inverseImageStructureSheafHomComm SY.i
  let e := (@inverseImage_isSquareZero _ _ SY.i SY.i_isFirstOrder).targetModuleForgetIso
    (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _ π inferInstance
      (@instInverseImage_isLocallySurjective _ _ SY.i SY.i_isFirstOrder.toIsThickening))
  let L := @targetModuleToIdealModule _ _ SY.i SY.i_isFirstOrder ≫ SY.kernelIso.hom
  let T := e.inv ≫ (SheafOfModules.toSheaf Y.ringCatSheaf).map L
  let k (W : (Opens Y)ᵒᵖ) (x : (Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.obj W) :=
    (KernelIdeal.sectionsIso π W).inv
      ⟨(pullbackAlongFst g SY).hom.app W
        (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) W x),
        pullbackAlongKernelToPushforward_mem g SY W x⟩
  ext x
  have hk : k V ((Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.map ρ x) =
      (KernelIdeal.sheaf π).val.map ρ (k U x) := by
    apply KernelIdeal.ιApp_injective π V
    dsimp only [k]
    rw [kernelSections_inv_ιApp]
    rw [kernelιApp_naturality π]
    rw [kernelSections_inv_ιApp]
    change (pullbackAlongFst g SY).hom.app V
        (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) V
          ((Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.map ρ x)) =
      (inverseImageX' SY).obj.map ρ ((pullbackAlongFst g SY).hom.app U
        (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) U x))
    exact (congrArg ((pullbackAlongFst g SY).hom.app V)
      (kernelιApp_naturality (commRingSheafPushforwardMap (pullbackAlongI g SY)) ρ x)).trans
        (ConcreteCategory.congr_hom ((pullbackAlongFst g SY).hom.naturality ρ)
          (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) U x))
  change T.hom.app V (k V ((Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.map ρ x)) =
    G.val.map ρ (T.hom.app U (k U x))
  rw [hk]
  exact ConcreteCategory.congr_hom (T.hom.naturality ρ) (k U x)

set_option backward.isDefEq.respectTransparency false in
/-- The section map respects the structure-sheaf scalar action. -/
private theorem pullbackAlongKernelToPushforward_map_smul (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (r : (pullbackAlongSpace g SY).ringCatSheaf.obj.obj U)
    (x : (Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.obj U) :
    pullbackAlongKernelToPushforwardApp g SY U (r • x) = (ModuleCat.smul
      ((((pullbackAlongI g SY) _*).obj (restrictToInverseImage g G)).val.obj U) r).hom
        (pullbackAlongKernelToPushforwardApp g SY U x) := by
  let π := inverseImageStructureSheafHomComm SY.i
  let hπ := @inverseImage_isSquareZero _ _ SY.i SY.i_isFirstOrder
  let hq := @KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _ π inferInstance
    (@instInverseImage_isLocallySurjective _ _ SY.i SY.i_isFirstOrder.toIsThickening)
  let e := hπ.targetModuleForgetIso hq
  let L := @targetModuleToIdealModule _ _ SY.i SY.i_isFirstOrder ≫ SY.kernelIso.hom
  let q : ((TopCat.Sheaf.pullback CommRingCat.{u} SY.i.hom.base).obj
      SY.space.sheaf).obj.obj U := (pullbackAlongFst g SY).hom.app U r
  let k (z : (Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.obj U) :=
    (KernelIdeal.sectionsIso π U).inv
      ⟨(pullbackAlongFst g SY).hom.app U
        (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) U z),
        pullbackAlongKernelToPushforward_mem g SY U z⟩
  have hk : k (r • x) = q • k x := by
    apply KernelIdeal.ιApp_injective π U
    dsimp only [k]
    rw [kernelSections_inv_ιApp]
    change _ = (KernelIdeal.ι π).val.app U (q •
      (KernelIdeal.sectionsIso π U).inv _)
    rw [((KernelIdeal.ι π).val.app U).hom.map_smul]
    change _ = q * KernelIdeal.ιApp π U ((KernelIdeal.sectionsIso π U).inv _)
    rw [kernelSections_inv_ιApp]
    exact (congrArg ((pullbackAlongFst g SY).hom.app U)
      (kernelιApp_smul (commRingSheafPushforwardMap (pullbackAlongI g SY)) U r x)).trans
        (map_mul ((pullbackAlongFst g SY).hom.app U).hom _ _)
  have he := KernelIdeal.IsSquareZero.targetModuleRestrictInv_smul hπ hq U q (k x)
  have hp := congrArg (fun k => k.hom.app U r)
    (Limits.pullback.condition (f := π) (g := inverseImageStructureSheafHomComm g))
  change L.val.app U (e.inv.hom.app U (k (r • x))) =
    (inverseImageStructureSheafHomComm g).hom.app U
      ((pullbackAlongISharp g SY).hom.app U r) •
        L.val.app U (e.inv.hom.app U (k x))
  erw [hk, he]
  exact ((L.val.app U).hom.map_smul (π.hom.app U q)
    (e.inv.hom.app U (k x))).trans
      (congrArg (fun a : Y.ringCatSheaf.obj.obj U =>
        a • L.val.app U (e.inv.hom.app U (k x))) hp)

/-- The `𝒪'_2`-module map `Ker((pullbackAlongI)^♯) ⟶ (pullbackAlongI)_* G` reading the
first fibre-product component through `SY.kernelIso`. -/
@[no_expose] def pullbackAlongKernelToPushforward
    (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    Hom.kernelIdealSheaf (pullbackAlongI g SY) ⟶
      ((pullbackAlongI g SY) _*).obj (restrictToInverseImage g G) := by
  exact {
    val := PresheafOfModules.homMk
      { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
          (pullbackAlongKernelToPushforwardApp g SY U)
          (pullbackAlongKernelToPushforward_map_add g SY U))
        naturality {_ _} ρ := pullbackAlongKernelToPushforward_naturality g SY ρ }
      (pullbackAlongKernelToPushforward_map_smul g SY) }

/-- Inclusion of a coefficient of `G` into `i⁻¹ 𝒪_{Y'}`. -/
@[expose] private def pullbackAlongKernelιApp
    (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (n : G.val.obj U) :
    (inverseImageX' SY).obj.obj U :=
  KernelIdeal.ιApp (inverseImageStructureSheafHomComm SY.i) U
    (((@inverseImage_isSquareZero _ _ SY.i SY.i_isFirstOrder).targetModuleForgetIso
          (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
            (inverseImageStructureSheafHomComm SY.i) inferInstance
            (@instInverseImage_isLocallySurjective _ _ SY.i SY.i_isFirstOrder.toIsThickening))).hom.hom.app U
      ((@idealModuleToTargetModule _ _ SY.i SY.i_isFirstOrder).val.app U ((SY.kernelIso.inv).val.app U n)))

/-- The coefficient section and zero section have the same reduction. -/
private theorem pullbackAlongPushforwardToKernel_condition (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (n : G.val.obj U) :
    (inverseImageStructureSheafHomComm SY.i).hom.app U
      (pullbackAlongKernelιApp g SY U n) =
      (inverseImageStructureSheafHomComm g).hom.app U 0 := by
  exact (KernelIdeal.ιApp_mem_sectionIdeal
    (inverseImageStructureSheafHomComm SY.i) U _).trans (map_zero _).symm

/-- The paired coefficient section lies in the kernel of the second projection. -/
private theorem pullbackAlongPushforwardToKernel_mem (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (n : G.val.obj U) :
    TopCat.Sheaf.CommRing.pullbackSectionMk (inverseImageStructureSheafHomComm SY.i)
      (inverseImageStructureSheafHomComm g) U (pullbackAlongKernelιApp g SY U n) 0
      (pullbackAlongPushforwardToKernel_condition g SY U n) ∈
      KernelIdeal.sectionIdeal (commRingSheafPushforwardMap (pullbackAlongI g SY)) U := by
  change (pullbackAlongISharp g SY).hom.app U
    (TopCat.Sheaf.CommRing.pullbackSectionMk _ _ U _ 0 _) = 0
  exact TopCat.Sheaf.CommRing.pullbackSectionMk_snd _ _ U _ 0 _

/-- The coefficient section inserted into the kernel by the pair `(ι n, 0)`. -/
@[expose] private def pullbackAlongPushforwardToKernelApp (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (n : G.val.obj U) :
    (Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.obj U :=
  (KernelIdeal.sectionsIso
      (commRingSheafPushforwardMap (pullbackAlongI g SY)) U).inv
    ⟨TopCat.Sheaf.CommRing.pullbackSectionMk (inverseImageStructureSheafHomComm SY.i)
      (inverseImageStructureSheafHomComm g) U (pullbackAlongKernelιApp g SY U n) 0
      (pullbackAlongPushforwardToKernel_condition g SY U n), pullbackAlongPushforwardToKernel_mem g SY U n⟩

set_option backward.isDefEq.respectTransparency false in
/-- Reading a coefficient inserted as `(ι n, 0)` recovers the coefficient. -/
private theorem pullbackAlong_read_insert
    (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (n : G.val.obj U) :
    pullbackAlongKernelToPushforwardApp g SY U
      (pullbackAlongPushforwardToKernelApp g SY U n) = n := by
  let π := inverseImageStructureSheafHomComm SY.i
  let e := (@inverseImage_isSquareZero _ _ SY.i SY.i_isFirstOrder).targetModuleForgetIso
    (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _ π inferInstance
      (@instInverseImage_isLocallySurjective _ _ SY.i SY.i_isFirstOrder.toIsThickening))
  let m := (@idealModuleToTargetModule _ _ SY.i SY.i_isFirstOrder).val.app U
    (SY.kernelIso.inv.val.app U n)
  let k (z : (Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.obj U) :=
    (KernelIdeal.sectionsIso π U).inv
      ⟨(pullbackAlongFst g SY).hom.app U
        (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) U z),
        pullbackAlongKernelToPushforward_mem g SY U z⟩
  have hk : k (pullbackAlongPushforwardToKernelApp g SY U n) = e.hom.hom.app U m := by
    apply KernelIdeal.ιApp_injective π U
    dsimp only [k]
    rw [kernelSections_inv_ιApp]
    change (pullbackAlongFst g SY).hom.app U
        (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) U
          (pullbackAlongPushforwardToKernelApp g SY U n)) =
      KernelIdeal.ιApp π U (e.hom.hom.app U m)
    unfold pullbackAlongPushforwardToKernelApp
    rw [kernelSections_inv_ιApp]
    exact TopCat.Sheaf.CommRing.pullbackSectionMk_fst _ _ _ _ _ _
  have he : e.inv.hom.app U (e.hom.hom.app U m) = m :=
    congrArg (fun k => k.hom.app U m) e.hom_inv_id
  have hc := congrArg (fun k => k.val.app U (SY.kernelIso.inv.val.app U n))
    (@kernelComparison_inverse_laws _ _ SY.i SY.i_isFirstOrder).1
  change SY.kernelIso.hom.val.app U
    ((@targetModuleToIdealModule _ _ SY.i SY.i_isFirstOrder).val.app U
      (e.inv.hom.app U (k (pullbackAlongPushforwardToKernelApp g SY U n)))) = n
  erw [hk, he]
  rw [show (@targetModuleToIdealModule _ _ SY.i SY.i_isFirstOrder).val.app U m =
      SY.kernelIso.inv.val.app U n from hc]
  exact congrArg (fun k => k.val.app U n) SY.kernelIso.inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- Inserting the coefficient read from a kernel section recovers the section. -/
private theorem pullbackAlong_insert_read
    (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (x : (Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.obj U) :
    pullbackAlongPushforwardToKernelApp g SY U
      (pullbackAlongKernelToPushforwardApp g SY U x) = x := by
  let π := inverseImageStructureSheafHomComm SY.i
  let e := (@inverseImage_isSquareZero _ _ SY.i SY.i_isFirstOrder).targetModuleForgetIso
    (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _ π inferInstance
      (@instInverseImage_isLocallySurjective _ _ SY.i SY.i_isFirstOrder.toIsThickening))
  have hSY (z : (Hom.idealModule SY.i).val.obj U) :
      SY.kernelIso.inv.val.app U (SY.kernelIso.hom.val.app U z) = z :=
    congrArg (fun k => k.val.app U z) SY.kernelIso.hom_inv_id
  have hc (z : ((@inverseImage_isSquareZero _ _ SY.i SY.i_isFirstOrder).targetModule
      (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _ π inferInstance
        (@instInverseImage_isLocallySurjective _ _ SY.i SY.i_isFirstOrder.toIsThickening))).val.obj U) :
      (@idealModuleToTargetModule _ _ SY.i SY.i_isFirstOrder).val.app U
        ((@targetModuleToIdealModule _ _ SY.i SY.i_isFirstOrder).val.app U z) = z :=
    congrArg (fun k => k.val.app U z)
      (@kernelComparison_inverse_laws _ _ SY.i SY.i_isFirstOrder).2
  have he (z : (KernelIdeal.sheaf π).val.obj U) :
      e.hom.hom.app U (e.inv.hom.app U z) = z :=
    congrArg (fun k => k.hom.app U z) e.inv_hom_id
  have hf : pullbackAlongKernelιApp g SY U (pullbackAlongKernelToPushforwardApp g SY U x) =
      (pullbackAlongFst g SY).hom.app U
        (KernelIdeal.ιApp (commRingSheafPushforwardMap (pullbackAlongI g SY)) U x) := by
    unfold pullbackAlongKernelιApp pullbackAlongKernelToPushforwardApp
    erw [hSY, hc, he, kernelSections_inv_ιApp]
  apply KernelIdeal.ιApp_injective
    (commRingSheafPushforwardMap (pullbackAlongI g SY)) U
  unfold pullbackAlongPushforwardToKernelApp
  rw [kernelSections_inv_ιApp]
  apply pullbackAlong_sections_ext π (inverseImageStructureSheafHomComm g) U
  · rw [TopCat.Sheaf.CommRing.pullbackSectionMk_fst]
    exact hf
  · rw [TopCat.Sheaf.CommRing.pullbackSectionMk_snd]
    exact (KernelIdeal.ιApp_mem_sectionIdeal
      (commRingSheafPushforwardMap (pullbackAlongI g SY)) U x).symm

/-- The section map preserves addition. -/
private theorem pullbackAlongPushforwardToKernel_map_add (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (x y : (((pullbackAlongI g SY) _*).obj (restrictToInverseImage g G)).val.obj U) :
    pullbackAlongPushforwardToKernelApp g SY U (x + y) = pullbackAlongPushforwardToKernelApp g SY U x + pullbackAlongPushforwardToKernelApp g SY U y := by
  let e := (@inverseImage_isSquareZero _ _ SY.i SY.i_isFirstOrder).targetModuleForgetIso
    (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
      (inverseImageStructureSheafHomComm SY.i) inferInstance
      (@instInverseImage_isLocallySurjective _ _ SY.i SY.i_isFirstOrder.toIsThickening))
  let L : G.val.obj U →+ (inverseImageX' SY).obj.obj U :=
    ((KernelIdeal.ι (inverseImageStructureSheafHomComm SY.i)).val.app U).hom.toAddMonoidHom.comp
      ((e.hom.hom.app U).hom.comp
        (((@idealModuleToTargetModule _ _ SY.i SY.i_isFirstOrder).val.app U).hom.toAddMonoidHom.comp
          (SY.kernelIso.inv.val.app U).hom.toAddMonoidHom))
  let P : G.val.obj U →+
      (CommRingCat.pullbackCone ((inverseImageStructureSheafHomComm SY.i).hom.app U)
        ((inverseImageStructureSheafHomComm g).hom.app U)).pt :=
    { toFun n := ⟨(L n, 0), pullbackAlongPushforwardToKernel_condition g SY U n⟩
      map_zero' := by
        apply Subtype.ext
        exact Prod.ext (map_zero L) rfl
      map_add' x y := by
        apply Subtype.ext
        exact Prod.ext (map_add L x y) (add_zero 0).symm }
  let R := ((TopCat.Sheaf.CommRing.pullbackAppIso
    (inverseImageStructureSheafHomComm SY.i) (inverseImageStructureSheafHomComm g) U).inv.hom.comp
      (IsLimit.conePointUniqueUpToIso
        (limit.isLimit (cospan ((inverseImageStructureSheafHomComm SY.i).hom.app U)
          ((inverseImageStructureSheafHomComm g).hom.app U)))
        (CommRingCat.pullbackConeIsLimit ((inverseImageStructureSheafHomComm SY.i).hom.app U)
          ((inverseImageStructureSheafHomComm g).hom.app U))).inv.hom).toAddMonoidHom
  let K : G.val.obj U →+
      KernelIdeal.sectionIdeal (commRingSheafPushforwardMap (pullbackAlongI g SY)) U :=
    { toFun n := ⟨R (P n), pullbackAlongPushforwardToKernel_mem g SY U n⟩
      map_zero' := by
        apply Subtype.ext
        exact map_zero (R.comp P)
      map_add' x y := by
        apply Subtype.ext
        exact map_add (R.comp P) x y }
  exact map_add
    ((KernelIdeal.sectionsIso (commRingSheafPushforwardMap (pullbackAlongI g SY)) U).inv.hom.toAddMonoidHom.comp K)
    x y

set_option backward.isDefEq.respectTransparency false in
/-- The additive section maps commute with restrictions. -/
private theorem pullbackAlongPushforwardToKernel_naturality (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    {U V : (Opens Y)ᵒᵖ} (ρ : U ⟶ V) :
    (((pullbackAlongI g SY) _*).obj (restrictToInverseImage g G)).val.presheaf.map ρ ≫
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (pullbackAlongPushforwardToKernelApp g SY V)
        (pullbackAlongPushforwardToKernel_map_add g SY V)) =
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (pullbackAlongPushforwardToKernelApp g SY U)
        (pullbackAlongPushforwardToKernel_map_add g SY U)) ≫
        (Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.presheaf.map ρ := by
  have hi : Function.LeftInverse (pullbackAlongPushforwardToKernelApp g SY V)
      (pullbackAlongKernelToPushforwardApp g SY V) := pullbackAlong_insert_read g SY V
  ext x
  apply hi.injective
  have hn := ConcreteCategory.congr_hom
    (pullbackAlongKernelToPushforward_naturality g SY ρ)
    (pullbackAlongPushforwardToKernelApp g SY U x)
  change pullbackAlongKernelToPushforwardApp g SY V
      ((Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.map ρ
        (pullbackAlongPushforwardToKernelApp g SY U x)) =
    G.val.map ρ (pullbackAlongKernelToPushforwardApp g SY U
      (pullbackAlongPushforwardToKernelApp g SY U x)) at hn
  change pullbackAlongKernelToPushforwardApp g SY V
      (pullbackAlongPushforwardToKernelApp g SY V (G.val.map ρ x)) =
    pullbackAlongKernelToPushforwardApp g SY V
      ((Hom.kernelIdealSheaf (pullbackAlongI g SY)).val.map ρ
        (pullbackAlongPushforwardToKernelApp g SY U x))
  rw [pullbackAlong_read_insert, hn, pullbackAlong_read_insert]

/-- The section map respects the structure-sheaf scalar action. -/
private theorem pullbackAlongPushforwardToKernel_map_smul (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G))
    (U : (Opens Y)ᵒᵖ) (r : (pullbackAlongSpace g SY).ringCatSheaf.obj.obj U)
    (x : (((pullbackAlongI g SY) _*).obj (restrictToInverseImage g G)).val.obj U) :
    pullbackAlongPushforwardToKernelApp g SY U (r • x) = r • pullbackAlongPushforwardToKernelApp g SY U x := by
  have hi : Function.LeftInverse (pullbackAlongPushforwardToKernelApp g SY U)
      (pullbackAlongKernelToPushforwardApp g SY U) := pullbackAlong_insert_read g SY U
  apply hi.injective
  erw [pullbackAlong_read_insert, pullbackAlongKernelToPushforward_map_smul,
    pullbackAlong_read_insert]
  rfl

/-- The `𝒪'_2`-module map `(pullbackAlongI)_* G ⟶ Ker((pullbackAlongI)^♯)` sending `n`
to the class of `(ι n, 0)`. -/
@[no_expose] def pullbackAlongPushforwardToKernel
    (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    ((pullbackAlongI g SY) _*).obj (restrictToInverseImage g G) ⟶
      Hom.kernelIdealSheaf (pullbackAlongI g SY) := by
  exact {
    val := PresheafOfModules.homMk
      { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
          (pullbackAlongPushforwardToKernelApp g SY U)
          (pullbackAlongPushforwardToKernel_map_add g SY U))
        naturality {_ _} ρ := pullbackAlongPushforwardToKernel_naturality g SY ρ }
      (pullbackAlongPushforwardToKernel_map_smul g SY) }

/-- The kernel comparison followed by coefficient insertion is the identity. -/
private theorem pullbackAlongKernelIso_hom_inv_id (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    (((pullbackAlongI g SY)^*).map (pullbackAlongKernelToPushforward g SY) ≫
      (pullbackPushforwardAdjunction (pullbackAlongI g SY)).counit.app
        (restrictToInverseImage g G)) ≫ ((@asIso _ _ _ _
        ((pullbackPushforwardAdjunction (pullbackAlongI g SY)).counit.app
          (restrictToInverseImage g G))
        (@instIsIso_counit_app _ _ _ (pullbackAlong_i_isFirstOrder g SY).toIsThickening _)).inv ≫
      ((pullbackAlongI g SY)^*).map (pullbackAlongPushforwardToKernel g SY)) = 𝟙 _ := by
  let L := (pullbackAlongI g SY)^*
  let a := pullbackAlongKernelToPushforward g SY
  let b := pullbackAlongPushforwardToKernel g SY
  let e := @asIso _ _ _ _
    ((pullbackPushforwardAdjunction (pullbackAlongI g SY)).counit.app
      (restrictToInverseImage g G))
    (@instIsIso_counit_app _ _ _ (pullbackAlong_i_isFirstOrder g SY).toIsThickening _)
  have hab : a ≫ b = 𝟙 _ := by
    ext U x
    exact pullbackAlong_insert_read g SY U x
  change (L.map a ≫ e.hom) ≫ (e.inv ≫ L.map b) = 𝟙 _
  calc
    (L.map a ≫ e.hom) ≫ (e.inv ≫ L.map b) = L.map a ≫ L.map b := by
      exact (Category.assoc (L.map a) e.hom (e.inv ≫ L.map b)).trans
        (congrArg (fun k => L.map a ≫ k) (e.hom_inv_id_assoc (L.map b)))
    _ = L.map (a ≫ b) := (L.map_comp a b).symm
    _ = 𝟙 _ := by rw [hab, L.map_id]

/-- Coefficient insertion followed by the kernel comparison is the identity. -/
private theorem pullbackAlongKernelIso_inv_hom_id (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    ((@asIso _ _ _ _
        ((pullbackPushforwardAdjunction (pullbackAlongI g SY)).counit.app
          (restrictToInverseImage g G))
        (@instIsIso_counit_app _ _ _ (pullbackAlong_i_isFirstOrder g SY).toIsThickening _)).inv ≫
      ((pullbackAlongI g SY)^*).map (pullbackAlongPushforwardToKernel g SY)) ≫ (((pullbackAlongI g SY)^*).map (pullbackAlongKernelToPushforward g SY) ≫
      (pullbackPushforwardAdjunction (pullbackAlongI g SY)).counit.app
        (restrictToInverseImage g G)) = 𝟙 _ := by
  let L := (pullbackAlongI g SY)^*
  let a := pullbackAlongKernelToPushforward g SY
  let b := pullbackAlongPushforwardToKernel g SY
  let e := @asIso _ _ _ _
    ((pullbackPushforwardAdjunction (pullbackAlongI g SY)).counit.app
      (restrictToInverseImage g G))
    (@instIsIso_counit_app _ _ _ (pullbackAlong_i_isFirstOrder g SY).toIsThickening _)
  have hba : b ≫ a = 𝟙 _ := by
    ext U x
    exact pullbackAlong_read_insert g SY U x
  change (e.inv ≫ L.map b) ≫ (L.map a ≫ e.hom) = 𝟙 _
  calc
    (e.inv ≫ L.map b) ≫ (L.map a ≫ e.hom) =
        e.inv ≫ (L.map b ≫ L.map a) ≫ e.hom := by
      exact (Category.assoc e.inv (L.map b) (L.map a ≫ e.hom)).trans
        (congrArg (fun k => e.inv ≫ k) (Category.assoc (L.map b) (L.map a) e.hom).symm)
    _ = e.inv ≫ L.map (b ≫ a) ≫ e.hom :=
      congrArg (fun k => e.inv ≫ k ≫ e.hom) (L.map_comp b a).symm
    _ = e.inv ≫ 𝟙 _ ≫ e.hom :=
      congrArg (fun k => e.inv ≫ k ≫ e.hom)
        ((congrArg (fun k => L.map k) hba).trans (L.map_id _))
    _ = e.inv ≫ e.hom := congrArg (fun k => e.inv ≫ k) (Category.id_comp e.hom)
    _ = 𝟙 _ := e.inv_hom_id

/-- Identification of the pullback kernel with its restricted coefficient module. -/
@[no_expose] def pullbackAlongKernelIso
    (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    Hom.idealModule (pullbackAlongI g SY) ≅ restrictToInverseImage g G where
  hom :=
    ((pullbackAlongI g SY)^*).map (pullbackAlongKernelToPushforward g SY) ≫
      (pullbackPushforwardAdjunction (pullbackAlongI g SY)).counit.app
        (restrictToInverseImage g G)
  inv :=
    (@asIso _ _ _ _
        ((pullbackPushforwardAdjunction (pullbackAlongI g SY)).counit.app
          (restrictToInverseImage g G))
        (@instIsIso_counit_app _ _ _ (pullbackAlong_i_isFirstOrder g SY).toIsThickening _)).inv ≫
      ((pullbackAlongI g SY)^*).map (pullbackAlongPushforwardToKernel g SY)
  hom_inv_id := pullbackAlongKernelIso_hom_inv_id g SY
  inv_hom_id := pullbackAlongKernelIso_inv_hom_id g SY

set_option backward.isDefEq.respectTransparency false in
/-- Unadjoint the composite inverse-image structure map using the composite unit. -/
private theorem inverseImageComposite_unadjoint {T U V : RingedSpace.{u}} (a : T ⟶ U) (b : U ⟶ V) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (a ≫ b).hom.base).homEquiv _ _
      ((StructureSheaf.compIso a b).inv ≫
        (TopCat.Sheaf.pullback CommRingCat.{u} a.hom.base).map
          (inverseImageStructureSheafHomComm b)) =
    commRingSheafPushforwardMap b ≫
      (TopCat.Sheaf.pushforward CommRingCat.{u} b.hom.base).map
        ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
          a.hom.base).unit.app U.sheaf) := by
  let aa := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} a.hom.base
  let ab := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} b.hom.base
  let ac := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (a ≫ b).hom.base
  have hu := CategoryTheory.unit_conjugateEquiv (ab.comp aa) ac
    (TopCat.Sheaf.pullbackComp (A := CommRingCat.{u}) a.hom.base b.hom.base).inv V.sheaf
  have hc : conjugateEquiv (ab.comp aa) ac
      (TopCat.Sheaf.pullbackComp (A := CommRingCat.{u}) a.hom.base b.hom.base).inv = 𝟙 _ :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv ab aa ac (Iso.refl _)
  rw [hc] at hu
  simp only [NatTrans.id_app] at hu
  change (ab.comp aa).unit.app V.sheaf = ac.unit.app V.sheaf ≫
    (TopCat.Sheaf.pushforward CommRingCat.{u} (a ≫ b).hom.base).map
      (StructureSheaf.compIso a b).inv at hu
  change ac.homEquiv _ _ ((StructureSheaf.compIso a b).inv ≫
    (TopCat.Sheaf.pullback CommRingCat.{u} a.hom.base).map
      (inverseImageStructureSheafHomComm b)) = _
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, ← hu]
  simp only [Adjunction.comp_unit_app, Category.assoc]
  change ab.unit.app V.sheaf ≫
    (TopCat.Sheaf.pushforward CommRingCat.{u} b.hom.base).map
      (aa.unit.app ((TopCat.Sheaf.pullback CommRingCat.{u} b.hom.base).obj V.sheaf)) ≫
    (TopCat.Sheaf.pushforward CommRingCat.{u} b.hom.base).map
      ((TopCat.Sheaf.pushforward CommRingCat.{u} a.hom.base).map
        ((TopCat.Sheaf.pullback CommRingCat.{u} a.hom.base).map
          (inverseImageStructureSheafHomComm b))) = _
  have hn : inverseImageStructureSheafHomComm b ≫ aa.unit.app U.sheaf =
      aa.unit.app ((TopCat.Sheaf.pullback CommRingCat.{u} b.hom.base).obj V.sheaf) ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} a.hom.base).map
          ((TopCat.Sheaf.pullback CommRingCat.{u} a.hom.base).map
            (inverseImageStructureSheafHomComm b)) :=
    aa.unit.naturality (inverseImageStructureSheafHomComm b)
  rw [← Functor.map_comp, ← hn, Functor.map_comp, ← Category.assoc]
  change ab.homEquiv _ _ (inverseImageStructureSheafHomComm b) ≫ _ = _
  rw [Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint coefficient map with a transported base gives `inverseImageTo a ≫ b`. -/
private theorem inverseImageTo_comp_eq {T U V : RingedSpace.{u}} (a : T ⟶ U) (b : U ⟶ V)
    (r : T.carrier ⟶ V.carrier) (h : r = (a ≫ b).hom.base) :
    (InducedCategory.homMk
      { base := r
        c := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} r).homEquiv _ _
          ((TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u}) h).hom.app V.sheaf ≫
            (StructureSheaf.compIso a b).inv ≫
              (TopCat.Sheaf.pullback CommRingCat.{u} a.hom.base).map
                (inverseImageStructureSheafHomComm b))).hom } : inverseImageSpace a ⟶ V) =
      inverseImageTo a ≫ b := by
  subst r
  apply InducedCategory.hom_ext
  apply PresheafedSpace.Hom.ext _ _ (by rfl)
  erw [Functor.whiskerRight_id', Category.comp_id]
  have hh := inverseImageComposite_unadjoint a b
  change
    (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (a ≫ b).hom.base).homEquiv _ _)
      ((TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u}) rfl).hom.app V.sheaf ≫
        (StructureSheaf.compIso a b).inv ≫
          (TopCat.Sheaf.pullback CommRingCat.{u} a.hom.base).map
            (inverseImageStructureSheafHomComm b))).hom =
    (commRingSheafPushforwardMap b ≫
      (TopCat.Sheaf.pushforward CommRingCat.{u} b.hom.base).map
        ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
          a.hom.base).unit.app U.sheaf)).hom
  rw [show (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u}) rfl).hom.app V.sheaf =
    𝟙 _ from rfl, Category.id_comp]
  exact congrArg (fun k => k.hom) hh

set_option backward.isDefEq.respectTransparency false in
/-- The pullback thickening and ambient map commute over the base. -/
private theorem pullbackAlong_commutes (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    pullbackAlongI g SY ≫ pullbackAlongF' g SY = (inverseImageTo g ≫ f) ≫ 𝟙 S := by
  rw [Category.comp_id]
  apply InducedCategory.hom_ext
  apply PresheafedSpace.Hom.ext _ _ (by rfl)
  erw [Functor.whiskerRight_id', Category.comp_id]
  have hproj :
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (g ≫ f).hom.base).homEquiv _ _
          (pullbackAlongSSharp g SY) ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} (g ≫ f).hom.base).map
          (pullbackAlongISharp g SY) =
      commRingSheafPushforwardMap f ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} f.hom.base).map
          ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
            g.hom.base).unit.app X.sheaf) := by
    rw [← Adjunction.homEquiv_naturality_right]
    unfold pullbackAlongSSharp pullbackAlongISharp
    rw [Limits.pullback.lift_snd]
    exact inverseImageComposite_unadjoint g f
  exact congrArg (fun k => k.hom) hproj

/-- The pullback kernel map is the zero identity-base coefficient map. -/
private theorem pullbackAlong_induces (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    kernelMapOf (𝟙 S) (inverseImageTo g ≫ f) (pullbackAlongI g SY)
      (pullbackAlong_i_isFirstOrder g SY) (pullbackAlongF' g SY) (pullbackAlong_commutes g SY) ≫
      ((inverseImageTo g ≫ f) _*).map (pullbackAlongKernelIso g SY).hom =
        zeroKernelMap (inverseImageTo g ≫ f) (restrictToInverseImage g G) := by
  have h : IsZero (Hom.kernelIdealSheaf (𝟙 S)) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    ext U x
    apply KernelIdeal.ιApp_injective (commRingSheafPushforwardMap (𝟙 S)) U
    have hx := KernelIdeal.ιApp_mem_sectionIdeal
      (commRingSheafPushforwardMap (𝟙 S)) U x
    change KernelIdeal.ιApp (commRingSheafPushforwardMap (𝟙 S)) U x = 0 at hx
    change KernelIdeal.ιApp (commRingSheafPushforwardMap (𝟙 S)) U x =
      KernelIdeal.ιApp (commRingSheafPushforwardMap (𝟙 S)) U 0
    exact hx.trans (map_zero ((Hom.kernelIdealι (𝟙 S)).val.app U).hom).symm
  exact (h.of_iso ((pullbackIdIso S).app (Hom.kernelIdealSheaf (𝟙 S)))).eq_of_src _ _

/-- Pullback of 0 ⟶ G ⟶ 𝒪_{Y'} ⟶ 𝒪_Y ⟶ 0 along g^♯, as a square-zero
g⁻¹ f⁻¹ 𝒪_S-algebra extension of g⁻¹ 𝒪_X by G. -/
def pullbackAlong (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    Solution (𝟙 S) (inverseImageTo g ≫ f) (restrictToInverseImage g G)
      (zeroKernelMap (inverseImageTo g ≫ f) (restrictToInverseImage g G)) :=
  @Solution.of _ _ _ (𝟙 S) inferInstance (inverseImageTo g ≫ f) (restrictToInverseImage g G)
    (zeroKernelMap (inverseImageTo g ≫ f) (restrictToInverseImage g G))
    _ (pullbackAlongI g SY) (by exact pullbackAlong_i_isFirstOrder g SY)
    (pullbackAlongF' g SY) (by exact pullbackAlong_commutes g SY)
    (pullbackAlongKernelIso g SY) (by exact pullbackAlong_induces g SY)

/-- The projection 𝒪'_2 ⟶ g⁻¹ 𝒪_X is the second projection of the sheaf
fibre product. -/
theorem pullbackAlong_spec (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    (pullbackAlong g SY).i = pullbackAlongI g SY ∧
      (pullbackAlong g SY).f' = pullbackAlongF' g SY ∧
        (pullbackAlong g SY).kernelIso = pullbackAlongKernelIso g SY := ⟨rfl, rfl, rfl⟩

/-- The morphism of ringed spaces `(Y, i⁻¹ 𝒪_{Y'}) ⟶ (Y, 𝒪'_2)` with identity
underlying map and structure map `𝒪'_2 ⟶ i⁻¹ 𝒪_{Y'}`. -/
def fromPullbackAlongHom
    (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    inverseImageSpace SY.i ⟶ pullbackAlongSpace g SY :=
  InducedCategory.homMk
    { base := 𝟙 Y.carrier
      c := (pullbackAlongFst g SY).hom }

/-- The first projection of the fibre product gives a commuting top face. -/
theorem fromPullbackAlong_comm_top (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    fromInverseImage SY.i ≫ fromPullbackAlongHom g SY =
      fromInverseImage g ≫ (pullbackAlong g SY).i := by
  apply InducedCategory.hom_ext
  apply PresheafedSpace.Hom.ext _ _ (by rfl)
  erw [Functor.whiskerRight_id', Category.comp_id]
  ext U x
  change (inverseImageStructureSheafHomComm SY.i).hom.app (op U)
      ((pullbackAlongFst g SY).hom.app (op U) x) =
    (inverseImageStructureSheafHomComm g).hom.app (op U)
      ((pullbackAlongISharp g SY).hom.app (op U) x)
  exact congrArg (fun k => k.hom.app (op U) x)
    (Limits.pullback.condition (f := inverseImageStructureSheafHomComm SY.i)
      (g := inverseImageStructureSheafHomComm g))

set_option backward.isDefEq.respectTransparency false in
/-- The first projection of the fibre product respects the ambient map. -/
theorem fromPullbackAlong_comm_right (SY : Solution (𝟙 S) (g ≫ f) G (zeroKernelMap (g ≫ f) G)) :
    fromPullbackAlongHom g SY ≫ (pullbackAlong g SY).f' =
      (inverseImageTo SY.i ≫ SY.f') ≫ 𝟙 S := by
  have hb : (g ≫ f).hom.base = (SY.i ≫ SY.f').hom.base :=
    congrArg (fun k : Y ⟶ S => k.hom.base)
      ((Category.comp_id (g ≫ f)).symm.trans SY.commutes.symm)
  have hθ : structureMap SY =
      (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u}) hb).hom.app S.sheaf ≫
        (StructureSheaf.compIso SY.i SY.f').inv ≫
          (TopCat.Sheaf.pullback CommRingCat.{u} SY.i.hom.base).map
            (inverseImageStructureSheafHomComm SY.f') := by
    have hi {r s : Y.carrier ⟶ S.carrier} (h : r = s) :
        ((TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u}) h).app S.sheaf).inv =
          (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u}) h.symm).hom.app S.sheaf := by
      cases h
      rfl
    unfold structureMap inverseImageS'IsoComposite inverseImageS'ToX'
    rw [show (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (congrArg (fun k : Y ⟶ S => k.hom.base)
        (Category.comp_id (g ≫ f)).symm)).hom.app S.sheaf = 𝟙 _ from rfl,
      Category.id_comp]
    rw [hi]
  rw [Category.comp_id, ← inverseImageTo_comp_eq SY.i SY.f' _ hb]
  apply InducedCategory.hom_ext
  apply PresheafedSpace.Hom.ext _ _ (by rfl)
  erw [Functor.whiskerRight_id', Category.comp_id]
  have hproj :
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (g ≫ f).hom.base).homEquiv _ _
          (pullbackAlongSSharp g SY) ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} (g ≫ f).hom.base).map
          (pullbackAlongFst g SY) =
      (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (g ≫ f).hom.base).homEquiv _ _
        (structureMap SY) := by
    rw [← Adjunction.homEquiv_naturality_right]
    unfold pullbackAlongSSharp pullbackAlongFst
    rw [Limits.pullback.lift_fst]
  exact congrArg (fun k => k.hom)
    (hproj.trans (congrArg
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
        (g ≫ f).hom.base).homEquiv _ _) hθ))

end AlgebraicGeometry.RingedSpace.Thickening.Solution
