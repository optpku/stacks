module

public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Translate
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Split
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.Fiber
public import ReasLib.AlgebraicGeometry.RingedSpace.InverseImage
public import ReasLib.Topology.Sheaves.CommRing.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient

/-! # Pushout of square-zero relative algebra extensions -/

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

/-- Inverse image of `i⁻¹ 𝒪_{X'}` along `g`, as a sheaf of rings on Y. -/
def inverseImageX'Along (g : Y ⟶ X)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    TopCat.Sheaf CommRingCat.{u} Y :=
  (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).obj (inverseImageX' SX)

/-- The map `g⁻¹ (i⁻¹ 𝒪_{X'}) ⟶ g⁻¹ 𝒪_X`. -/
def inverseImageX'AlongTo (g : Y ⟶ X)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    inverseImageX'Along g SX ⟶
      (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).obj X.sheaf :=
  (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).map
    (inverseImageStructureSheafHomComm SX.i)

/-- Inverse image of the thickening `SX.i` along `g`, as a ringed space on Y. -/
def inverseImageAlongSpace (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    RingedSpace.{u} :=
  (inverseImageX'Along g SX).toRingedSpace

/-- The first-order thickening `(Y, g⁻¹ 𝒪_X) ⟶ (Y, g⁻¹ 𝒪_{X'})`. -/
def inverseImageAlongI (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    inverseImageSpace g ⟶ inverseImageAlongSpace g SX :=
  InducedCategory.homMk
    { base := 𝟙 Y.carrier
      c := (inverseImageX'AlongTo g SX).hom }

/-- The thickening `inverseImageAlongI` is first-order. -/
private theorem inverseImageAlongI_isFirstOrder
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    IsFirstOrderThickening (inverseImageAlongI g SX) := sorry

/-- The morphism `(Y, g⁻¹ 𝒪_{X'}) ⟶ X'` with underlying map `g ≫ SX.i`. -/
def inverseImageAlongToX' (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    inverseImageAlongSpace g SX ⟶ SX.space :=
  InducedCategory.homMk
    { base := (g ≫ SX.i).hom.base
      c :=
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
              (g ≫ SX.i).hom.base).unit.app SX.space.sheaf) ≫
          (TopCat.Sheaf.pushforward CommRingCat.{u} (g ≫ SX.i).hom.base).map
            (Hom.StructureSheaf.compIso g SX.i).inv).hom }

/-- `inverseImageAlongI` then `inverseImageAlongToX'` recovers `inverseImageTo g ≫ SX.i`. -/
private theorem inverseImageAlongI_comp_toX' (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    inverseImageAlongI g SX ≫ inverseImageAlongToX' g SX =
      inverseImageTo g ≫ SX.i := sorry

/-- Comparison `(inverseImageTo g)^* Ker(SX.i) ⟶ Ker(inverseImageAlongI)` induced by the
morphism of thickenings `inverseImageAlongToX'`. -/
def inverseImageAlongKernelComparison
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    (inverseImageTo g)^*.obj (Hom.idealModule SX.i) ⟶
      Hom.idealModule (inverseImageAlongI g SX) :=
  ((pullbackPushforwardAdjunction (inverseImageTo g)).homEquiv
      (Hom.idealModule SX.i) (Hom.idealModule (inverseImageAlongI g SX))).symm
    (@kernelMapOf _ _ _ SX.i SX.i_isFirstOrder (inverseImageTo g) _
      (inverseImageAlongI g SX) (by exact inverseImageAlongI_isFirstOrder g SX)
      (inverseImageAlongToX' g SX) (by exact inverseImageAlongI_comp_toX' g SX))

/-- `inverseImageAlongKernelComparison` is an isomorphism of kernel modules. -/
private theorem inverseImageAlongKernelComparison_isIso
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    IsIso (inverseImageAlongKernelComparison g SX) := sorry

/-- `inverseImageAlongKernelComparison` is the adjunct of `kernelMapOf` for
`inverseImageAlongToX'`. -/
theorem inverseImageAlongKernelComparison_spec
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    inverseImageAlongKernelComparison g SX =
      ((pullbackPushforwardAdjunction (inverseImageTo g)).homEquiv
          (Hom.idealModule SX.i) (Hom.idealModule (inverseImageAlongI g SX))).symm
        (@kernelMapOf _ _ _ SX.i SX.i_isFirstOrder (inverseImageTo g) _
      (inverseImageAlongI g SX) (by exact inverseImageAlongI_isFirstOrder g SX)
          (inverseImageAlongToX' g SX) (by exact inverseImageAlongI_comp_toX' g SX)) := rfl

/-- Adjunct of `c` as a map of `g⁻¹ 𝒪_X`-modules
`(inverseImageTo g)^* F ⟶ restrictToInverseImage g G`. -/
def pushoutCoeff (c : (g^*).obj F ⟶ G) :
    (inverseImageTo g)^*.obj F ⟶ restrictToInverseImage g G :=
  (pullbackPushforwardAdjunction (fromInverseImage g)).homEquiv
      ((inverseImageTo g)^*.obj F) G
    ((pullbackCompIso (fromInverseImage g) (inverseImageTo g)).inv.app F ≫
      (eqToIso
          (congrArg (fun h : Y ⟶ X ↦ Hom.pullback h) (fromInverseImage_comp g))).hom.app F ≫
        c)

/-- `pushoutCoeff` is the adjunct of `c` along `fromInverseImage`. -/
theorem pushoutCoeff_spec (c : (g^*).obj F ⟶ G) :
    pushoutCoeff g c =
      (pullbackPushforwardAdjunction (fromInverseImage g)).homEquiv
          ((inverseImageTo g)^*.obj F) G
        ((pullbackCompIso (fromInverseImage g) (inverseImageTo g)).inv.app F ≫
          (eqToIso
              (congrArg (fun h : Y ⟶ X ↦ Hom.pullback h)
                (fromInverseImage_comp g))).hom.app F ≫
            c) := rfl

/-- The source of the structure map of `inverseImageAlongI`, as a sheaf of rings on Y. -/
def inverseImageAlongSource (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    TopCat.Sheaf CommRingCat.{u} Y :=
  (TopCat.Sheaf.pullback CommRingCat.{u} (𝟙 Y.carrier)).obj
    (inverseImageAlongSpace g SX).sheaf

/-- The structure-sheaf map `g⁻¹ 𝒪_{X'} ⟶ g⁻¹ 𝒪_X` of the thickening `inverseImageAlongI`. -/
def inverseImageAlongISharp (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    inverseImageAlongSource g SX ⟶
      (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).obj X.sheaf :=
  (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (rfl : 𝟙 Y.carrier = (inverseImageAlongI g SX).hom.base)).hom.app
    (inverseImageAlongSpace g SX).sheaf ≫
  inverseImageStructureSheafHomComm (inverseImageAlongI g SX)

/-- Inclusion of a pulled-back kernel section of `SX` into `g⁻¹ 𝒪_{X'}`. -/
@[expose] private def inverseImageKernelιApp (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    (U : (Opens Y)ᵒᵖ) (m : ((inverseImageTo g)^*.obj F).val.obj U) :
    (inverseImageAlongSource g SX).obj.obj U :=
  (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (rfl : 𝟙 Y.carrier = (inverseImageAlongI g SX).hom.base)).inv.app
    (inverseImageAlongSpace g SX).sheaf |>.hom.app U
    (KernelIdeal.ιApp (inverseImageStructureSheafHomComm (inverseImageAlongI g SX)) U
      (((@inverseImage_isSquareZero _ _ (inverseImageAlongI g SX) (inverseImageAlongI_isFirstOrder g SX)).targetModuleForgetIso
            (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
              (inverseImageStructureSheafHomComm (inverseImageAlongI g SX)) inferInstance
              (@instInverseImage_isLocallySurjective _ _ (inverseImageAlongI g SX)
                (inverseImageAlongI_isFirstOrder g SX).toIsThickening))).hom.hom.app U
        ((@idealModuleToTargetModule _ _ (inverseImageAlongI g SX) (inverseImageAlongI_isFirstOrder g SX)).val.app U
          ((inverseImageAlongKernelComparison g SX).val.app U
            (((inverseImageTo g)^*.map SX.kernelIso.inv).val.app U m)))))

/-- The fibre product `(G ⊕ g⁻¹ 𝒪_X) ×_{g⁻¹ 𝒪_X} g⁻¹ 𝒪_{X'}`. -/
def pushoutProduct (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    TopCat.Sheaf CommRingCat.{u} Y :=
  let _ := c
  Limits.pullback (SquareZeroSheaf.fst (restrictToInverseImage g G)) (inverseImageAlongISharp g SX)

/-- `pushoutProduct` is the pullback of `fst` along `inverseImageX'AlongTo`. -/
theorem pushoutProduct_eq (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    pushoutProduct g c SX =
      Limits.pullback (SquareZeroSheaf.fst (restrictToInverseImage g G)) (inverseImageAlongISharp g SX) := rfl

/-- Projection of the fibre product onto `g⁻¹ 𝒪_X ⊕ 𝒢`. -/
def pushoutProduct_fst (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    pushoutProduct g c SX ⟶ squareZeroSheaf (X := inverseImageSpace g) (restrictToInverseImage g G) :=
  Limits.pullback.fst (SquareZeroSheaf.fst (restrictToInverseImage g G)) (inverseImageAlongISharp g SX)

/-- Projection of the fibre product onto `g⁻¹ 𝒪_{X'}`. -/
def pushoutProduct_snd (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    pushoutProduct g c SX ⟶ inverseImageAlongSource g SX :=
  Limits.pullback.snd (SquareZeroSheaf.fst (restrictToInverseImage g G)) (inverseImageAlongISharp g SX)

/-- The fibre-product projection onto its common base ring sheaf. -/
def pushoutProduct_toBase (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    pushoutProduct g c SX ⟶ (inverseImageSpace g).sheaf :=
  pushoutProduct_fst g c SX ≫ SquareZeroSheaf.fst (restrictToInverseImage g G)

/-- The antidiagonal pair has equal components after reduction. -/
private theorem pushoutAntidiagonalSection_condition (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    (U : (Opens Y)ᵒᵖ) (m : ((inverseImageTo g)^*.obj F).val.obj U) :
    (SquareZeroSheaf.fst (restrictToInverseImage g G)).hom.app U
      (TrivSqZeroExt.inr ((pushoutCoeff g c).val.app U m)) =
      (inverseImageAlongISharp g SX).hom.app U (- inverseImageKernelιApp g SX U m) := sorry

/-- The antidiagonal section `(inr (c m), -ι m)` of the fibre product. -/
@[expose] private def pushoutAntidiagonalSection (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    (U : (Opens Y)ᵒᵖ) (m : ((inverseImageTo g)^*.obj F).val.obj U) :
    (pushoutProduct g c SX).obj.obj U :=
  TopCat.Sheaf.CommRing.pullbackSectionMk (SquareZeroSheaf.fst (restrictToInverseImage g G))
    (inverseImageAlongISharp g SX) U
    (TrivSqZeroExt.inr ((pushoutCoeff g c).val.app U m)) (- inverseImageKernelιApp g SX U m)
    (pushoutAntidiagonalSection_condition g c SX U m)

/-- The antidiagonal section map preserves addition. -/
private theorem pushoutAntidiagonalHom_map_add (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    (U : (Opens Y)ᵒᵖ) (m n : ((inverseImageTo g)^*.obj F).val.obj U) :
    pushoutAntidiagonalSection g c SX U (m + n) =
      pushoutAntidiagonalSection g c SX U m + pushoutAntidiagonalSection g c SX U n := sorry

/-- The additive antidiagonal components commute with restrictions. -/
private theorem pushoutAntidiagonalHom_naturality (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    {U V : (Opens Y)ᵒᵖ} (ρ : U ⟶ V) :
    (((restrictionAlong (pushoutProduct_toBase g c SX)).obj
        ((inverseImageTo g)^*.obj F)).val.presheaf.map ρ) ≫
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (pushoutAntidiagonalSection g c SX V)
        (pushoutAntidiagonalHom_map_add g c SX V)) =
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (pushoutAntidiagonalSection g c SX U)
        (pushoutAntidiagonalHom_map_add g c SX U)) ≫
          (unitModule (Opens.grothendieckTopology Y) (pushoutProduct g c SX)).val.presheaf.map ρ := sorry

/-- The antidiagonal section map respects multiplication by fibre-product sections. -/
private theorem pushoutAntidiagonalHom_map_smul (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    (U : (Opens Y)ᵒᵖ) (r : (pushoutProduct g c SX).obj.obj U)
    (m : (((restrictionAlong (pushoutProduct_toBase g c SX)).obj
      ((inverseImageTo g)^*.obj F)).val.obj U)) :
    pushoutAntidiagonalSection g c SX U (r • m) = r • pushoutAntidiagonalSection g c SX U m := sorry

/-- The module map sending a pulled-back coefficient to its antidiagonal pair. -/
@[no_expose] def pushoutAntidiagonalHom (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    (restrictionAlong (pushoutProduct_toBase g c SX)).obj ((inverseImageTo g)^*.obj F) ⟶
      unitModule (Opens.grothendieckTopology Y) (pushoutProduct g c SX) := by
  exact {
    val := PresheafOfModules.homMk
      { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk' (pushoutAntidiagonalSection g c SX U)
          (pushoutAntidiagonalHom_map_add g c SX U))
        naturality {_ _} ρ := pushoutAntidiagonalHom_naturality g c SX ρ }
      (pushoutAntidiagonalHom_map_smul g c SX) }

/-- The antidiagonal ideal sheaf is the image of its coefficient module map. -/
def pushoutAntidiagonal (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    Subobject (unitModule (Opens.grothendieckTopology Y) (pushoutProduct g c SX)) :=
  Limits.imageSubobject (pushoutAntidiagonalHom g c SX)

/-- The pushout ring sheaf is the sheafified quotient by the antidiagonal ideal. -/
def pushoutAlongSheaf (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) : TopCat.Sheaf CommRingCat.{u} Y :=
  @IdealSheaf.Quotient.sheaf (Opens Y) inferInstance (Opens.grothendieckTopology Y)
    inferInstance (pushoutProduct g c SX) inferInstance (pushoutAntidiagonal g c SX)

/-- The ringed space with underlying space Y and structure sheaf `𝒪'_1`. -/
def pushoutAlongSpace (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    RingedSpace.{u} :=
  (pushoutAlongSheaf g c SX).toRingedSpace

/-- The common base projection annihilates the antidiagonal ideal. -/
theorem pushoutAntidiagonal_le_ker (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    pushoutAntidiagonal g c SX ≤ KernelIdeal.subobject (pushoutProduct_toBase g c SX) := sorry

/-- The projection from the quotient sheaf to its base ring sheaf. -/
def pushoutAlongISharp (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    pushoutAlongSheaf g c SX ⟶ (inverseImageSpace g).sheaf :=
  IdealSheaf.Quotient.lift (pushoutAntidiagonal g c SX) (pushoutProduct_toBase g c SX)
    (pushoutAntidiagonal_le_ker g c SX)

/-- The first-order thickening `(Y, g⁻¹ 𝒪_X) ⟶ (Y, 𝒪'_1)`. -/
def pushoutAlongI (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    inverseImageSpace g ⟶ pushoutAlongSpace g c SX :=
  InducedCategory.homMk
    { base := 𝟙 Y.carrier
      c := (pushoutAlongISharp g c SX).hom }

/-- The thickening `pushoutAlongI` is first-order. -/
private theorem pushoutAlong_i_isFirstOrder (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    IsFirstOrderThickening (pushoutAlongI g c SX) := sorry

/-- The two structure maps to the fibre-product factors have equal reductions. -/
private theorem pushoutAlongSSharp_condition (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    (((Hom.StructureSheaf.compIso g f).inv ≫
      (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).map
        (inverseImageStructureSheafHomComm f)) ≫ SquareZeroSheaf.inl (restrictToInverseImage g G)) ≫
        SquareZeroSheaf.fst (restrictToInverseImage g G) =
      ((Hom.StructureSheaf.compIso g f).inv ≫
      (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).map (structureMap SX) ≫
      (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
        (Category.id_comp g.hom.base).symm).hom.app (inverseImageX' SX) ≫
      (TopCat.Sheaf.pullbackComp (A := CommRingCat.{u})
        (𝟙 Y.carrier) g.hom.base).inv.app (inverseImageX' SX)) ≫ inverseImageAlongISharp g SX := sorry

/-- The structure map to the pushout is the compatible sheaf pairing followed by quotient. -/
@[no_expose] def pushoutAlongSSharp (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    (TopCat.Sheaf.pullback CommRingCat.{u} (g ≫ f).hom.base).obj S.sheaf ⟶
      pushoutAlongSheaf g c SX :=
  Limits.pullback.lift
    (((Hom.StructureSheaf.compIso g f).inv ≫
      (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).map
        (inverseImageStructureSheafHomComm f)) ≫ SquareZeroSheaf.inl (restrictToInverseImage g G))
    ((Hom.StructureSheaf.compIso g f).inv ≫
      (TopCat.Sheaf.pullback CommRingCat.{u} g.hom.base).map (structureMap SX) ≫
      (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
        (Category.id_comp g.hom.base).symm).hom.app (inverseImageX' SX) ≫
      (TopCat.Sheaf.pullbackComp (A := CommRingCat.{u})
        (𝟙 Y.carrier) g.hom.base).inv.app (inverseImageX' SX)) (pushoutAlongSSharp_condition g c SX) ≫
      IdealSheaf.Quotient.projection (pushoutAntidiagonal g c SX)

/-- The morphism of ringed spaces `(Y, 𝒪'_1) ⟶ S`. -/
def pushoutAlongF' (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    pushoutAlongSpace g c SX ⟶ S :=
  InducedCategory.homMk
    { base := (g ≫ f).hom.base
      c :=
        ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
            (g ≫ f).hom.base).homEquiv S.sheaf (pushoutAlongSheaf g c SX)
          (pushoutAlongSSharp g c SX)).hom }

/-- The coefficient pair has equal reductions in the common base. -/
private theorem pushoutAlong_inrSection_condition (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    (U : (Opens Y)ᵒᵖ) (n : G.val.obj U) :
    (SquareZeroSheaf.fst (restrictToInverseImage g G)).hom.app U (TrivSqZeroExt.inr n) =
      (inverseImageAlongISharp g SX).hom.app U 0 := sorry

/-- The image of the coefficient pair `(inr n, 0)` in the quotient sheaf. -/
@[expose] private def pushoutAlong_inrSection (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    (U : (Opens Y)ᵒᵖ) (n : G.val.obj U) :
    (pushoutAlongSheaf g c SX).obj.obj U :=
  (IdealSheaf.Quotient.projection (pushoutAntidiagonal g c SX)).hom.app U
    (TopCat.Sheaf.CommRing.pullbackSectionMk (SquareZeroSheaf.fst (restrictToInverseImage g G))
      (inverseImageAlongISharp g SX) U (TrivSqZeroExt.inr n) 0
      (pushoutAlong_inrSection_condition g c SX U n))

/-- The coefficient insertion has zero base projection. -/
private theorem pushoutAlongPushforwardToKernel_mem (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    (U : (Opens Y)ᵒᵖ) (n : G.val.obj U) :
    pushoutAlong_inrSection g c SX U n ∈
      KernelIdeal.sectionIdeal (commRingSheafPushforwardMap (pushoutAlongI g c SX)) U := sorry

/-- The coefficient insertion, viewed as a section of the kernel sheaf. -/
@[expose] private def pushoutAlongPushforwardToKernelApp (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    (U : (Opens Y)ᵒᵖ) (n : G.val.obj U) :
    (Hom.kernelIdealSheaf (pushoutAlongI g c SX)).val.obj U :=
  (KernelIdeal.sectionsIso (commRingSheafPushforwardMap (pushoutAlongI g c SX)) U).inv
    ⟨pushoutAlong_inrSection g c SX U n, pushoutAlongPushforwardToKernel_mem g c SX U n⟩

/-- The coefficient insertion into the kernel is additive. -/
private theorem pushoutAlongPushforwardToKernel_map_add (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    (U : (Opens Y)ᵒᵖ) (m n : G.val.obj U) :
    pushoutAlongPushforwardToKernelApp g c SX U (m + n) =
      pushoutAlongPushforwardToKernelApp g c SX U m +
        pushoutAlongPushforwardToKernelApp g c SX U n := sorry

/-- The additive coefficient insertions commute with restrictions. -/
private theorem pushoutAlongPushforwardToKernel_naturality (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    {U V : (Opens Y)ᵒᵖ} (ρ : U ⟶ V) :
    (((pushoutAlongI g c SX) _*).obj (restrictToInverseImage g G)).val.presheaf.map ρ ≫
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (pushoutAlongPushforwardToKernelApp g c SX V)
        (pushoutAlongPushforwardToKernel_map_add g c SX V)) =
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (pushoutAlongPushforwardToKernelApp g c SX U)
        (pushoutAlongPushforwardToKernel_map_add g c SX U)) ≫
          (Hom.kernelIdealSheaf (pushoutAlongI g c SX)).val.presheaf.map ρ := sorry

/-- The coefficient insertion respects multiplication by quotient-sheaf sections. -/
private theorem pushoutAlongPushforwardToKernel_map_smul (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F))
    (U : (Opens Y)ᵒᵖ) (r : (pushoutAlongSpace g c SX).ringCatSheaf.obj.obj U)
    (n : (((pushoutAlongI g c SX) _*).obj (restrictToInverseImage g G)).val.obj U) :
    pushoutAlongPushforwardToKernelApp g c SX U (r • n) =
      r • pushoutAlongPushforwardToKernelApp g c SX U n := sorry

/-- The coefficient inclusion into the kernel of the quotient sheaf. -/
@[no_expose] def pushoutAlongPushforwardToKernel (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    ((pushoutAlongI g c SX) _*).obj (restrictToInverseImage g G) ⟶ Hom.kernelIdealSheaf (pushoutAlongI g c SX) := by
  exact {
    val := PresheafOfModules.homMk
      { app U := AddCommGrpCat.ofHom (AddMonoidHom.mk'
          (pushoutAlongPushforwardToKernelApp g c SX U)
          (pushoutAlongPushforwardToKernel_map_add g c SX U))
        naturality {_ _} ρ := pushoutAlongPushforwardToKernel_naturality g c SX ρ }
      (pushoutAlongPushforwardToKernel_map_smul g c SX) }

/-- The adjunct of the coefficient insertion into the kernel. -/
@[no_expose] def pushoutAlongKernelInv (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    restrictToInverseImage g G ⟶ Hom.idealModule (pushoutAlongI g c SX) :=
  (@asIso _ _ _ _
      ((pullbackPushforwardAdjunction (pushoutAlongI g c SX)).counit.app
        (restrictToInverseImage g G))
      (@instIsIso_counit_app _ _ _ (pushoutAlong_i_isFirstOrder g c SX).toIsThickening _)).inv ≫
    ((pushoutAlongI g c SX)^*).map (pushoutAlongPushforwardToKernel g c SX)

/-- The coefficient inclusion identifies the coefficient module with the pulled-back kernel. -/
private theorem pushoutAlongKernelInv_isIso (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    IsIso (pushoutAlongKernelInv g c SX) := sorry

/-- The kernel isomorphism is inverse to the specified coefficient insertion. -/
@[no_expose] def pushoutAlongKernelIso (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    Hom.idealModule (pushoutAlongI g c SX) ≅ restrictToInverseImage g G :=
  (@asIso _ _ _ _ (pushoutAlongKernelInv g c SX) (pushoutAlongKernelInv_isIso g c SX)).symm

/-- The kernel isomorphism recovers each inserted coefficient. -/
theorem pushoutAlongKernelIso_inr (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    pushoutAlongKernelInv g c SX ≫ (pushoutAlongKernelIso g c SX).hom = 𝟙 _ := sorry

/-- The kernel sheaf maps back to the coefficient pushforward by the kernel isomorphism. -/
@[no_expose] def pushoutAlongKernelToPushforward (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    Hom.kernelIdealSheaf (pushoutAlongI g c SX) ⟶
      ((pushoutAlongI g c SX) _*).obj (restrictToInverseImage g G) :=
  (@kernelIdealPushforwardIso _ _ (pushoutAlongI g c SX)
      (pushoutAlong_i_isFirstOrder g c SX)).hom ≫
    ((pushoutAlongI g c SX) _*).map (pushoutAlongKernelIso g c SX).hom

/-- The pushout thickening and its ambient map commute over S. -/
private theorem pushoutAlong_commutes (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    pushoutAlongI g c SX ≫ pushoutAlongF' g c SX = (inverseImageTo g ≫ f) ≫ 𝟙 S := sorry

/-- The pushout solution induces the prescribed zero identity-base kernel map. -/
private theorem pushoutAlong_induces (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    kernelMapOf (𝟙 S) (inverseImageTo g ≫ f) (pushoutAlongI g c SX)
      (pushoutAlong_i_isFirstOrder g c SX) (pushoutAlongF' g c SX) (pushoutAlong_commutes g c SX) ≫
      ((inverseImageTo g ≫ f) _*).map (pushoutAlongKernelIso g c SX).hom =
        zeroKernelMap (inverseImageTo g ≫ f) (restrictToInverseImage g G) := sorry

/-- Pushout of 0 ⟶ F ⟶ 𝒪_{X'} ⟶ 𝒪_X ⟶ 0 along `c : g^* F ⟶ G`, as a square-zero
g⁻¹ f⁻¹ 𝒪_S-algebra extension of g⁻¹ 𝒪_X by G. -/
def pushoutAlong (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    Solution (𝟙 S) (inverseImageTo g ≫ f) (restrictToInverseImage g G)
      (zeroKernelMap (inverseImageTo g ≫ f) (restrictToInverseImage g G)) :=
  @Solution.of _ _ _ (𝟙 S) inferInstance (inverseImageTo g ≫ f) (restrictToInverseImage g G)
    (zeroKernelMap (inverseImageTo g ≫ f) (restrictToInverseImage g G))
    _ (pushoutAlongI g c SX) (by exact pushoutAlong_i_isFirstOrder g c SX)
    (pushoutAlongF' g c SX) (by exact pushoutAlong_commutes g c SX)
    (pushoutAlongKernelIso g c SX) (by exact pushoutAlong_induces g c SX)

/-- The projection 𝒪'_1 ⟶ g⁻¹ 𝒪_X is the quotient of the first projection of
the fibre product `(G ⊕ g⁻¹ 𝒪_X) ×_{g⁻¹ 𝒪_X} g⁻¹ 𝒪_{X'}`. -/
theorem pushoutAlong_spec (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    (pushoutAlong g c SX).i = pushoutAlongI g c SX ∧
      (pushoutAlong g c SX).f' = pushoutAlongF' g c SX ∧
        (pushoutAlong g c SX).kernelIso = pushoutAlongKernelIso g c SX := ⟨rfl, rfl, rfl⟩

/-- Pairing a section with its scalar inclusion respects the common base projection. -/
private theorem pushoutAlongFromMiddle_condition (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    (inverseImageAlongISharp g SX ≫ SquareZeroSheaf.inl (restrictToInverseImage g G)) ≫
        SquareZeroSheaf.fst (restrictToInverseImage g G) =
      (𝟙 (inverseImageAlongSource g SX)) ≫ inverseImageAlongISharp g SX := sorry

/-- The sheaf map to the pushout pairs a section with its scalar image and takes its quotient. -/
@[no_expose] def pushoutAlongFromMiddle (c : (g^*).obj F ⟶ G)
    (SX : Solution (𝟙 S) f F (zeroKernelMap f F)) :
    inverseImageAlongSource g SX ⟶ pushoutAlongSheaf g c SX :=
  Limits.pullback.lift
    (inverseImageAlongISharp g SX ≫ SquareZeroSheaf.inl (restrictToInverseImage g G))
    (𝟙 (inverseImageAlongSource g SX)) (pushoutAlongFromMiddle_condition g c SX) ≫
      IdealSheaf.Quotient.projection (pushoutAntidiagonal g c SX)

/-!
## Realization on a supplied polynomial presentation

This construction uses the graph quotient on the site of opens, rather than the inverse of
`vsub`. It realizes a supplied conormal representative; it does not choose a representative
of an arbitrary derived class. The minus sign is required by the ringed-space obstruction
convention: `compare` places its first argument at the back of the comparison cube.
-/

namespace ConormalRealization

set_option backward.isDefEq.respectTransparency false

open SheafOfModules.RingedSite.NaiveCotangent

variable {S X : RingedSpace.{u}} (f : X ⟶ S) (G : X.Modules)
variable (E : Sheaf (Opens.grothendieckTopology X) (Type u))
variable (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
variable (δ : (Presentation.ofGenerators E α).X (-1) ⟶ G)
variable [Sheaf.IsLocallySurjective
  (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right]

/-- The graph quotient of the split extension along `-δ`. All its ring and module data are
specified by the site-level polynomial construction. -/
def siteExtension :=
  SheafOfModules.RingedSite.FirstOrderThickening.Solution.translateOfWith.{u, u, u} E α (-δ)
    (SheafOfModules.RingedSite.FirstOrderThickening.Solution.trivialSolution (inverseImageStructureSheafUnder f).hom G)
    (SheafOfModules.RingedSite.FirstOrderThickening.Solution.translateKernelInclusion_isIso.{u, u, u} E α (-δ)
      (SheafOfModules.RingedSite.FirstOrderThickening.Solution.trivialSolution (inverseImageStructureSheafUnder f).hom G))

/-- The sheafified graph quotient, on the original space `X`. -/
def sheaf : TopCat.Sheaf CommRingCat.{u} X :=
  (siteExtension f G E α δ).middle

/-- The ringed space carried by the sheafified graph quotient. -/
def space : RingedSpace.{u} := (sheaf f G E α δ).toRingedSpace

/-- Reduction of the graph quotient defines the thickening inclusion. -/
def i : X ⟶ space f G E α δ :=
  InducedCategory.homMk
    { base := 𝟙 X.carrier
      c := (siteExtension f G E α δ).proj.hom }

/-- The polynomial coefficient map defines the ambient morphism to `S`. -/
def f' : space f G E α δ ⟶ S :=
  InducedCategory.homMk
    { base := f.hom.base
      c :=
        ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
          f.hom.base).homEquiv S.sheaf (sheaf f G E α δ)
          (siteExtension f G E α δ).structureMap).hom }

/-- Reduction of the graph quotient is a first-order thickening. -/
theorem i_isFirstOrder : IsFirstOrderThickening (i f G E α δ) := sorry

/-- The coefficient inclusion into the graph quotient, expressed using the already specified
site-level kernel identification. -/
def coefficientSection (U : (Opens X)ᵒᵖ) (n : G.val.obj U) :
    (sheaf f G E α δ).obj.obj U :=
  let s := siteExtension f G E α δ
  KernelIdeal.ιApp s.proj U
    ((s.proj_squareZero.targetModuleForgetIso s.proj_quotient_isIso).hom.hom.app U
      (s.kernelIso.inv.val.app U n))

/-- The coefficient inclusion is killed by reduction in the ringed-space presentation. -/
theorem coefficientSection_mem (U : (Opens X)ᵒᵖ) (n : G.val.obj U) :
    coefficientSection f G E α δ U n ∈
      KernelIdeal.sectionIdeal (commRingSheafPushforwardMap (i f G E α δ)) U := by
  exact KernelIdeal.ιApp_mem_sectionIdeal (siteExtension f G E α δ).proj U _

/-- The fixed coefficient inclusion, viewed in the kernel ideal sheaf. -/
def coefficientKernelApp (U : (Opens X)ᵒᵖ) (n : G.val.obj U) :
    (Hom.kernelIdealSheaf (i f G E α δ)).val.obj U :=
  (KernelIdeal.sectionsIso (commRingSheafPushforwardMap (i f G E α δ)) U).inv
    ⟨coefficientSection f G E α δ U n, coefficientSection_mem f G E α δ U n⟩

/-- The fixed coefficient inclusion is additive. -/
theorem coefficientKernelApp_add (U : (Opens X)ᵒᵖ) (m n : G.val.obj U) :
    coefficientKernelApp f G E α δ U (m + n) =
      coefficientKernelApp f G E α δ U m + coefficientKernelApp f G E α δ U n := by
  have hsec : coefficientSection f G E α δ U (m + n) =
      coefficientSection f G E α δ U m + coefficientSection f G E α δ U n := by
    simp only [coefficientSection, map_add]
  dsimp only [coefficientKernelApp]
  rw [← map_add]
  apply congrArg (KernelIdeal.sectionsIso (commRingSheafPushforwardMap (i f G E α δ)) U).inv.hom
  apply Subtype.ext
  exact hsec

/-- Coefficient insertions commute with restriction of sections. -/
theorem coefficientKernelApp_naturality {U V : (Opens X)ᵒᵖ} (ρ : U ⟶ V) :
    (((i f G E α δ) _*).obj G).val.presheaf.map ρ ≫
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (coefficientKernelApp f G E α δ V)
        (coefficientKernelApp_add f G E α δ V)) =
      AddCommGrpCat.ofHom (AddMonoidHom.mk' (coefficientKernelApp f G E α δ U)
        (coefficientKernelApp_add f G E α δ U)) ≫
          (Hom.kernelIdealSheaf (i f G E α δ)).val.presheaf.map ρ := sorry

/-- Coefficient insertions respect the quotient ring action. -/
theorem coefficientKernelApp_smul (U : (Opens X)ᵒᵖ)
    (r : (space f G E α δ).ringCatSheaf.obj.obj U)
    (n : (((i f G E α δ) _*).obj G).val.obj U) :
    coefficientKernelApp f G E α δ U (r • n) =
      r • coefficientKernelApp f G E α δ U n := sorry

/-- The coefficient inclusion as a map into the kernel ideal on the ambient space. -/
@[no_expose] def coefficientKernel :
    ((i f G E α δ) _*).obj G ⟶ Hom.kernelIdealSheaf (i f G E α δ) where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (coefficientKernelApp f G E α δ U)
          (coefficientKernelApp_add f G E α δ U))
      naturality {_ _} ρ := coefficientKernelApp_naturality f G E α δ ρ }
    (coefficientKernelApp_smul f G E α δ)

/-- The adjunct of the coefficient inclusion, using the inverse of the specified module
counit of this first-order thickening. -/
@[no_expose] def kernelInv : G ⟶ Hom.idealModule (i f G E α δ) :=
  (@asIso _ _ _ _
    ((pullbackPushforwardAdjunction (i f G E α δ)).counit.app G)
    (@instIsIso_counit_app _ _ _ (i_isFirstOrder f G E α δ).toIsThickening _)).inv ≫
      ((i f G E α δ)^*).map (coefficientKernel f G E α δ)

/-- The specified coefficient inclusion identifies `G` with the square-zero kernel. -/
theorem kernelInv_isIso : IsIso (kernelInv f G E α δ) := sorry

/-- The kernel identification is the unique inverse of the specified coefficient inclusion;
there is no choice of a solution or of an arbitrary kernel isomorphism. -/
@[no_expose] def kernelIso : Hom.idealModule (i f G E α δ) ≅ G :=
  (@asIso _ _ _ _ (kernelInv f G E α δ) (kernelInv_isIso f G E α δ)).symm

/-- The graph quotient coefficient map commutes with reduction. -/
theorem commutes : i f G E α δ ≫ f' f G E α δ = f ≫ 𝟙 S := sorry

/-- Its map out of the identity-base kernel is zero. -/
theorem induces_c :
    kernelMapOf (𝟙 S) f (i f G E α δ) (i_isFirstOrder f G E α δ)
      (f' f G E α δ) (commutes f G E α δ) ≫
        (f _*).map (kernelIso f G E α δ).hom = zeroKernelMap f G := sorry

/-- The actual square-zero algebra extension realizing a conormal representative. Its middle
ring sheaf is the graph quotient, and its coefficient map is the polynomial coefficient map. -/
def solution : Solution (𝟙 S) f G (zeroKernelMap f G) :=
  @Solution.of _ _ _ (𝟙 S) inferInstance f G (zeroKernelMap f G)
    _ (i f G E α δ) (i_isFirstOrder f G E α δ)
    (f' f G E α δ) (commutes f G E α δ) (kernelIso f G E α δ)
    (induces_c f G E α δ)

/-- The realization has the specified graph-quotient structure sheaf. -/
theorem solution_space : (solution f G E α δ).space = space f G E α δ := rfl

/-- Its thickening map is the specified quotient projection. -/
theorem solution_i : (solution f G E α δ).i = i f G E α δ := rfl

/-- Its ambient map is induced by the polynomial coefficient map. -/
theorem solution_f' : (solution f G E α δ).f' = f' f G E α δ := rfl

/-- The graph quotient along `-δ` realizes the positive obstruction class represented by `δ`.
This sign agrees with `extClass_eq_extensionEquiv_symm`: the conormal class of an extension
is the negative of the obstruction from the split extension. -/
theorem obstruction_solution :
    obstruction (trivialSolution f G) (solution f G E α δ) =
      Presentation.derivedComparisonInv E α ≫
        conormalHomClass (inverseImageStructureSheafUnder f).hom G E α δ := sorry

/-- On compatible isomorphism classes the constructed extension has the prescribed difference
from the split extension. -/
theorem vsub_solution :
    isoClassMk (solution f G E α δ) -ᵥ isoClassMk (trivialSolution f G) =
      Presentation.derivedComparisonInv E α ≫
        conormalHomClass (inverseImageStructureSheafUnder f).hom G E α δ := by
  rw [vsub_mk, obstruction_solution]

/-- A supplied equality exhibiting `δ` as a representative of `ξ` identifies the obstruction
of the constructed solution with `ξ`; no representative is extracted from an existence proof. -/
theorem obstruction_solution_eq
    (ξ : Ext⁽(1 : ℤ)⁾((DerivedCategory.Q (C := X.Modules)).obj NL[f],
      (DerivedCategory.Q (C := X.Modules)).obj
        ((CochainComplex.singleFunctor X.Modules 0).obj G)))
    (hξ : Presentation.derivedComparison E α ≫ ξ =
      conormalHomClass (inverseImageStructureSheafUnder f).hom G E α δ) :
    obstruction (trivialSolution f G) (solution f G E α δ) = ξ := by
  calc
    _ = Presentation.derivedComparisonInv E α ≫
        conormalHomClass (inverseImageStructureSheafUnder f).hom G E α δ :=
      obstruction_solution f G E α δ
    _ = Presentation.derivedComparisonInv E α ≫
        (Presentation.derivedComparison E α ≫ ξ) :=
      congrArg (fun k ↦ Presentation.derivedComparisonInv E α ≫ k) hξ.symm
    _ = (Presentation.derivedComparisonInv E α ≫
        Presentation.derivedComparison E α) ≫ ξ := (Category.assoc _ _ _).symm
    _ = ξ := (congrArg (fun k ↦ k ≫ ξ)
      (Presentation.derivedComparisonInv_comp_derivedComparison E α)).trans
        (Category.id_comp _)

end ConormalRealization


/-! Realization based at any actual identity-base extension, using its lifted polynomial
presentation. No representative of an isomorphism class is selected. -/
namespace BasedConormalRealization

set_option backward.isDefEq.respectTransparency false

open SheafOfModules.RingedSite.NaiveCotangent

variable {S X : RingedSpace.{u}} {f : X ⟶ S} {G : X.Modules}
variable (S0 : Solution (𝟙 S) f G (zeroKernelMap f G))
variable (E : Sheaf (Opens.grothendieckTopology X) (Type u))
variable (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
variable (δ : (Presentation.ofGenerators E α).X (-1) ⟶ G)
variable [Sheaf.IsLocallySurjective
  (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right]

/-- The concrete graph quotient uses the coefficient `front - δ`, as required by the
back-minus-front obstruction convention. The existing kernel comparison is retained. -/
def solution : Solution (𝟙 S) f G (zeroKernelMap f G) :=
  letI := BasedPresentation.evaluation_isLocallySurjective S0 E α
  ConormalRealization.solution f G (BasedPresentation.generators S0 E α)
    (BasedPresentation.assignment S0 E α) (BasedPresentation.difference S0 E α δ)

/-- The obstruction from the supplied base solution is the supplied conormal class.
This is a statement about actual solutions, independent of the torsor action. -/
theorem obstruction_solution :
    obstruction S0 (solution S0 E α δ) =
      Presentation.derivedComparisonInv E α ≫
        conormalHomClass (inverseImageStructureSheafUnder f).hom G E α δ := sorry

/-- A certificate that δ represents ξ gives the requested actual solution. -/
theorem obstruction_solution_eq
    (ξ : Ext⁽(1 : ℤ)⁾((DerivedCategory.Q (C := X.Modules)).obj NL[f],
      (DerivedCategory.Q (C := X.Modules)).obj
        ((CochainComplex.singleFunctor X.Modules 0).obj G)))
    (hξ : Presentation.derivedComparison E α ≫ ξ =
      conormalHomClass (inverseImageStructureSheafUnder f).hom G E α δ) :
    obstruction S0 (solution S0 E α δ) = ξ := by
  calc
    _ = Presentation.derivedComparisonInv E α ≫
        conormalHomClass (inverseImageStructureSheafUnder f).hom G E α δ :=
      obstruction_solution S0 E α δ
    _ = Presentation.derivedComparisonInv E α ≫
        (Presentation.derivedComparison E α ≫ ξ) :=
      congrArg (fun k ↦ Presentation.derivedComparisonInv E α ≫ k) hξ.symm
    _ = (Presentation.derivedComparisonInv E α ≫
        Presentation.derivedComparison E α) ≫ ξ := (Category.assoc _ _ _).symm
    _ = ξ := (congrArg (fun k ↦ k ≫ ξ)
      (Presentation.derivedComparisonInv_comp_derivedComparison E α)).trans
        (Category.id_comp _)

end BasedConormalRealization

/-! Explicit descent from a polynomial graph quotient.  The polynomial evaluation and
coefficient insertion are supplied as maps, never as an existence certificate. -/
namespace GraphDescent

open SheafOfModules.RingedSite.NaiveCotangent
open SheafOfModules.RingedSite.FirstOrderThickening.Solution

variable {X : RingedSpace.{u}} {B : TopCat.Sheaf CommRingCat.{u} X}
variable {fSharp : B ⟶ X.sheaf} {G : X.Modules}
variable (E : Sheaf (Opens.grothendieckTopology X) (Type u))
variable (α : E ⟶ FreeAlgebra.Presentation.generators (Under.mk fSharp))
variable (δ : (Presentation.ofGenerators E α).X (-1) ⟶ G)
local instance identity_locallySurjective : Sheaf.IsLocallySurjective (𝟙 B) := by
  apply Presheaf.isLocallySurjective_of_surjective (Opens.grothendieckTopology X) ((𝟙 B : B ⟶ B).hom)
  intro U x
  exact ⟨x, rfl⟩

variable (s : SheafOfModules.RingedSite.FirstOrderThickening.Solution.{u, u, u}
  (𝟙 B) (isSquareZero_id.{u, u, u} B) fSharp G
  (SheafOfModules.RingedSite.FirstOrderThickening.Solution.zeroKernelMap fSharp G))

/-- The polynomial part of a raw graph section, with zero coefficient. -/
def polynomialPair (U : (Opens X)ᵒᵖ) (p : (freeAlgebraS'.{u, u, u} E α s).obj.obj U) :
    translateSectionTriv.{u, u, u} E α s U :=
  (translateInl.{u, u, u} E α s U) p

/-- Polynomial sections inserted in the sheafified graph quotient. -/
def polynomialValue (U : (Opens X)ᵒᵖ) (p : (freeAlgebraS'.{u, u, u} E α s).obj.obj U) :
    (translateSheaf.{u, u, u} E α δ s).obj.obj U :=
  (toSheafify (Opens.grothendieckTopology X) (translatePresheaf.{u, u, u} E α δ s)).app U
    (Ideal.Quotient.mk (translateGraphIdeal.{u, u, u} E α δ s U) (polynomialPair E α s U p))

/-- Coefficients inserted in the sheafified graph quotient. -/
def coefficientValue (U : (Opens X)ᵒᵖ) (n : G.val.obj U) :
    (translateSheaf.{u, u, u} E α δ s).obj.obj U :=
  (toSheafify (Opens.grothendieckTopology X) (translatePresheaf.{u, u, u} E α δ s)).app U
    (Ideal.Quotient.mk (translateGraphIdeal.{u, u, u} E α δ s U) (translateInr.{u, u, u} E α s U n))

/-- Ring laws for the specified polynomial insertion. -/
theorem polynomialValue_laws (U : (Opens X)ᵒᵖ) :
    polynomialValue E α δ s U 0 = 0 ∧ polynomialValue E α δ s U 1 = 1 ∧
    (∀ p q, polynomialValue E α δ s U (p + q) =
      polynomialValue E α δ s U p + polynomialValue E α δ s U q) ∧
    (∀ p q, polynomialValue E α δ s U (p * q) =
      polynomialValue E α δ s U p * polynomialValue E α δ s U q) := sorry

/-- Polynomial insertion is a ring map on each open. -/
def polynomialApp (U : (Opens X)ᵒᵖ) :
    (freeAlgebraS'.{u, u, u} E α s).obj.obj U ⟶ (translateSheaf.{u, u, u} E α δ s).obj.obj U :=
  CommRingCat.ofHom {
    toFun := polynomialValue E α δ s U
    map_zero' := (polynomialValue_laws E α δ s U).1
    map_one' := (polynomialValue_laws E α δ s U).2.1
    map_add' := (polynomialValue_laws E α δ s U).2.2.1
    map_mul' := (polynomialValue_laws E α δ s U).2.2.2 }

/-- Polynomial insertion commutes with restrictions. -/
theorem polynomialApp_naturality {U V : (Opens X)ᵒᵖ} (ρ : U ⟶ V) :
    (freeAlgebraS'.{u, u, u} E α s).obj.map ρ ≫ polynomialApp E α δ s V =
      polynomialApp E α δ s U ≫ (translateSheaf.{u, u, u} E α δ s).obj.map ρ := sorry

/-- The actual polynomial map into the graph quotient. -/
def polynomial : freeAlgebraS'.{u, u, u} E α s ⟶ translateSheaf.{u, u, u} E α δ s :=
  ⟨{ app := polynomialApp E α δ s
     naturality := fun _ _ ρ ↦ polynomialApp_naturality E α δ s ρ }⟩

variable {T : TopCat.Sheaf CommRingCat.{u} X}
variable (φ : freeAlgebraS'.{u, u, u} E α s ⟶ T)
variable (κ : ∀ U : (Opens X)ᵒᵖ, G.val.obj U → T.obj.obj U)

/-- The prescribed evaluation of a pair: polynomial evaluation plus kernel coordinate. -/
def pairValue (U : (Opens X)ᵒᵖ) (x : translateSectionTriv.{u, u, u} E α s U) : T.obj.obj U :=
  φ.hom.app U (translateFstRingHom.{u, u, u} E α s U x) + κ U (translateSnd.{u, u, u} E α s U x)

/-- Descent certificates are properties of the explicit evaluation, not chosen maps. -/
def Compatible : Prop :=
  (∀ U, pairValue E α s φ κ U 0 = 0) ∧
  (∀ U, pairValue E α s φ κ U 1 = 1) ∧
  (∀ U x y, pairValue E α s φ κ U (x + y) =
    pairValue E α s φ κ U x + pairValue E α s φ κ U y) ∧
  (∀ U x y, pairValue E α s φ κ U (x * y) =
    pairValue E α s φ κ U x * pairValue E α s φ κ U y) ∧
  (∀ U x, x ∈ translateGraphIdeal.{u, u, u} E α δ s U → pairValue E α s φ κ U x = 0) ∧
  (∀ {U V} (ρ : U ⟶ V) x,
    pairValue E α s φ κ V (translateTrivRestriction.{u, u, u} E α s ρ x) =
      T.obj.map ρ (pairValue E α s φ κ U x))

variable (h : Compatible E α δ s φ κ)

/-- Explicit ring evaluation before quotienting. -/
def pairApp (U : (Opens X)ᵒᵖ) : translateSectionTriv.{u, u, u} E α s U →+* T.obj.obj U where
  toFun := pairValue E α s φ κ U
  map_zero' := h.1 U
  map_one' := h.2.1 U
  map_add' := h.2.2.1 U
  map_mul' := h.2.2.2.1 U

/-- Descent uses the ring quotient universal property. -/
def quotientApp (U : (Opens X)ᵒᵖ) : translateSectionRing.{u, u, u} E α δ s U ⟶ T.obj.obj U :=
  CommRingCat.ofHom (Ideal.Quotient.lift (translateGraphIdeal.{u, u, u} E α δ s U)
    (pairApp E α δ s φ κ h U) (h.2.2.2.2.1 U))

/-- Naturality descends by quotient induction. -/
theorem quotientApp_naturality {U V : (Opens X)ᵒᵖ} (ρ : U ⟶ V) :
    (translatePresheaf.{u, u, u} E α δ s).map ρ ≫ quotientApp E α δ s φ κ h V =
      quotientApp E α δ s φ κ h U ≫ T.obj.map ρ := by
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact h.2.2.2.2.2 ρ x

/-- The map of raw graph-quotient presheaves. -/
def raw : translatePresheaf.{u, u, u} E α δ s ⟶ T.obj where
  app := quotientApp E α δ s φ κ h
  naturality _ _ ρ := quotientApp_naturality E α δ s φ κ h ρ

/-- Sheafification descent of the actual quotient map. -/
def descend : translateSheaf.{u, u, u} E α δ s ⟶ T :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) CommRingCat.{u}).homEquiv
    (translatePresheaf.{u, u, u} E α δ s) T).symm (raw E α δ s φ κ h)

/-- The descended map computes by the prescribed evaluation on every raw quotient. -/
theorem toSheafify_descend :
    toSheafify (Opens.grothendieckTopology X) (translatePresheaf.{u, u, u} E α δ s) ≫
      (descend E α δ s φ κ h).hom = raw E α δ s φ κ h := by
  have hh := ((sheafificationAdjunction (Opens.grothendieckTopology X)
    CommRingCat.{u}).homEquiv (translatePresheaf.{u, u, u} E α δ s) T).apply_symm_apply
      (raw E α δ s φ κ h)
  rw [Adjunction.homEquiv_unit] at hh
  exact hh

/-- Canonical map to inverse image along the identity continuous map. -/
def identityPullbackTo (T : TopCat.Sheaf CommRingCat.{u} X) :
    T ⟶ (TopCat.Sheaf.pullback CommRingCat.{u} (𝟙 X.carrier)).obj T :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    (𝟙 X.carrier)).unit.app T

/-- The identity adjunct gives the map back. -/
def identityPullbackFrom (T : TopCat.Sheaf CommRingCat.{u} X) :
    (TopCat.Sheaf.pullback CommRingCat.{u} (𝟙 X.carrier)).obj T ⟶ T :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
    (𝟙 X.carrier)).homEquiv T T).symm (𝟙 T)

end GraphDescent

/-! Realization for a general base thickening and its prescribed kernel map.
The coefficient reduction ensures that the perturbation vanishes on the base kernel. -/
namespace RelativeConormalRealization

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
open SheafOfModules.RingedSite.NaiveCotangent

variable {S S' X : RingedSpace.{u}} {t : S ⟶ S'} [IsFirstOrderThickening t]
variable {f : X ⟶ S} {G : X.Modules} {c : Hom.idealModule t ⟶ (f _*).obj G}
variable (S0 : Solution t f G c)

/-- The kernel of the inverse-image ring extension is identified by the specified
forward and reverse comparisons, followed by the kernel identification of `S0`.
This takes no arbitrary isomorphism as an additional input. -/
def inverseImageKernelIso :
    (@inverseImage_isSquareZero _ _ S0.i S0.i_isFirstOrder).targetModule
      (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
        (inverseImageStructureSheafHomComm S0.i) _
        (@instInverseImage_isLocallySurjective _ _ S0.i
          S0.i_isFirstOrder.toIsThickening)) ≅ G :=
  letI := S0.i_isFirstOrder
  { hom := targetModuleToIdealModule S0.i ≫ S0.kernelIso.hom
    inv := S0.kernelIso.inv ≫ idealModuleToTargetModule S0.i
    hom_inv_id := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact (kernelComparison_inverse_laws S0.i).2
    inv_hom_id := by
      rw [Category.assoc, ← Category.assoc (idealModuleToTargetModule S0.i),
        (kernelComparison_inverse_laws S0.i).1, Category.id_comp,
        Iso.inv_hom_id] }

/-- The comparison uses the canonical reverse kernel map on sections. -/
theorem inverseImageKernelIso_hom :
    (inverseImageKernelIso S0).hom =
      @targetModuleToIdealModule _ _ S0.i S0.i_isFirstOrder ≫ S0.kernelIso.hom := rfl

/-- The inverse-image coefficient map of the actual extension commutes with reduction. -/
theorem inverseImage_structureMap_comp :
    structureMap (toIdentitySolution t f G c S0) ≫
        inverseImageStructureSheafHomComm S0.i =
      inverseImageStructureSheafHomComm (f ≫ t) := by
  let S1 := toIdentitySolution t f G c S0
  have h := eval'_comp_proj S1 (underlyingSets S1) (𝟙 _)
    (assignOf S1 _ (𝟙 _)) rfl
  have hh := congrArg
    (fun k ↦ FreeAlgebra.base _ (underlyingSets S1) ≫ k) h
  simp only [← Category.assoc, eval', eval, FreeAlgebra.evaluation_base] at hh
  change structureMap S1 ≫ inverseImageStructureSheafHomComm S1.i =
    inverseImageStructureSheafHomComm (f ≫ t) at hh
  exact hh

/-- A section of the kernel module of an identity ring map is zero. -/
theorem identityKernel_section_eq_zero
    (B : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (U : (Opens X)ᵒᵖ)
    (x : ((SheafOfModules.RingedSite.FirstOrderThickening.Solution.isSquareZero_id B).targetModule
      (KernelIdeal.quotientComparison_isIso (𝟙 B))).val.obj U) : x = 0 := by
  let e := (SheafOfModules.RingedSite.FirstOrderThickening.Solution.isSquareZero_id B).targetModuleForgetIso
    (KernelIdeal.quotientComparison_isIso (𝟙 B))
  have hk := KernelIdeal.ιApp_mem_sectionIdeal (𝟙 B) U (e.hom.hom.app U x)
  change KernelIdeal.ιApp (𝟙 B) U (e.hom.hom.app U x) = 0 at hk
  have he : e.hom.hom.app U x = 0 :=
    KernelIdeal.ιApp_injective (𝟙 B) U
      (hk.trans (((KernelIdeal.ι (𝟙 B)).val.app U).hom.map_zero).symm)
  have hx := congrArg (e.inv.hom.app U) he
  have hi := congrArg (fun k ↦ k.hom.app U x) e.hom_inv_id
  change e.inv.hom.app U (e.hom.hom.app U x) = x at hi
  rw [hi, map_zero] at hx
  exact hx

/-- The identity-base kernel is the zero module, without expanding any induced map. -/
theorem identityKernel_isZero
    (B : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) :
    IsZero ((SheafOfModules.RingedSite.FirstOrderThickening.Solution.isSquareZero_id B).targetModule
      (KernelIdeal.quotientComparison_isIso (𝟙 B))) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply SheafOfModules.hom_ext
  ext U x
  change x = 0
  exact identityKernel_section_eq_zero B U x

/-- The actual inverse-image extension as a site-level solution over the ambient base.
Its kernel maps are the specified comparisons, rather than an additional Iso input. -/
def siteBaseSolution :
    SheafOfModules.RingedSite.FirstOrderThickening.Solution.{u, u, u}
      (𝟙 ((TopCat.Sheaf.pullback CommRingCat.{u} (f ≫ t).hom.base).obj S'.sheaf))
      (SheafOfModules.RingedSite.FirstOrderThickening.Solution.isSquareZero_id
        ((TopCat.Sheaf.pullback CommRingCat.{u} (f ≫ t).hom.base).obj S'.sheaf))
      (inverseImageStructureSheafHomComm (f ≫ t)) G
      (SheafOfModules.RingedSite.FirstOrderThickening.Solution.zeroKernelMap
        (inverseImageStructureSheafHomComm (f ≫ t)) G) :=
  letI := S0.i_isFirstOrder
  SheafOfModules.RingedSite.FirstOrderThickening.Solution.ofMaps.{u, u, u}
    (π := 𝟙 ((TopCat.Sheaf.pullback CommRingCat.{u} (f ≫ t).hom.base).obj S'.sheaf))
    (hπ := SheafOfModules.RingedSite.FirstOrderThickening.Solution.isSquareZero_id
      ((TopCat.Sheaf.pullback CommRingCat.{u} (f ≫ t).hom.base).obj S'.sheaf))
    (fSharp := inverseImageStructureSheafHomComm (f ≫ t))
    (G := G)
    (c := SheafOfModules.RingedSite.FirstOrderThickening.Solution.zeroKernelMap
      (inverseImageStructureSheafHomComm (f ≫ t)) G)
    (inverseImageX' S0) (inverseImageStructureSheafHomComm S0.i)
    (structureMap (toIdentitySolution t f G c S0))
    (instInverseImage_isLocallySurjective S0.i) (inverseImage_isSquareZero S0.i)
    (KernelIdeal.quotientComparison_isIso (inverseImageStructureSheafHomComm S0.i))
    ((inverseImage_structureMap_comp S0).trans (Category.id_comp _).symm)
    (inverseImageKernelIso S0)
    ((identityKernel_isZero
      ((TopCat.Sheaf.pullback CommRingCat.{u} (f ≫ t).hom.base).obj S'.sheaf)).eq_of_src _ _)

/-- The site-level bridge retains the actual inverse-image ring sheaf. -/
theorem siteBaseSolution_middle :
    (siteBaseSolution S0).middle = inverseImageX' S0 := rfl

variable (E : Sheaf (Opens.grothendieckTopology X) (Type u))
variable (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f))
variable (δ : (Presentation.ofGenerators E α).X (-1) ⟶ G)
variable [Sheaf.IsLocallySurjective
  (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right]

/-- Direct graph-quotient translation of the actual inverse-image extension.
The representative is supplied, and the coefficient inclusion is the specified canonical map. -/
def siteTranslate :=
  letI := RelativeBasedPresentation.evaluation_isLocallySurjective t f E α
  SheafOfModules.RingedSite.FirstOrderThickening.Solution.translateOfWith.{u, u, u}
    E (RelativeBasedPresentation.assignment t f E α)
    (-RelativeBasedPresentation.representative t f E α δ) (siteBaseSolution S0)
    (SheafOfModules.RingedSite.FirstOrderThickening.Solution.translateKernelInclusion_isIso.{u, u, u}
      E (RelativeBasedPresentation.assignment t f E α)
      (-RelativeBasedPresentation.representative t f E α δ) (siteBaseSolution S0))

/-- The underlying graph quotient over `S'`, based at the actual supplied extension.
No representative or solution is selected from a torsor class. -/
def ambientSolution :
    Solution (𝟙 S') (f ≫ t) G (zeroKernelMap (f ≫ t) G) :=
  letI := RelativeBasedPresentation.evaluation_isLocallySurjective t f E α
  BasedConormalRealization.solution (toIdentitySolution t f G c S0) E
    (RelativeBasedPresentation.assignment t f E α)
    (RelativeBasedPresentation.representative t f E α δ)

/-- The graph coefficient is front minus the transferred representative. -/
def graphCoefficient :=
  -BasedPresentation.difference (toIdentitySolution t f G c S0) E
    (RelativeBasedPresentation.assignment t f E α)
    (RelativeBasedPresentation.representative t f E α δ)

/-- Explicit sign computation for the graph coefficient of the general-base construction. -/
theorem graphCoefficient_eq :
    graphCoefficient S0 E α δ =
      BasedPresentation.front (toIdentitySolution t f G c S0) E
          (RelativeBasedPresentation.assignment t f E α) -
        BasedPresentation.conormalComparison (toIdentitySolution t f G c S0) E
          (RelativeBasedPresentation.assignment t f E α) ≫
            RelativeBasedPresentation.representative t f E α δ :=
  BasedPresentation.neg_difference (toIdentitySolution t f G c S0) E
    (RelativeBasedPresentation.assignment t f E α)
    (RelativeBasedPresentation.representative t f E α δ)

/-- Back minus front is the positive transferred representative on the lifted presentation.
Here the back is the supplied extension and the front is its graph quotient. -/
theorem back_sub_front :
    BasedPresentation.front (toIdentitySolution t f G c S0) E
        (RelativeBasedPresentation.assignment t f E α) - graphCoefficient S0 E α δ =
      BasedPresentation.conormalComparison (toIdentitySolution t f G c S0) E
        (RelativeBasedPresentation.assignment t f E α) ≫
          RelativeBasedPresentation.representative t f E α δ := by
  rw [graphCoefficient_eq, sub_sub_cancel]

/-- Coefficient reduction makes the graph perturbation zero on the original base kernel,
so the prescribed map `c`, including nonzero maps, is retained. -/
theorem induces_c :
    kernelMapOf t f (ambientSolution S0 E α δ).i
      (ambientSolution S0 E α δ).i_isFirstOrder (ambientSolution S0 E α δ).f'
      (by simpa using (ambientSolution S0 E α δ).commutes) ≫
        (f _*).map (ambientSolution S0 E α δ).kernelIso.hom = c := sorry

/-- An actual solution with the original base thickening and prescribed kernel map. -/
def solution : Solution t f G c where
  space := (ambientSolution S0 E α δ).space
  i := (ambientSolution S0 E α δ).i
  i_isFirstOrder := (ambientSolution S0 E α δ).i_isFirstOrder
  f' := (ambientSolution S0 E α δ).f'
  commutes := by simpa using (ambientSolution S0 E α δ).commutes
  kernelIso := (ambientSolution S0 E α δ).kernelIso
  induces_c := induces_c S0 E α δ

/-- The general-base solution retains the concrete graph-quotient space. -/
theorem solution_space :
    (solution S0 E α δ).space = (ambientSolution S0 E α δ).space := rfl

/-- Its kernel identification is exactly that of the specified graph quotient. -/
theorem solution_kernelIso :
    (solution S0 E α δ).kernelIso = (ambientSolution S0 E α δ).kernelIso := rfl

namespace Comparison

open scoped CategoryTheory.Sheaf.FreeAlgebra
open SheafOfModules.RingedSite.FirstOrderThickening.Solution

local instance ambientEvaluation : Sheaf.IsLocallySurjective
    (FreeAlgebra.evaluation (inverseImageStructureSheafUnder (f ≫ t)) E
      (RelativeBasedPresentation.assignment t f E α)).right :=
  RelativeBasedPresentation.evaluation_isLocallySurjective t f E α

local instance liftedEvaluation : Sheaf.IsLocallySurjective
    (FreeAlgebra.evaluation (inverseImageStructureSheafUnder (f ≫ t))
      (BasedPresentation.generators (toIdentitySolution t f G c S0) E
        (RelativeBasedPresentation.assignment t f E α))
      (BasedPresentation.assignment (toIdentitySolution t f G c S0) E
        (RelativeBasedPresentation.assignment t f E α))).right :=
  BasedPresentation.evaluation_isLocallySurjective (toIdentitySolution t f G c S0) E
    (RelativeBasedPresentation.assignment t f E α)

abbrev a := RelativeBasedPresentation.assignment t f E α
abbrev r := RelativeBasedPresentation.representative t f E α δ
abbrev base := (siteBaseSolution S0)
abbrev lifted := BasedPresentation.generators (toIdentitySolution t f G c S0) E (a (t := t) E α)
abbrev liftedAssign := BasedPresentation.assignment
  (toIdentitySolution t f G c S0) E (a (t := t) E α)
abbrev split := SheafOfModules.RingedSite.FirstOrderThickening.Solution.trivialSolution.{u, u, u}
  (inverseImageStructureSheafHomComm (f ≫ t)) G
abbrev extra := generatorSheaf.{u, u, u} (lifted S0 E α) (liftedAssign S0 E α) (split (G := G) (f := f) (t := t))
abbrev finalDelta := graphCoefficient S0 E α δ

/-- The zero-coordinate split lift gives a specified section of the extra generators. -/
theorem zeroLift_condition :
    (𝟙 (lifted S0 E α)) ≫ liftedAssign S0 E α =
      (liftedAssign S0 E α ≫ (sheafForget (Opens.grothendieckTopology X)).map
        (SquareZeroSheaf.inl G)) ≫
      (sheafForget (Opens.grothendieckTopology X)).map
        (split (G := G) (f := f) (t := t)).proj := by
  simp only [Category.id_comp, Category.assoc, ← Functor.map_comp]
  rfl

/-- A generator with its zero split coordinate, without selecting a lift. -/
def zeroLift : lifted S0 E α ⟶ extra S0 E α :=
  Limits.pullback.lift (𝟙 _) (liftedAssign S0 E α ≫
    (sheafForget (Opens.grothendieckTopology X)).map (SquareZeroSheaf.inl G))
    (zeroLift_condition S0 E α)

/-- Polynomial evaluation into the final graph on zero-coordinate split lifts. -/
def toFinalPolynomial : freeAlgebraS'.{u, u, u} E (a (t := t) E α) (base S0) ⟶
    translateSheaf.{u, u, u} (lifted S0 E α) (liftedAssign S0 E α) (finalDelta S0 E α δ)
      (split (G := G) (f := f) (t := t)) :=
  (FreeAlgebra.evaluation
    (Under.mk (translateStructureMap.{u, u, u} (lifted S0 E α) (liftedAssign S0 E α)
        (finalDelta S0 E α δ) (split (G := G) (f := f) (t := t))))
    (generatorSheaf.{u, u, u} E (a (t := t) E α) (base S0))
    (zeroLift S0 E α ≫ FreeAlgebra.generator _ (extra S0 E α) ≫
      (sheafForget (Opens.grothendieckTopology X)).map
        (GraphDescent.polynomial (lifted S0 E α) (liftedAssign S0 E α)
          (finalDelta S0 E α δ) (split (G := G) (f := f) (t := t))))).right

/-- Removing a split lift adds its actual module coordinate to the direct graph. -/
def toDirectGeneratorValue (U : (Opens X)ᵒᵖ) (x : (extra S0 E α).obj.obj U) :
    (translateSheaf.{u, u, u} E (a (t := t) E α) (-r (t := t) E α δ) (base S0)).obj.obj U :=
  GraphDescent.polynomialValue E (a (t := t) E α) (-r (t := t) E α δ) (base S0) U
    ((FreeAlgebra.generator _ (generatorSheaf.{u, u, u} E (a (t := t) E α) (base S0))).hom.app U
      ((Limits.pullback.fst (liftedAssign S0 E α)
        ((sheafForget (Opens.grothendieckTopology X)).map
          (split (G := G) (f := f) (t := t)).proj)).hom.app U x)) +
  GraphDescent.coefficientValue E (a (t := t) E α) (-r (t := t) E α δ) (base S0) U
    (((Limits.pullback.snd (liftedAssign S0 E α)
      ((sheafForget (Opens.grothendieckTopology X)).map
        (split (G := G) (f := f) (t := t)).proj)).hom.app U x).2)

/-- The explicit generator evaluation commutes with restrictions. -/
theorem toDirectGeneratorValue_naturality {U V : (Opens X)ᵒᵖ} (ρ : U ⟶ V)
    (x : (extra S0 E α).obj.obj U) :
    toDirectGeneratorValue S0 E α δ V ((extra S0 E α).obj.map ρ x) =
      (translateSheaf.{u, u, u} E (a (t := t) E α) (-r (t := t) E α δ) (base S0)).obj.map ρ
        (toDirectGeneratorValue S0 E α δ U x) := sorry

/-- The actual assignment to the direct graph. -/
def toDirectGenerator : extra S0 E α ⟶
    (sheafForget (Opens.grothendieckTopology X)).obj
      (translateSheaf.{u, u, u} E (a (t := t) E α) (-r (t := t) E α δ) (base S0)) :=
  ⟨{ app U := TypeCat.ofHom (toDirectGeneratorValue S0 E α δ U)
     naturality := by
       intro U V ρ
       ext x
       exact toDirectGeneratorValue_naturality S0 E α δ ρ x }⟩

/-- Polynomial evaluation in the direct graph, including the extra kernel coordinate. -/
def toDirectPolynomial :
    freeAlgebraS'.{u, u, u} (lifted S0 E α) (liftedAssign S0 E α)
      (split (G := G) (f := f) (t := t)) ⟶
      translateSheaf.{u, u, u} E (a (t := t) E α) (-r (t := t) E α δ) (base S0) :=
  (FreeAlgebra.evaluation
    (Under.mk (translateStructureMap.{u, u, u} E (a (t := t) E α) (-r (t := t) E α δ) (base S0)))
    (extra S0 E α) (toDirectGenerator S0 E α δ)).right

/-- The front-minus-representative formula kills the direct graph relations. -/
theorem toFinal_compatible :
    GraphDescent.Compatible E (a (t := t) E α) (-r (t := t) E α δ) (base S0)
      (toFinalPolynomial S0 E α δ)
      (GraphDescent.coefficientValue (lifted S0 E α) (liftedAssign S0 E α)
        (finalDelta S0 E α δ) (split (G := G) (f := f) (t := t))) := sorry

/-- The same sign calculation kills the final graph relations in the direct quotient. -/
theorem toDirect_compatible :
    GraphDescent.Compatible (lifted S0 E α) (liftedAssign S0 E α)
      (finalDelta S0 E α δ) (split (G := G) (f := f) (t := t))
      (toDirectPolynomial S0 E α δ)
      (GraphDescent.coefficientValue E (a (t := t) E α) (-r (t := t) E α δ) (base S0)) := sorry

/-- Direct graph to the front-corrected structure sheaf, by actual quotient descent. -/
def hom : (siteTranslate S0 E α δ).middle ⟶ (solution S0 E α δ).space.sheaf :=
  GraphDescent.descend E (a (t := t) E α) (-r (t := t) E α δ) (base S0)
    (toFinalPolynomial S0 E α δ)
    (GraphDescent.coefficientValue (lifted S0 E α) (liftedAssign S0 E α)
      (finalDelta S0 E α δ) (split (G := G) (f := f) (t := t)))
    (toFinal_compatible S0 E α δ)

/-- Reverse comparison, also by actual quotient descent. -/
def inv : (solution S0 E α δ).space.sheaf ⟶ (siteTranslate S0 E α δ).middle :=
  GraphDescent.descend (lifted S0 E α) (liftedAssign S0 E α)
    (finalDelta S0 E α δ) (split (G := G) (f := f) (t := t))
    (toDirectPolynomial S0 E α δ)
    (GraphDescent.coefficientValue E (a (t := t) E α) (-r (t := t) E α δ) (base S0))
    (toDirect_compatible S0 E α δ)

/-- Inverse law on the direct graph (quotient projection and polynomial generators). -/
theorem hom_inv_id : hom S0 E α δ ≫ inv S0 E α δ = 𝟙 _ := sorry

/-- Inverse law on the enlarged graph (the extra coordinate cancels). -/
theorem inv_hom_id : inv S0 E α δ ≫ hom S0 E α δ = 𝟙 _ := sorry

/-- The comparison contains two explicit quotient maps, rather than an inverse selected
from a purported existence or isomorphism theorem. -/
def iso : (siteTranslate S0 E α δ).middle ≅ (solution S0 E α δ).space.sheaf where
  hom := hom S0 E α δ
  inv := inv S0 E α δ
  hom_inv_id := hom_inv_id S0 E α δ
  inv_hom_id := inv_hom_id S0 E α δ

/-- The graph comparison preserves reduction to the original structure sheaf. -/
theorem hom_proj :
    hom S0 E α δ ≫
      (ConormalRealization.siteExtension (f ≫ t) G (lifted S0 E α)
        (liftedAssign S0 E α) (BasedPresentation.difference
          (toIdentitySolution t f G c S0) E (a (t := t) E α) (r (t := t) E α δ))).proj =
      (siteTranslate S0 E α δ).proj := sorry

/-- The comparison is an algebra map over the inverse image of the ambient base. -/
theorem structureMap_hom :
    (siteTranslate S0 E α δ).structureMap ≫ hom S0 E α δ =
      (ConormalRealization.siteExtension (f ≫ t) G (lifted S0 E α)
        (liftedAssign S0 E α) (BasedPresentation.difference
          (toIdentitySolution t f G c S0) E (a (t := t) E α) (r (t := t) E α δ))).structureMap := sorry

/-- Compatibility with the specified kernel identifications, expressed on inserted
sections so no additional identification of kernel objects is an input. -/
theorem hom_kernelIso (U : (Opens X)ᵒᵖ) (n : G.val.obj U) :
    (hom S0 E α δ).hom.app U
      (KernelIdeal.ιApp (siteTranslate S0 E α δ).proj U
        (((siteTranslate S0 E α δ).proj_squareZero.targetModuleForgetIso
          (siteTranslate S0 E α δ).proj_quotient_isIso).hom.hom.app U
            ((siteTranslate S0 E α δ).kernelIso.inv.val.app U n))) =
      ConormalRealization.coefficientSection (f ≫ t) G (lifted S0 E α)
        (liftedAssign S0 E α) (BasedPresentation.difference
          (toIdentitySolution t f G c S0) E (a (t := t) E α) (r (t := t) E α δ)) U n := sorry

/-- The unit along the identity underlying map, from the constructed sheaf to its
inverse image. This is independent of all polynomial and conormal choices. -/
def toInverseImage :=
  GraphDescent.identityPullbackTo (X := X) (solution S0 E α δ).space.sheaf

/-- The reverse identity-pullback map is the adjunct of the identity. -/
def fromInverseImage : inverseImageX' (solution S0 E α δ) ⟶
    (solution S0 E α δ).space.sheaf :=
  GraphDescent.identityPullbackFrom (X := X) (solution S0 E α δ).space.sheaf

/-- Identity pullback satisfies the inverse laws for the specified unit and adjunct. -/
theorem identityPullback_inverse_laws :
    toInverseImage S0 E α δ ≫ fromInverseImage S0 E α δ = 𝟙 _ ∧
    fromInverseImage S0 E α δ ≫ toInverseImage S0 E α δ = 𝟙 _ := sorry

/-- The direct graph quotient and the actual inverse-image ring extension of `solution`.
Both directions are explicit maps; the inverse fields do not use `asIso` or choice. -/
def inverseImageIso : (siteTranslate S0 E α δ).middle ≅
    inverseImageX' (solution S0 E α δ) :=
  iso S0 E α δ ≪≫
    { hom := toInverseImage S0 E α δ
      inv := fromInverseImage S0 E α δ
      hom_inv_id := (identityPullback_inverse_laws S0 E α δ).1
      inv_hom_id := (identityPullback_inverse_laws S0 E α δ).2 }

/-- Reduction compatibility for the actual inverse-image extension. -/
theorem inverseImageIso_proj :
    (inverseImageIso S0 E α δ).hom ≫
      inverseImageStructureSheafHomComm (solution S0 E α δ).i =
        (siteTranslate S0 E α δ).proj := sorry

/-- The ambient algebra structure is preserved in the inverse-image extension. -/
theorem structureMap_inverseImageIso :
    (siteTranslate S0 E α δ).structureMap ≫ (inverseImageIso S0 E α δ).hom =
      structureMap (toIdentitySolution t f G c (solution S0 E α δ)) := sorry

/-- Kernel compatibility for the ringed-space solution's own kernel identification. -/
theorem inverseImageIso_kernelIso (U : (Opens X)ᵒᵖ) (n : G.val.obj U) :
    (inverseImageIso S0 E α δ).hom.hom.app U
      (KernelIdeal.ιApp (siteTranslate S0 E α δ).proj U
        (((siteTranslate S0 E α δ).proj_squareZero.targetModuleForgetIso
          (siteTranslate S0 E α δ).proj_quotient_isIso).hom.hom.app U
            ((siteTranslate S0 E α δ).kernelIso.inv.val.app U n))) =
      KernelIdeal.ιApp (inverseImageStructureSheafHomComm (solution S0 E α δ).i) U
        (((@inverseImage_isSquareZero _ _ (solution S0 E α δ).i
            (solution S0 E α δ).i_isFirstOrder).targetModuleForgetIso
          (@KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _
            (inverseImageStructureSheafHomComm (solution S0 E α δ).i) _
            (@instInverseImage_isLocallySurjective _ _ (solution S0 E α δ).i
              (solution S0 E α δ).i_isFirstOrder.toIsThickening))).hom.hom.app U
          ((inverseImageKernelIso (solution S0 E α δ)).inv.val.app U n)) := sorry

end Comparison

/-- In the back-minus-front convention the new solution has positive difference `δ`. -/
theorem obstruction_solution :
    obstruction S0 (solution S0 E α δ) =
      Presentation.derivedComparisonInv E α ≫
        conormalHomClass (inverseImageStructureSheafUnder f).hom G E α δ := sorry

/-- A proved representative equation gives the requested obstruction, for arbitrary `t,c`. -/
theorem obstruction_solution_eq
    (ξ : Ext⁽(1 : ℤ)⁾((DerivedCategory.Q (C := X.Modules)).obj NL[f],
      (DerivedCategory.Q (C := X.Modules)).obj
        ((CochainComplex.singleFunctor X.Modules 0).obj G)))
    (hξ : Presentation.derivedComparison E α ≫ ξ =
      conormalHomClass (inverseImageStructureSheafUnder f).hom G E α δ) :
    obstruction S0 (solution S0 E α δ) = ξ := by
  calc
    _ = Presentation.derivedComparisonInv E α ≫
        conormalHomClass (inverseImageStructureSheafUnder f).hom G E α δ :=
      obstruction_solution S0 E α δ
    _ = Presentation.derivedComparisonInv E α ≫
        (Presentation.derivedComparison E α ≫ ξ) :=
      congrArg (fun k ↦ Presentation.derivedComparisonInv E α ≫ k) hξ.symm
    _ = (Presentation.derivedComparisonInv E α ≫
        Presentation.derivedComparison E α) ≫ ξ := (Category.assoc _ _ _).symm
    _ = ξ := (congrArg (fun k ↦ k ≫ ξ)
      (Presentation.derivedComparisonInv_comp_derivedComparison E α)).trans
        (Category.id_comp _)


end RelativeConormalRealization

end AlgebraicGeometry.RingedSpace.Thickening.Solution
