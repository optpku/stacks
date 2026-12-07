module
import Mathlib.Tactic.NoncommRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.Conormal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent.ExtZero
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SpacesPullback
@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Thickening
open scoped AlgebraicGeometry.AlgebraicSpace DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Thickening
namespace FlatLift

variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}
variable {t : Y ⟶ Y'} [IsFirstOrderThickening t] {f : X ⟶ Y} [Flat f]

/-- The identity filling of the identity cube has commuting square `L.i ≫ 𝟙 = 𝟙 ≫ L.i`. -/
theorem id_comm_thickening (L : FlatLift t f) :
    L.i ≫ 𝟙 L.space = 𝟙 X ≫ L.i := by simp

/-- The identity algebra map of a flat lift, as `(𝟙_{X'})^♯` on `X_spaces,étale`. -/
def idAlgebraMap (L : FlatLift t f) :
    inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i :=
  structureMap_transported L.i L.i (𝟙 X) (𝟙 L.space) (id_comm_thickening L)

/-- A reducing-to-identity automorphism fills the identity cube. -/
theorem autoAlgebraMap_comm_thickening {L : FlatLift t f} (φ : ReduceIdAuto L) :
    L.i ≫ φ.hom = 𝟙 X ≫ L.i := by simpa using φ.restrict

/-- Identity-cube algebra map of a reducing-to-identity automorphism. -/
def autoAlgebraMap {L : FlatLift t f} (φ : ReduceIdAuto L) :
    inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i :=
  structureMap_transported L.i L.i (𝟙 X) φ.hom (autoAlgebraMap_comm_thickening φ)

/-- The identity filling commutes with the structure-sheaf square. -/
theorem idAlgebraMap_commutes (L : FlatLift t f) :
    structureMap_commutes L.i L.i (𝟙 X) (idAlgebraMap L) := sorry

/-- The identity filling is an `𝒪_{Y'}`-algebra map. -/
theorem idAlgebraMap_isAlgebra (L : FlatLift t f) :
    isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) (idAlgebraMap L) :=
  sorry

/-- The identity-cube algebra map of a reducing-to-identity automorphism commutes
with the structure-sheaf square. -/
theorem autoAlgebraMap_commutes {L : FlatLift t f} (φ : ReduceIdAuto L) :
    structureMap_commutes L.i L.i (𝟙 X) (autoAlgebraMap φ) := sorry

/-- The identity-cube algebra map of a reducing-to-identity automorphism is an
`𝒪_{Y'}`-algebra map. -/
theorem autoAlgebraMap_isAlgebra {L : FlatLift t f} (φ : ReduceIdAuto L) :
    isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) (autoAlgebraMap φ) :=
  sorry

/-- The inverse-image form of `α - (𝟙_{X'})^♯` on `X_spaces,étale`. -/
def algebraMapAddDiff {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i) :
    (Hom.Deformation.forgetSpacesRing X).obj (inverseImageClosedStructureSheaf (𝟙 X) L.i) ⟶
      (Hom.Deformation.forgetSpacesRing X).obj (closedStructureSheaf L.i) :=
  (Hom.Deformation.forgetSpacesRing X).map α - (Hom.Deformation.forgetSpacesRing X).map (idAlgebraMap L)

/-- `algebraMapAddDiff` is the additive difference of `α` and the identity filling. -/
theorem algebraMapAddDiff_eq {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i) :
    algebraMapAddDiff α =
      (Hom.Deformation.forgetSpacesRing X).map α - (Hom.Deformation.forgetSpacesRing X).map (idAlgebraMap L) :=
  rfl

/-- The structure square makes the additive difference land in the reduction kernel. -/
theorem algebraMapAddDiff_comp_projection {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α) :
    algebraMapAddDiff α ≫ CanonicalKernel.projection L = 0 := by
  have h : α ≫ closedStructureSheaf_structureMap L.i =
      idAlgebraMap L ≫ closedStructureSheaf_structureMap L.i :=
    hα.trans (idAlgebraMap_commutes L).symm
  simp only [algebraMapAddDiff, CanonicalKernel.projection, Preadditive.sub_comp,
    ← Functor.map_comp, h, sub_self]

/-- Factorization of `α - id` through `Ker(i^♯)`. -/
def algebraMapDiffKernel {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α) :
    (Hom.Deformation.forgetSpacesRing X).obj (inverseImageClosedStructureSheaf (𝟙 X) L.i) ⟶
      kernel ((Hom.Deformation.forgetSpacesRing X).map (closedStructureSheaf_structureMap L.i)) :=
  kernel.lift ((Hom.Deformation.forgetSpacesRing X).map (closedStructureSheaf_structureMap L.i))
    (algebraMapAddDiff α) (algebraMapAddDiff_comp_projection α hα)

/-- `algebraMapDiffKernel` is the kernel lift of `algebraMapAddDiff`. -/
theorem algebraMapDiffKernel_eq {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α) :
    algebraMapDiffKernel α hα ≫
      kernel.ι ((Hom.Deformation.forgetSpacesRing X).map (closedStructureSheaf_structureMap L.i)) =
      algebraMapAddDiff α := by
  exact kernel.lift_ι _ _ _

/-- Reduction to the actual additive structure sheaf on the small étale site.
No sectionwise surjectivity is assumed. -/
def structureReduction (L : FlatLift t f) :
    (EtaleAdditive.restriction X).obj
        ((Hom.Deformation.forgetSpacesRing X).obj (inverseImageClosedStructureSheaf (𝟙 X) L.i)) ⟶
      (sheafCompose (smallEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf X) :=
  (EtaleAdditive.restriction X).map ((Hom.Deformation.forgetSpacesRing X).map
      (idAlgebraMap L ≫ closedStructureSheaf_structureMap L.i)) ≫
    (((EtaleAdditive.continuousComposeIso (smallEtaleToSpaces X)
      (forget₂ RingCat AddCommGrpCat.{u}) (smallEtaleTopology X)
      (spacesEtaleTopology X)).symm.app (spacesStructureSheaf X))).hom ≫
    (sheafCompose (smallEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).map
      ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app (structureSheaf X))

/-- The identity filling identifies the reduction with the actual closed reduction. -/
theorem structureReduction_closedReduction (L : FlatLift t f) :
    structureReduction L =
      (EtaleAdditive.restriction X).map
        ((Hom.Deformation.forgetSpacesRing X).map (idAlgebraMap L)) ≫
          Hom.Deformation.smallClosedReduction L.i := by
  simp only [structureReduction, Hom.Deformation.smallClosedReduction,
    Hom.Deformation.restrictStructureAddIso, Functor.map_comp, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  rfl

/-- A section of the actual reduction kernel is killed by closed reduction
once transported along the specified identity filling. -/
theorem structureReduction_kernel_closedReduction (L : FlatLift t f) :
    (kernel.ι (structureReduction L) ≫
      (EtaleAdditive.restriction X).map
        ((Hom.Deformation.forgetSpacesRing X).map (idAlgebraMap L))) ≫
          Hom.Deformation.smallClosedReduction L.i = 0 := by
  rw [Category.assoc, ← structureReduction_closedReduction]
  exact kernel.condition _

/-- The map from the actual reduction kernel to the restricted closed kernel.
It is a kernel lift followed by the inverse of restriction's kernel comparison. -/
def structureReductionKernelToClosed (L : FlatLift t f) :
    kernel (structureReduction L) ⟶ CanonicalKernel.restrictedKernel L :=
  kernel.lift ((EtaleAdditive.restriction X).map (CanonicalKernel.projection L))
    (kernel.ι (structureReduction L) ≫
      (EtaleAdditive.restriction X).map
        ((Hom.Deformation.forgetSpacesRing X).map (idAlgebraMap L)))
    (by
      apply (cancel_mono (Hom.Deformation.restrictStructureAddIso X).hom).1
      simpa only [Category.assoc, Hom.Deformation.smallClosedReduction,
        CanonicalKernel.projection, zero_comp] using
          structureReduction_kernel_closedReduction L) ≫
    (@PreservesKernel.iso _ _ _ _ _ _ (EtaleAdditive.restriction X)
      ⟨fun _ _ ↦ rfl⟩ _ _ (CanonicalKernel.projection L) _ _
      (CanonicalKernel.preservesProjectionKernel L)).inv

/-- The kernel comparison preserves the actual ambient value after identity transport. -/
theorem structureReductionKernelToClosed_inclusion (L : FlatLift t f) :
    structureReductionKernelToClosed L ≫
      (EtaleAdditive.restriction X).map (kernel.ι (CanonicalKernel.projection L)) =
    kernel.ι (structureReduction L) ≫
      (EtaleAdditive.restriction X).map
        ((Hom.Deformation.forgetSpacesRing X).map (idAlgebraMap L)) := by
  simp only [structureReductionKernelToClosed, Category.assoc,
    @PreservesKernel.iso_inv_ι _ _ _ _ _ _ (EtaleAdditive.restriction X)
      ⟨fun _ _ ↦ rfl⟩ _ _ (CanonicalKernel.projection L) _ _
      (CanonicalKernel.preservesProjectionKernel L), kernel.lift_ι]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- Every actual reduction-kernel section, transported by the identity filling,
locally is a finite sum of the fixed base conormal generators. -/
theorem structureReduction_kernel_locally_sum (L : FlatLift t f)
    (U : smallEtaleSite X)
    (z : (kernel (structureReduction L)).obj.obj (Opposite.op U)) :
    ∃ R : Presieve U, Sieve.generate R ∈ (smallEtaleTopology X) U ∧
      ∀ {V : smallEtaleSite X} (g : V ⟶ U), R g →
        AlgebraicGeometry.IsAffine V.left.left ∧
        ∃ (n : ℕ)
          (r : Fin n → (closedStructureSheaf L.i).obj.obj
            ((smallEtaleToSpaces X).op.obj (Opposite.op V)))
          (m : Fin n → (CanonicalKernel.baseConormalInverseImage
            (t := t) (f := f)).val.obj (Opposite.op V)),
          ((EtaleAdditive.restriction X).map
            ((Hom.Deformation.forgetSpacesRing X).map (idAlgebraMap L))).hom.app
              (Opposite.op V)
              ((kernel.ι (structureReduction L)).hom.app (Opposite.op V)
                ((kernel (structureReduction L)).obj.map g.op z)) =
              ∑ j, CanonicalKernel.ambientProduct L (Opposite.op V) (r j)
                (CanonicalKernel.baseGenerator (Opposite.op V) (m j)) := by
  obtain ⟨R, hR, h⟩ := CanonicalKernel.kernel_locally_sum L U
    ((structureReductionKernelToClosed L).hom.app (Opposite.op U) z)
  refine ⟨R, hR, fun g hg ↦ ?_⟩
  obtain ⟨hV, n, r, m, hm⟩ := h g hg
  refine ⟨hV, n, r, m, ?_⟩
  have hn := congrArg (fun k ↦ k z)
    ((structureReductionKernelToClosed L).hom.naturality g.op)
  change (structureReductionKernelToClosed L).hom.app (Opposite.op _) 
      ((kernel (structureReduction L)).obj.map g.op z) =
    (CanonicalKernel.restrictedKernel L).obj.map g.op
      ((structureReductionKernelToClosed L).hom.app (Opposite.op U) z) at hn
  rw [← hn] at hm
  have he := congrArg (fun k ↦ k.hom.app (Opposite.op _) 
    ((kernel (structureReduction L)).obj.map g.op z))
      (structureReductionKernelToClosed_inclusion L)
  exact he.symm.trans hm

/-- The specified comparison from the cokernel of the reduction kernel. -/
def structureReductionQuotient (L : FlatLift t f) :
    cokernel (kernel.ι (structureReduction L)) ⟶
      (sheafCompose (smallEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf X) :=
  cokernel.desc (kernel.ι (structureReduction L)) (structureReduction L)
    (kernel.condition _)

/-- The reduction is a quotient as a sheaf map; it need not be surjective on
sections of an arbitrary site object. This certifies only the specified comparison. -/
theorem structureReductionQuotient_isIso (L : FlatLift t f) :
    IsIso (structureReductionQuotient L) := by
  letI := isFirstOrderThickening L
  letI : IsIso (idAlgebraMap L) :=
    structureMap_transported_id_isIso L.i (id_comm_thickening L)
  letI := Hom.Deformation.thickeningStructureMap_locallySurjective L.i
  letI := Hom.Deformation.restrictRingMap_locallySurjective X (closedStructureSheaf_structureMap L.i)
  haveI : Epi (Hom.Deformation.smallClosedReduction L.i) := by
    dsimp [Hom.Deformation.smallClosedReduction]
    infer_instance
  haveI : Epi (structureReduction L) := by
    rw [structureReduction_closedReduction]
    infer_instance
  change IsIso (Abelian.factorThruCoimage (structureReduction L))
  infer_instance

/-- The difference, valued in the actual flat conormal comparison. -/
def algebraMapDifference {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α) :
    (EtaleAdditive.restriction X).obj
        ((Hom.Deformation.forgetSpacesRing X).obj (inverseImageClosedStructureSheaf (𝟙 X) L.i)) ⟶
      (SheafOfModules.toSheaf (structureSheaf X)).obj (pulledConormal t f) :=
  (EtaleAdditive.restriction X).map (algebraMapDiffKernel α hα) ≫
    (CanonicalKernel.iso L).hom

set_option backward.isDefEq.respectTransparency false in
/-- After the canonical identity transport, an algebra map fixes the actual base algebra. -/
theorem algebraMap_closedAlgebraMap {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α)
    (s : X ⟶ Y') (hs : L.i ≫ L.f' = s) :
    closedAlgebraMap L.i s L.f' hs ≫
        structureMap_transported_id_inv L.i (id_comm_thickening L) ≫ α =
      closedAlgebraMap L.i s L.f' hs := by
  subst s
  letI : IsIso (idAlgebraMap L) :=
    structureMap_transported_id_isIso L.i (id_comm_thickening L)
  have hid := idAlgebraMap_isAlgebra L
  change inverseImageClosedAlgebraMap _ _ _ _ _ _ _ ≫ idAlgebraMap L = _ at hid
  change inverseImageClosedAlgebraMap _ _ _ _ _ _ _ ≫ α = _ at halg
  change closedAlgebraMap L.i (L.i ≫ L.f') L.f' rfl ≫ inv (idAlgebraMap L) ≫ α = _
  conv_lhs => lhs; rw [← hid]
  rw [Category.assoc, IsIso.hom_inv_id_assoc]
  exact halg

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The public scalar-action formulas identify the fixed ambient product with
native ring multiplication, without unfolding the private implementation. -/
theorem canonicalKernel_ambientProduct_eq_mul (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ)
    (r : (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (m : (pulledConormal t f).val.obj U) :
    CanonicalKernel.ambientProduct L U r m =
      @Mul.mul ((closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
        inferInstance r ((CanonicalKernel.inclusion L).hom.app U m) := by
  letI := isFirstOrderThickening L
  rw [CanonicalKernel.ambientProduct_eq_inclusion_smul, CanonicalKernel.inclusion_app_mul,
    CanonicalKernel.inclusion_app]
  congr 1
  exact ((((@Hom.Deformation.pullbackQuotientToConormal _ _ _ L.i
    (isFirstOrderThickening L).toIsClosedImmersion).val.app U).hom.map_smul
      (CanonicalKernel.reduction L U r) _).symm.trans
    (congrArg ((@Hom.Deformation.pullbackQuotientToConormal _ _ _ L.i
      (isFirstOrderThickening L).toIsClosedImmersion).val.app U)
        (((cartesianConormalMap L).val.app U).hom.map_smul
          (CanonicalKernel.reduction L U r) m).symm)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The transported map fixes finite ambient sums of base-ideal generators.
The coefficient difference lies in the first-order ideal and its product with
any generator is zero. -/
theorem algebraMap_closedSum {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α)
    (U : (smallEtaleSite X)ᵒᵖ) (n : ℕ)
    (r : Fin n → (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (m : Fin n → (CanonicalKernel.baseConormalInverseImage (t := t) (f := f)).val.obj U) :
    ((Hom.Deformation.forgetSpacesRing X).map
      (structureMap_transported_id_inv L.i (id_comm_thickening L) ≫ α)).hom.app
        ((smallEtaleToSpaces X).op.obj U)
          (∑ j, CanonicalKernel.ambientProduct L U (r j) (CanonicalKernel.baseGenerator U (m j))) =
        ∑ j, CanonicalKernel.ambientProduct L U (r j) (CanonicalKernel.baseGenerator U (m j)) := by
  classical
  letI := isFirstOrderThickening L
  letI : IsIso (idAlgebraMap L) :=
    structureMap_transported_id_isIso L.i (id_comm_thickening L)
  let β := structureMap_transported_id_inv L.i (id_comm_thickening L) ≫ α
  let W := (smallEtaleToSpaces X).op.obj U
  have hred : β ≫ closedStructureSheaf_structureMap L.i =
      closedStructureSheaf_structureMap L.i := by
    have h : α ≫ closedStructureSheaf_structureMap L.i =
        idAlgebraMap L ≫ closedStructureSheaf_structureMap L.i :=
      hα.trans (idAlgebraMap_commutes L).symm
    change (inv (idAlgebraMap L) ≫ α) ≫ _ = _
    rw [Category.assoc, h, IsIso.inv_hom_id_assoc]
  let c (j : Fin n) : (closedStructureSheaf L.i).obj.obj W :=
    (CanonicalKernel.inclusion L).hom.app U (CanonicalKernel.baseGenerator U (m j))
  have hgen (j : Fin n) : β.hom.app W (c j) = c j := by
    change β.hom.app W ((CanonicalKernel.inclusion L).hom.app U
      (CanonicalKernel.baseGenerator U (m j))) =
        (CanonicalKernel.inclusion L).hom.app U (CanonicalKernel.baseGenerator U (m j))
    rw [CanonicalKernel.baseGenerator_closedAlgebraMap]
    exact congrArg (fun k ↦ k.hom.app W (CanonicalKernel.baseIdealImage U (m j)))
      (algebraMap_closedAlgebraMap α halg (f ≫ t) L.isPullback.w.symm)
  have hprod (j : Fin n) :
      β.hom.app W (r j) * c j = r j * c j := by
    have hz : (closedStructureSheaf_structureMap L.i).hom.app W
        (β.hom.app W (r j) - r j) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg (fun k ↦ k.hom.app W (r j)) hred)
    have hrange : β.hom.app W (r j) - r j ∈
        Set.range ((CanonicalKernel.inclusion L).hom.app U) := by
      rw [CanonicalKernel.inclusion_app_range]
      exact (Hom.Deformation.conormalInclusion_app_range_eq_kernel L.i U _).mpr hz
    obtain ⟨q, hq⟩ := hrange
    apply sub_eq_zero.mp
    rw [← sub_mul, ← hq]
    exact CanonicalKernel.inclusion_app_mul_eq_zero L U q
      (CanonicalKernel.baseGenerator U (m j))
  change ((Hom.Deformation.forgetSpacesRing X).map β).hom.app W _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [canonicalKernel_ambientProduct_eq_mul]
  change β.hom.app W (r j * c j) = r j * c j
  rw [map_mul, hgen]
  exact hprod j

/-- The conormal-valued difference recovers the actual ambient additive difference. -/
theorem algebraMapDifference_inclusion {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α) :
    algebraMapDifference α hα ≫ CanonicalKernel.inclusion L =
      (EtaleAdditive.restriction X).map (algebraMapAddDiff α) := by
  rw [algebraMapDifference, CanonicalKernel.iso_hom,
    ← CanonicalKernel.comparison_fac L, ← Category.assoc,
    Category.assoc _ (CanonicalKernel.inverse L), CanonicalKernel.inverse_comparison,
    Category.comp_id, ← Functor.map_comp, algebraMapDiffKernel_eq]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Base-algebra compatibility and the flat conormal comparison make the two
maps agree on the reduction ideal. -/
theorem algebraMapDifference_vanishes {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    kernel.ι (structureReduction L) ≫ algebraMapDifference α hα = 0 := by
  classical
  letI : IsIso (idAlgebraMap L) :=
    structureMap_transported_id_isIso L.i (id_comm_thickening L)
  haveI : Mono ((EtaleAdditive.restriction X).map
      (kernel.ι (CanonicalKernel.projection L))) := by
    apply Sheaf.mono_of_injective
    intro U x y h
    apply (ConcreteCategory.bijective_of_isIso (CanonicalKernel.kernelSectionsIso L U).hom).1
    apply Subtype.ext
    exact (CanonicalKernel.kernelSectionsIso_hom_coe L U x).trans
      (h.trans (CanonicalKernel.kernelSectionsIso_hom_coe L U y).symm)
  haveI : Mono (CanonicalKernel.inclusion L) := by
    rw [← CanonicalKernel.comparison_fac L]
    letI := CanonicalKernel.comparison_isIso L
    infer_instance
  apply (cancel_mono (CanonicalKernel.inclusion L)).1
  rw [zero_comp, Category.assoc, algebraMapDifference_inclusion]
  ext U z
  obtain ⟨R, hR, h⟩ := structureReduction_kernel_locally_sum L U.unop z
  let D := kernel.ι (structureReduction L) ≫
    (EtaleAdditive.restriction X).map (algebraMapAddDiff α)
  have hlocal {V : smallEtaleSite X} (g : V ⟶ U.unop) (hg : R g) :
      D.hom.app (Opposite.op V) ((kernel (structureReduction L)).obj.map g.op z) = 0 := by
    obtain ⟨_, n, r, m, hm⟩ := h g hg
    let W := (smallEtaleToSpaces X).op.obj (Opposite.op V)
    let x := (kernel.ι (structureReduction L)).hom.app (Opposite.op V)
      ((kernel (structureReduction L)).obj.map g.op z)
    have hx : (structureMap_transported_id_inv L.i (id_comm_thickening L)).hom.app W
        ((idAlgebraMap L).hom.app W x) = x :=
      congrArg (fun k ↦ k.hom.app W x) (IsIso.hom_inv_id (idAlgebraMap L))
    have hsum := algebraMap_closedSum α hα halg (Opposite.op V) n r m
    have hm' : (idAlgebraMap L).hom.app W x =
        ∑ j, CanonicalKernel.ambientProduct L (Opposite.op V) (r j)
          (CanonicalKernel.baseGenerator (Opposite.op V) (m j)) := hm
    have he : α.hom.app W x = (idAlgebraMap L).hom.app W x := by
      have hfix : ((Hom.Deformation.forgetSpacesRing X).map
          (structureMap_transported_id_inv L.i (id_comm_thickening L) ≫ α)).hom.app W
            ((idAlgebraMap L).hom.app W x) = (idAlgebraMap L).hom.app W x := by
        rw [hm']
        exact hsum
      change α.hom.app W
        ((structureMap_transported_id_inv L.i (id_comm_thickening L)).hom.app W
          ((idAlgebraMap L).hom.app W x)) = _ at hfix
      rw [hx] at hfix
      exact hfix
    change α.hom.app W x - (idAlgebraMap L).hom.app W x = 0
    exact sub_eq_zero.mpr he
  have hcover : Presheaf.equalizerSieve (D.hom.app U z) 0 ∈ (smallEtaleTopology X) U.unop := by
    apply (smallEtaleTopology X).superset_covering
      ((Sieve.generate_le_iff R _).mpr ?_) hR
    intro V g hg
    change _ = _
    rw [map_zero, ← CategoryTheory.NatTrans.naturality_apply]
    exact hlocal g hg
  exact ((EtaleAdditive.restriction X).obj
    ((Hom.Deformation.forgetSpacesRing X).obj (closedStructureSheaf L.i))).isSeparated
      U.unop _ hcover _ _ (fun _ _ hf ↦ hf)

/-- Descend the difference through the cokernel of the reduction kernel, then
use the unique inverse of the specified quotient comparison. -/
def algebraMapDifferenceDesc {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    (sheafCompose (smallEtaleTopology X) (forget₂ RingCat AddCommGrpCat.{u})).obj
        (structureSheaf X) ⟶
      (SheafOfModules.toSheaf (structureSheaf X)).obj (pulledConormal t f) :=
  @CategoryTheory.inv _ _ _ _ (structureReductionQuotient L)
      (structureReductionQuotient_isIso L) ≫
    cokernel.desc (kernel.ι (structureReduction L)) (algebraMapDifference α hα)
      (algebraMapDifference_vanishes α hα halg)

/-- The descended difference recovers the original kernel-valued difference. -/
theorem algebraMapDifferenceDesc_fac {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    structureReduction L ≫ algebraMapDifferenceDesc α hα halg =
      algebraMapDifference α hα := by
  letI := structureReductionQuotient_isIso L
  have hq : cokernel.π (kernel.ι (structureReduction L)) ≫
      structureReductionQuotient L = structureReduction L := cokernel.π_desc _ _ _
  rw [algebraMapDifferenceDesc]
  conv_lhs => lhs; rw [← hq]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, cokernel.π_desc]

/-- Recovery of `α - id` in the ambient closed structure sheaf. -/
theorem algebraMapDifferenceDesc_recovery {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    (structureReduction L ≫ algebraMapDifferenceDesc α hα halg) ≫
        CanonicalKernel.inclusion L =
      (EtaleAdditive.restriction X).map (algebraMapAddDiff α) := by
  rw [algebraMapDifferenceDesc_fac, algebraMapDifference, CanonicalKernel.iso_hom,
    ← CanonicalKernel.comparison_fac L, ← Category.assoc,
    Category.assoc _ (CanonicalKernel.inverse L), CanonicalKernel.inverse_comparison,
    Category.comp_id, ← Functor.map_comp, algebraMapDiffKernel_eq]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The fixed cartesian conormal inclusion is injective on sections. -/
theorem canonicalKernel_inclusion_injective (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ) :
    Function.Injective ((CanonicalKernel.inclusion L).hom.app U) := by
  letI := isFirstOrderThickening L
  intro x y h
  simp only [CanonicalKernel.inclusion_app] at h
  have hp := Hom.Deformation.conormalInclusion_app_injective L.i U h
  have hc := (Hom.Deformation.pullbackQuotientToConormal_section_bijective L.i U).1 hp
  have hinv (z : (pulledConormal t f).val.obj U) :
      (cartesianConormalInv L).val.app U ((cartesianConormalMap L).val.app U z) = z :=
    congrArg (fun k ↦ k.val.app U z) (cartesianConormalMap_inv L)
  exact (hinv x).symm.trans
    ((congrArg ((cartesianConormalInv L).val.app U) hc).trans (hinv y))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Multiplication by an ambient lift is the reduced scalar action. -/
theorem canonicalKernel_inclusion_smul (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ)
    (r : (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (m : (pulledConormal t f).val.obj U) :
    (CanonicalKernel.inclusion L).hom.app U (CanonicalKernel.reduction L U r • m) =
      @Mul.mul ((closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
        inferInstance r ((CanonicalKernel.inclusion L).hom.app U m) := by
  exact (CanonicalKernel.ambientProduct_eq_inclusion_smul L U r m).symm.trans
    (canonicalKernel_ambientProduct_eq_mul L U r m)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Recovery on an actual lift, with the actual reduction scalar. -/
theorem algebraMapDifferenceDesc_on_lift {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α)
    (U : (smallEtaleSite X)ᵒᵖ)
    (x : (inverseImageClosedStructureSheaf (𝟙 X) L.i).obj.obj
      ((smallEtaleToSpaces X).op.obj U)) :
    (CanonicalKernel.inclusion L).hom.app U
      ((algebraMapDifferenceDesc α hα halg).hom.app U
        (CanonicalKernel.reduction L U
          ((idAlgebraMap L).hom.app ((smallEtaleToSpaces X).op.obj U) x))) =
      α.hom.app ((smallEtaleToSpaces X).op.obj U) x -
        (idAlgebraMap L).hom.app ((smallEtaleToSpaces X).op.obj U) x := by
  exact congrArg (fun k ↦ k.hom.app U x) (algebraMapDifferenceDesc_recovery α hα halg)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- On two common lifts Leibniz follows by expanding the two ring maps;
the product of their differences is zero in the first-order ideal. -/
theorem algebraMapDifferenceDesc_mul_on_lifts {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α)
    (U : (smallEtaleSite X)ᵒᵖ)
    (x y : (inverseImageClosedStructureSheaf (𝟙 X) L.i).obj.obj
      ((smallEtaleToSpaces X).op.obj U)) :
    let ρ : (inverseImageClosedStructureSheaf (𝟙 X) L.i).obj.obj
        ((smallEtaleToSpaces X).op.obj U) → (structureSheaf X).obj.obj U :=
      fun z ↦ (structureReduction L).hom.app U z
    let D : (structureSheaf X).obj.obj U → (pulledConormal t f).val.obj U :=
      fun a ↦ (algebraMapDifferenceDesc α hα halg).hom.app U a
    D (ρ (x * y)) = ρ x • D (ρ y) + ρ y • D (ρ x) := by
  let W := (smallEtaleToSpaces X).op.obj U
  let ρ : (inverseImageClosedStructureSheaf (𝟙 X) L.i).obj.obj W →
      (structureSheaf X).obj.obj U := fun z ↦ (structureReduction L).hom.app U z
  let D : (structureSheaf X).obj.obj U → (pulledConormal t f).val.obj U :=
    fun a ↦ (algebraMapDifferenceDesc α hα halg).hom.app U a
  let ι : (pulledConormal t f).val.obj U → (closedStructureSheaf L.i).obj.obj W :=
    fun m ↦ (CanonicalKernel.inclusion L).hom.app U m
  let p := α.hom.app W
  let q := (idAlgebraMap L).hom.app W
  have hrec (z) : ι (D (ρ z)) = p z - q z :=
    algebraMapDifferenceDesc_on_lift α hα halg U z
  have hs (z) (m : (pulledConormal t f).val.obj U) :
      ι (ρ z • m) = q z * ι m := canonicalKernel_inclusion_smul L U (q z) m
  have hz : (p x - q x) * (p y - q y) = 0 := by
    rw [← hrec x, ← hrec y]
    exact CanonicalKernel.inclusion_app_mul_eq_zero L U _ _
  have hc : q y * (p x - q x) = (p x - q x) * q y :=
    spacesInverseStructureRing_mul_comm L.i W _ _
  apply canonicalKernel_inclusion_injective L U
  change ι (D (ρ (x * y))) = ι (ρ x • D (ρ y) + ρ y • D (ρ x))
  have hadd (m n : (pulledConormal t f).val.obj U) : ι (m + n) = ι m + ι n :=
    ((CanonicalKernel.inclusion L).hom.app U).hom.map_add m n
  rw [hadd, hs, hs, hrec, hrec, hrec, map_mul, map_mul, hc]
  calc
    p x * p y - q x * q y =
        q x * (p y - q y) + (p x - q x) * q y +
          (p x - q x) * (p y - q y) := by noncomm_ring
    _ = _ := by rw [hz, add_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The reduction used in the cokernel descent is locally surjective. -/
theorem structureReduction_locallySurjective (L : FlatLift t f) :
    Sheaf.IsLocallySurjective (structureReduction L) := by
  letI := isFirstOrderThickening L
  letI : IsIso (idAlgebraMap L) :=
    structureMap_transported_id_isIso L.i (id_comm_thickening L)
  letI := Hom.Deformation.thickeningStructureMap_locallySurjective L.i
  letI := Hom.Deformation.restrictRingMap_locallySurjective X (closedStructureSheaf_structureMap L.i)
  rw [structureReduction_closedReduction]
  dsimp [Hom.Deformation.smallClosedReduction]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The additive reduction retains multiplication of the original ring. -/
theorem structureReduction_app_mul (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ)
    (x y : (inverseImageClosedStructureSheaf (𝟙 X) L.i).obj.obj
      ((smallEtaleToSpaces X).op.obj U)) :
    (structureReduction L).hom.app U (x * y) =
      @Mul.mul ((structureSheaf X).obj.obj U) inferInstance
        ((structureReduction L).hom.app U x) ((structureReduction L).hom.app U y) := by
  change CanonicalKernel.reduction L U ((idAlgebraMap L).hom.app _ (x * y)) =
    CanonicalKernel.reduction L U ((idAlgebraMap L).hom.app _ x) *
      CanonicalKernel.reduction L U ((idAlgebraMap L).hom.app _ y)
  rw [map_mul, map_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Local common lifts and separatedness descend Leibniz to all sections. -/
theorem algebraMapDifferenceDesc_mul {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α)
    (U : (smallEtaleSite X)ᵒᵖ) (a b : (commStructureSheaf X).obj.obj U) :
    (algebraMapDifferenceDesc α hα halg).hom.app U (a * b) =
      a • (show (toCommPresheaf (pulledConormal t f)).obj U from
        (algebraMapDifferenceDesc α hα halg).hom.app U b) +
      b • (show (toCommPresheaf (pulledConormal t f)).obj U from
        (algebraMapDifferenceDesc α hα halg).hom.app U a) := by
  letI := structureReduction_locallySurjective L
  let ρ := (structureReduction L).hom
  let D := (algebraMapDifferenceDesc α hα halg).hom
  let M := (SheafOfModules.toSheaf (structureSheaf X)).obj (pulledConormal t f)
  have hcover := (smallEtaleTopology X).intersection_covering
    (Presheaf.imageSieve_mem (smallEtaleTopology X) ρ a)
    (Presheaf.imageSieve_mem (smallEtaleTopology X) ρ b)
  apply M.isSeparated U.unop _ hcover
  intro V g hg
  obtain ⟨x, hx⟩ := hg.1
  obtain ⟨y, hy⟩ := hg.2
  let x' : (inverseImageClosedStructureSheaf (𝟙 X) L.i).obj.obj
    ((smallEtaleToSpaces X).op.obj (Opposite.op V)) := x
  let y' : (inverseImageClosedStructureSheaf (𝟙 X) L.i).obj.obj
    ((smallEtaleToSpaces X).op.obj (Opposite.op V)) := y
  have hmul : ρ.app (Opposite.op V) (x' * y') =
      (structureSheaf X).obj.map g.op (a * b) := by
    change (structureReduction L).hom.app (Opposite.op V) (x' * y') = _
    rw [structureReduction_app_mul]
    rw [hx, hy, map_mul]
    rfl
  have h := algebraMapDifferenceDesc_mul_on_lifts α hα halg (Opposite.op V) x' y'
  dsimp only at h
  rw [hmul, hx, hy] at h
  change M.obj.map g.op (D.app U (a * b)) =
    M.obj.map g.op
      ((show (structureSheaf X).obj.obj U from a) •
          (show (pulledConormal t f).val.obj U from D.app U b) +
        (show (structureSheaf X).obj.obj U from b) •
          (show (pulledConormal t f).val.obj U from D.app U a))
  rw [← CategoryTheory.NatTrans.naturality_apply, map_add]
  change D.app (Opposite.op V) ((structureSheaf X).obj.map g.op (a * b)) =
    (pulledConormal t f).val.map g.op
        ((show (structureSheaf X).obj.obj U from a) •
          (show (pulledConormal t f).val.obj U from D.app U b)) +
      (pulledConormal t f).val.map g.op
        ((show (structureSheaf X).obj.obj U from b) •
          (show (pulledConormal t f).val.obj U from D.app U a))
  have hn (z : (structureSheaf X).obj.obj U) :
      (pulledConormal t f).val.map g.op
          (show (pulledConormal t f).val.obj U from D.app U z) =
        (show (pulledConormal t f).val.obj (Opposite.op V) from
          D.app (Opposite.op V) ((structureSheaf X).obj.map g.op z)) :=
    (congrArg (fun k ↦ k z) (D.naturality g.op)).symm
  rw [(pulledConormal t f).val.map_smul, (pulledConormal t f).val.map_smul, hn, hn]
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Base-algebra compatibility kills the relative additive base after reduction.
The relative reduction is locally surjective, hence epi as an additive sheaf map. -/
theorem algebraMapDifferenceDesc_relativeBase {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    Hom.Deformation.inverseImageStructureAdd f ≫ algebraMapDifferenceDesc α hα halg = 0 := by
  letI : IsIso (idAlgebraMap L) :=
    structureMap_transported_id_isIso L.i (id_comm_thickening L)
  letI : Mono (CanonicalKernel.inclusion L) :=
    Sheaf.mono_of_injective _ (canonicalKernel_inclusion_injective L)
  let k := (EtaleAdditive.restriction X).map ((Hom.Deformation.forgetSpacesRing X).map
    (structureMap_transported_id_inv L.i (id_comm_thickening L)))
  let σ := Hom.Deformation.closedAlgebraMapAdd L.i (f ≫ t) L.f' L.isPullback.w.symm
  have hkr : k ≫ structureReduction L = Hom.Deformation.smallClosedReduction L.i := by
    rw [structureReduction_closedReduction, ← Category.assoc]
    have hk : k ≫ (EtaleAdditive.restriction X).map
        ((Hom.Deformation.forgetSpacesRing X).map (idAlgebraMap L)) = 𝟙 _ := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      change (EtaleAdditive.restriction X).map ((Hom.Deformation.forgetSpacesRing X).map
        (inv (idAlgebraMap L) ≫ idAlgebraMap L)) = _
      rw [IsIso.inv_hom_id]
      exact (congrArg (EtaleAdditive.restriction X).map
        ((Hom.Deformation.forgetSpacesRing X).map_id _)).trans
          ((EtaleAdditive.restriction X).map_id _)
    rw [hk, Category.id_comp]
  have hzero : σ ≫ k ≫ algebraMapDifference α hα = 0 := by
    apply (cancel_mono (CanonicalKernel.inclusion L)).1
    rw [zero_comp, Category.assoc, Category.assoc, algebraMapDifference_inclusion]
    ext U z
    let W := (smallEtaleToSpaces X).op.obj U
    let b := (closedAlgebraMap L.i (f ≫ t) L.f' L.isPullback.w.symm).hom.app W z
    have hfix : α.hom.app W
        ((structureMap_transported_id_inv L.i (id_comm_thickening L)).hom.app W b) = b :=
      congrArg (fun m ↦ m.hom.app W z)
        (algebraMap_closedAlgebraMap α halg (f ≫ t) L.isPullback.w.symm)
    have hid : (idAlgebraMap L).hom.app W
        ((structureMap_transported_id_inv L.i (id_comm_thickening L)).hom.app W b) = b :=
      congrArg (fun m ↦ m.hom.app W b) (IsIso.inv_hom_id (idAlgebraMap L))
    change α.hom.app W
        ((structureMap_transported_id_inv L.i (id_comm_thickening L)).hom.app W b) -
      (idAlgebraMap L).hom.app W
        ((structureMap_transported_id_inv L.i (id_comm_thickening L)).hom.app W b) = 0
    exact sub_eq_zero.mpr (hfix.trans hid.symm)
  letI := Hom.Deformation.relativeBaseReduction_locallySurjective f t
  apply (cancel_epi (Hom.Deformation.relativeBaseReduction f t)).1
  rw [comp_zero, ← Category.assoc, ← Hom.Deformation.closedAlgebraMapAdd_reduction
    L.i f t L.f' L.isPullback.w.symm, ← hkr]
  simpa only [Category.assoc, algebraMapDifferenceDesc_fac] using hzero

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- The actual commutative inverse-image structure map is killed by the
same descended difference, via the specified forgetful comparison mates. -/
theorem algebraMapDifferenceDesc_base {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α)
    (U : (smallEtaleSite X)ᵒᵖ)
    (a : (commInverseImageStructureSheaf f).obj.obj U) :
    (algebraMapDifferenceDesc α hα halg).hom.app U
      ((commInverseImageStructureSheafMap f).hom.app U a) = 0 := by
  let e := (morphismOfTopoi f).ringInverseImageForgetIso
  let z := (e.hom.app (structureSheaf Y)).hom.app U a
  let x := (Hom.Deformation.inverseImageForgetAddHom f
    (Hom.Deformation.smallStructureAdd Y)).hom.app U z
  have hz := congrArg (fun m ↦ m.hom.app U z)
    (Hom.Deformation.inverseImageStructureAdd_underlying f)
  have hzero := congrArg (fun m ↦ m.hom.app U x)
    (algebraMapDifferenceDesc_relativeBase α hα halg)
  change (algebraMapDifferenceDesc α hα halg).hom.app U
    ((Hom.Deformation.inverseImageStructureAdd f).hom.app U x) = 0 at hzero
  change (Hom.Deformation.inverseImageStructureAdd f).hom.app U x =
    (ringedToposHom f).underlyingMap.hom.app U z at hz
  rw [hz] at hzero
  have he : (ringedToposHom f).underlyingMap.hom.app U z =
      (ringedToposHom f).structureMap.hom.app U a := by
    change (ringedToposHom f).structureMap.hom.app U
      ((e.inv.app (structureSheaf Y)).hom.app U
        ((e.hom.app (structureSheaf Y)).hom.app U a)) = _
    have hi := congrArg (fun m ↦ m.hom.app U a) (e.hom_inv_id_app (structureSheaf Y))
    change (e.inv.app (structureSheaf Y)).hom.app U
      ((e.hom.app (structureSheaf Y)).hom.app U a) = a at hi
    exact congrArg ((ringedToposHom f).structureMap.hom.app U) hi
  rw [he] at hzero
  have hcomm := congrArg (fun m ↦ m a) (commInverseImageStructureSheafMap_app f U)
  change (commInverseImageStructureSheafMap f).hom.app U a =
    (ringedToposHom f).structureMap.hom.app U a at hcomm
  rw [hcomm]
  exact hzero

set_option backward.isDefEq.respectTransparency false in
/-- The descended map satisfies Leibniz and kills the relative base algebra.
These are proof fields only; its additive map was already fixed by cokernel descent. -/
theorem algebraMapDifferenceDesc_derivation_laws {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    (∀ (U : (smallEtaleSite X)ᵒᵖ) (a b : (commStructureSheaf X).obj.obj U),
      (algebraMapDifferenceDesc α hα halg).hom.app U (a * b) =
        a • (show (toCommPresheaf (pulledConormal t f)).obj U from
          (algebraMapDifferenceDesc α hα halg).hom.app U b) +
          b • (show (toCommPresheaf (pulledConormal t f)).obj U from
            (algebraMapDifferenceDesc α hα halg).hom.app U a)) ∧
    (∀ (U : (smallEtaleSite X)ᵒᵖ)
      (a : (commInverseImageStructureSheaf f).obj.obj U),
      (algebraMapDifferenceDesc α hα halg).hom.app U
        ((commInverseImageStructureSheafMap f).hom.app U a) = 0) := by
  exact ⟨algebraMapDifferenceDesc_mul α hα halg, algebraMapDifferenceDesc_base α hα halg⟩

set_option backward.isDefEq.respectTransparency false in
/-- The relative derivation whose additive map is the descended difference. -/
def algebraMapDifferenceDerivation {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    Hom.derivations f (pulledConormal t f) where
  d {X} := ((algebraMapDifferenceDesc α hα halg).hom.app X).hom
  d_mul {X} := (algebraMapDifferenceDesc_derivation_laws α hα halg).1 X
  d_map {X Y} g x := by
    exact congrArg (fun k ↦ k x) ((algebraMapDifferenceDesc α hα halg).hom.naturality g)
  d_app {X} := (algebraMapDifferenceDesc_derivation_laws α hα halg).2 X

/-- The identity-cube universal derivation `i^{-1} 𝒪_{X'} ⟶ Ω[f]` on `X_étale`. -/
def structureDerivation (L : FlatLift t f) :
    (EtaleAdditive.restriction X).obj
        ((Hom.Deformation.forgetSpacesRing X).obj (inverseImageClosedStructureSheaf (𝟙 X) L.i)) ⟶
      (SheafOfModules.toSheaf (structureSheaf X)).obj Ω[f] :=
  structureReduction L ≫
    Hom.Deformation.derivationAdditiveMap f (Ω[f]) (Hom.universalDerivation f)

/-- Reduction is an epimorphism of additive sheaves, without claiming
surjectivity on sections of every object. -/
theorem structureReduction_epi (L : FlatLift t f) : Epi (structureReduction L) := by
  letI := structureReductionQuotient_isIso L
  have hq : cokernel.π (kernel.ι (structureReduction L)) ≫
      structureReductionQuotient L = structureReduction L := cokernel.π_desc _ _ _
  have h : Epi (cokernel.π (kernel.ι (structureReduction L)) ≫
      structureReductionQuotient L) :=
    epi_comp (cokernel.π (kernel.ι (structureReduction L))) (structureReductionQuotient L)
  exact hq ▸ h

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition with `structureDerivation L` is injective on `Hom(Ω[f], f^* 𝒞)`. -/
theorem structureDerivation_injective (L : FlatLift t f) :
    Function.Injective
      (fun θ : Ω[f] ⟶ pulledConormal t f ↦
        structureDerivation L ≫
          (SheafOfModules.toSheaf (structureSheaf X)).map θ) := by
  intro θ ψ h
  letI := structureReduction_epi L
  have hd : Hom.Deformation.derivationAdditiveMap f (Ω[f]) (Hom.universalDerivation f) ≫
      (SheafOfModules.toSheaf (structureSheaf X)).map θ =
      Hom.Deformation.derivationAdditiveMap f (Ω[f]) (Hom.universalDerivation f) ≫
        (SheafOfModules.toSheaf (structureSheaf X)).map ψ := by
    apply (cancel_epi (structureReduction L)).1
    simpa only [structureDerivation, Category.assoc] using h
  apply SheafOfModules.RingedSite.relativeDifferential_postcomp_injective
    (commInverseImageStructureSheafMap f)
  ext U x
  exact congrArg (fun k ↦ k.hom.app U x) hd

/-- `θ : Ω[f] ⟶ f^* 𝒞` classifies the identity-cube difference `α - id` when it
recovers that difference under `Ker(i^♯) ≅ f^* 𝒞`. -/
def classifiesDifference {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α) (θ : Ω[f] ⟶ pulledConormal t f) : Prop :=
  structureDerivation L ≫ (SheafOfModules.toSheaf (structureSheaf X)).map θ =
    (EtaleAdditive.restriction X).map (algebraMapDiffKernel α hα) ≫
      (CanonicalKernel.iso L).hom

/-- Unfolding of `classifiesDifference`. -/
theorem classifiesDifference_iff {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α) (θ : Ω[f] ⟶ pulledConormal t f) :
    classifiesDifference α hα θ ↔
      structureDerivation L ≫ (SheafOfModules.toSheaf (structureSheaf X)).map θ =
        (EtaleAdditive.restriction X).map (algebraMapDiffKernel α hα) ≫
          (CanonicalKernel.iso L).hom := Iff.rfl

/-- The identity-cube derivation is obtained by explicit universal differential
 descent from the additive cokernel descent, without choosing a morphism. -/
def derivationOfAlgebraMap {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    (Ω[f] ⟶ pulledConormal t f) :=
  SheafOfModules.RingedSite.relativeDifferentialDesc (commInverseImageStructureSheafMap f)
    (algebraMapDifferenceDerivation α hα halg)

set_option backward.isDefEq.respectTransparency false in
/-- The explicit derivation recovers the additive difference from the identity filling. -/
theorem derivationOfAlgebraMap_classifies {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    classifiesDifference α hα (derivationOfAlgebraMap α hα halg) := by
  have hfac := SheafOfModules.RingedSite.relativeDifferentialDesc_fac
    (commInverseImageStructureSheafMap f) (algebraMapDifferenceDerivation α hα halg)
  have hd : Hom.Deformation.derivationAdditiveMap f (Ω[f]) (Hom.universalDerivation f) ≫
      (SheafOfModules.toSheaf (structureSheaf X)).map (derivationOfAlgebraMap α hα halg) =
      algebraMapDifferenceDesc α hα halg := by
    ext U x
    exact congrArg (fun D : Hom.derivations f (pulledConormal t f) ↦ D.d (X := U) x) hfac
  change (structureReduction L ≫ _) ≫ _ = algebraMapDifference α hα
  rw [Category.assoc, hd, algebraMapDifferenceDesc_fac]

/-- Any derivation recovering the specified algebra-map difference is the explicit derivation. -/
theorem derivationOfAlgebraMap_unique {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α)
    (θ : Ω[f] ⟶ pulledConormal t f) (hθ : classifiesDifference α hα θ) :
    θ = derivationOfAlgebraMap α hα halg :=
  structureDerivation_injective L (hθ.trans (derivationOfAlgebraMap_classifies α hα halg).symm)

/-- Unique factorization of `α - id` through `Ω[f]`. -/
theorem existsUnique_derivationOfAlgebraMap {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    ExistsUnique fun θ : Ω[f] ⟶ pulledConormal t f ↦ classifiesDifference α hα θ := by
  exact ⟨derivationOfAlgebraMap α hα halg, derivationOfAlgebraMap_classifies α hα halg,
    fun θ hθ ↦ derivationOfAlgebraMap_unique α hα halg θ hθ⟩

/-- Compatible algebra maps with equal identity-cube derivations are equal. -/
theorem algebraMap_eq_of_derivation_eq {L : FlatLift t f}
    (α β : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (hβ : structureMap_commutes L.i L.i (𝟙 X) β)
    (hαalg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α)
    (hβalg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) β)
    (h : derivationOfAlgebraMap α hα hαalg = derivationOfAlgebraMap β hβ hβalg) :
    α = β := by
  have hdiff :
      (EtaleAdditive.restriction X).map (algebraMapDiffKernel α hα) =
        (EtaleAdditive.restriction X).map (algebraMapDiffKernel β hβ) := by
    apply (cancel_mono (CanonicalKernel.iso L).hom).1
    rw [← derivationOfAlgebraMap_classifies α hα hαalg,
      ← derivationOfAlgebraMap_classifies β hβ hβalg, h]
  have hk : algebraMapDiffKernel α hα = algebraMapDiffKernel β hβ :=
    (EtaleAdditive.siteEquivalence X).functor.map_injective hdiff
  have hadd : algebraMapAddDiff α = algebraMapAddDiff β := by
    rw [← algebraMapDiffKernel_eq α hα, ← algebraMapDiffKernel_eq β hβ, hk]
  apply (Hom.Deformation.forgetSpacesRing X).map_injective
  have hsum := congrArg
    (fun z ↦ z + (Hom.Deformation.forgetSpacesRing X).map (idAlgebraMap L)) hadd
  simpa only [algebraMapAddDiff, sub_add_cancel] using hsum

/-- `derivationOfAlgebraMap α` vanishes iff `α` is the identity filling. -/
theorem derivationOfAlgebraMap_spec {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    derivationOfAlgebraMap α hα halg = 0 ↔ α = idAlgebraMap L := by
  have hk : algebraMapDiffKernel (idAlgebraMap L) (idAlgebraMap_commutes L) = 0 := by
    apply (cancel_mono (kernel.ι _)).1
    rw [algebraMapDiffKernel_eq, zero_comp]
    exact sub_self _
  have hid : classifiesDifference (idAlgebraMap L) (idAlgebraMap_commutes L) 0 := by
    simp only [classifiesDifference, Functor.map_zero, comp_zero, hk]
    change 0 = (0 : _ ⟶ _) ≫ _
    rw [zero_comp]
  have hz : derivationOfAlgebraMap (idAlgebraMap L) (idAlgebraMap_commutes L)
      (idAlgebraMap_isAlgebra L) = 0 :=
    (derivationOfAlgebraMap_unique _ _ _ 0 hid).symm
  constructor
  · intro h
    exact algebraMap_eq_of_derivation_eq α (idAlgebraMap L) hα (idAlgebraMap_commutes L)
      halg (idAlgebraMap_isAlgebra L) (h.trans hz.symm)
  · rintro rfl
    exact hz

/-- The Ext⁰ class of an identity-cube algebra map, via `Hom(Ω[f], f^* 𝒞) ≃ Ext⁰`. -/
def extZeroOfAlgebraMap {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    extZeroNL t f :=
  Hom.NaiveCotangent.homToExtZero f (derivationOfAlgebraMap α hα halg)

/-- `extZeroOfAlgebraMap` is `Hom.NaiveCotangent.homToExtZero f` of the identity-cube derivation of `α`. -/
theorem extZeroOfAlgebraMap_spec {L : FlatLift t f}
    (α : inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i)
    (hα : structureMap_commutes L.i L.i (𝟙 X) α)
    (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α) :
    extZeroOfAlgebraMap α hα halg =
      Hom.NaiveCotangent.homToExtZero f (derivationOfAlgebraMap α hα halg) := rfl

/-- The identity filling has vanishing Ext⁰ class. -/
theorem extZeroOfAlgebraMap_id (L : FlatLift t f) :
    extZeroOfAlgebraMap (idAlgebraMap L) (idAlgebraMap_commutes L)
      (idAlgebraMap_isAlgebra L) = 0 := sorry

/-- The additive perturbation term on the small étale site: reduction, universal
 derivation, the Hom representative of `ξ`, and the actual ideal inclusion. -/
def perturbationTermSmall (L : FlatLift t f) (ξ : extZeroNL t f) :
    (EtaleAdditive.restriction X).obj
        ((Hom.Deformation.forgetSpacesRing X).obj
          (inverseImageClosedStructureSheaf (𝟙 X) L.i)) ⟶
      (EtaleAdditive.restriction X).obj
        ((Hom.Deformation.forgetSpacesRing X).obj (closedStructureSheaf L.i)) :=
  structureDerivation L ≫
    (SheafOfModules.toSheaf (structureSheaf X)).map
      (Hom.NaiveCotangent.extZeroToHom f ξ) ≫
    CanonicalKernel.inclusion L

/-- Extend the specified additive term from the dense small étale site, using the
explicit extension functor and its comparison maps. -/
def perturbationTerm (L : FlatLift t f) (ξ : extZeroNL t f) :
    (Hom.Deformation.forgetSpacesRing X).obj
        (inverseImageClosedStructureSheaf (𝟙 X) L.i) ⟶
      (Hom.Deformation.forgetSpacesRing X).obj (closedStructureSheaf L.i) :=
  (EtaleAdditive.restrictionExtensionIso X).hom.app _ ≫
    (EtaleAdditive.extension X).map (perturbationTermSmall L ξ) ≫
    (EtaleAdditive.restrictionExtensionIso X).inv.app _

/-- The underlying additive map of the perturbation is `id + D`. -/
def perturbAdditiveMap (L : FlatLift t f) (ξ : extZeroNL t f) :
    (Hom.Deformation.forgetSpacesRing X).obj
        (inverseImageClosedStructureSheaf (𝟙 X) L.i) ⟶
      (Hom.Deformation.forgetSpacesRing X).obj (closedStructureSheaf L.i) :=
  (Hom.Deformation.forgetSpacesRing X).map (idAlgebraMap L) + perturbationTerm L ξ

/-- A derivation into the square-zero ideal makes `id + D` preserve one and multiplication. -/
theorem perturbAdditiveMap_one_mul (L : FlatLift t f) (ξ : extZeroNL t f)
    (U : (spacesEtaleSite X)ᵒᵖ) :
    (perturbAdditiveMap L ξ).hom.app U (1 :
        (inverseImageClosedStructureSheaf (𝟙 X) L.i).obj.obj U) =
      (1 : (closedStructureSheaf L.i).obj.obj U) ∧
    ∀ a b : (inverseImageClosedStructureSheaf (𝟙 X) L.i).obj.obj U,
      (perturbAdditiveMap L ξ).hom.app U (a * b) =
        @Mul.mul ((closedStructureSheaf L.i).obj.obj U) inferInstance
          ((perturbAdditiveMap L ξ).hom.app U a)
          ((perturbAdditiveMap L ξ).hom.app U b) := sorry

set_option maxRecDepth 4096 in
/-- The identity-cube perturbation is explicitly the identity algebra map plus
`d`, the Hom representative of `ξ`, and the square-zero kernel inclusion. -/
def perturbAlgebraMap (L : FlatLift t f) (ξ : extZeroNL t f) :
    inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i where
  hom :=
    { app := fun U ↦ RingCat.ofHom
        (R := (inverseImageClosedStructureSheaf (𝟙 X) L.i).obj.obj U)
        (S := (closedStructureSheaf L.i).obj.obj U)
        { toFun := (perturbAdditiveMap L ξ).hom.app U
          map_one' := (perturbAdditiveMap_one_mul L ξ U).1
          map_mul' := fun a b ↦ (perturbAdditiveMap_one_mul L ξ U).2 a b
          map_zero' := map_zero ((perturbAdditiveMap L ξ).hom.app U).hom
          map_add' := map_add ((perturbAdditiveMap L ξ).hom.app U).hom }
      naturality := by
        intro U V g
        apply RingCat.hom_ext
        apply RingHom.ext
        intro x
        exact congrArg (fun h ↦ h x) ((perturbAdditiveMap L ξ).hom.naturality g) }

/-- Forgetting ring structure recovers the explicit additive formula. -/
theorem perturbAlgebraMap_additive (L : FlatLift t f) (ξ : extZeroNL t f) :
    (Hom.Deformation.forgetSpacesRing X).map (perturbAlgebraMap L ξ) =
      (Hom.Deformation.forgetSpacesRing X).map (idAlgebraMap L) +
        perturbationTerm L ξ := by
  ext U x
  rfl

/-- `perturbAlgebraMap L ξ` commutes with the structure-sheaf square. -/
theorem perturbAlgebraMap_commutes (L : FlatLift t f) (ξ : extZeroNL t f) :
    structureMap_commutes L.i L.i (𝟙 X) (perturbAlgebraMap L ξ) := sorry

/-- `perturbAlgebraMap L ξ` is a morphism of `𝒪_{Y'}`-algebras. -/
theorem perturbAlgebraMap_isAlgebra (L : FlatLift t f) (ξ : extZeroNL t f) :
    isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
      L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f'))
      (perturbAlgebraMap L ξ) :=
  sorry

/-- `perturbAlgebraMap L ξ` commutes with the structure-sheaf square, is an
`𝒪_{Y'}`-algebra map, and has Ext⁰ class `ξ`. -/
theorem perturbAlgebraMap_spec (L : FlatLift t f) (ξ : extZeroNL t f) :
    structureMap_commutes L.i L.i (𝟙 X) (perturbAlgebraMap L ξ) ∧
      isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
          L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f'))
          (perturbAlgebraMap L ξ) ∧
        extZeroOfAlgebraMap (perturbAlgebraMap L ξ)
            (perturbAlgebraMap_commutes L ξ)
            (perturbAlgebraMap_isAlgebra L ξ) = ξ :=
  sorry

/-- The zero Ext⁰ class perturbs the identity filling by the identity algebra map. -/
theorem perturbAlgebraMap_zero (L : FlatLift t f) :
    perturbAlgebraMap L 0 = idAlgebraMap L := sorry

/-- Unique identity-cube algebra map whose derivation is the Hom(Ω, f^* 𝒞)
representative of an Ext⁰ class. -/
theorem existsUnique_perturbAlgebraMap (L : FlatLift t f) (ξ : extZeroNL t f) :
    ExistsUnique fun α :
        inverseImageClosedStructureSheaf (𝟙 X) L.i ⟶ closedStructureSheaf L.i ↦
      ∃ (hα : structureMap_commutes L.i L.i (𝟙 X) α)
        (halg : isAlgebraOverBase (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f'
          L.i L.i (𝟙 X) rfl rfl (Category.id_comp (L.i ≫ L.f')) α),
          derivationOfAlgebraMap α hα halg = Hom.NaiveCotangent.extZeroToHom f ξ := by
  have hp : derivationOfAlgebraMap (perturbAlgebraMap L ξ)
      (perturbAlgebraMap_commutes L ξ) (perturbAlgebraMap_isAlgebra L ξ) =
        Hom.NaiveCotangent.extZeroToHom f ξ := by
    have hs := congrArg (Hom.NaiveCotangent.extZeroToHom f)
      (perturbAlgebraMap_spec L ξ).2.2
    exact (Hom.NaiveCotangent.extZeroToHom_left_inv f _).symm.trans hs
  refine ⟨perturbAlgebraMap L ξ,
    ⟨perturbAlgebraMap_commutes L ξ, perturbAlgebraMap_isAlgebra L ξ, hp⟩, ?_⟩
  rintro α ⟨hα, halg, hθ⟩
  exact algebraMap_eq_of_derivation_eq α (perturbAlgebraMap L ξ) hα
    (perturbAlgebraMap_commutes L ξ) halg (perturbAlgebraMap_isAlgebra L ξ)
    (hθ.trans hp.symm)

/-- The unique morphism of thickenings over `Y'` lifting the identity-cube perturbation,
by the reconstruction theorem for morphisms of thickenings. -/
def ofExtZeroHom (L : FlatLift t f) (ξ : extZeroNL t f) : L.space ⟶ L.space :=
  Classical.choose
    (@existsUnique_hom_of_algebraMap _ _ _ _ _ _
      (L.i ≫ L.f') L.f' (L.i ≫ L.f') L.f' L.i L.i (𝟙 X)
      (@IsFirstOrderThickening.instIsThickening _ _ _ L.i (isFirstOrderThickening L))
      (@IsFirstOrderThickening.instIsThickening _ _ _ L.i (isFirstOrderThickening L))
      rfl rfl (Category.id_comp (L.i ≫ L.f')) (perturbAlgebraMap L ξ)
      (perturbAlgebraMap_spec L ξ).1 (perturbAlgebraMap_isAlgebra L ξ))

/-- `ofExtZeroHom L ξ` is over `Y'`. -/
theorem ofExtZeroHom_over (L : FlatLift t f) (ξ : extZeroNL t f) :
    ofExtZeroHom L ξ ≫ L.f' = L.f' := sorry

/-- `ofExtZeroHom L ξ` reduces to the identity on `X`. -/
theorem ofExtZeroHom_restrict (L : FlatLift t f) (ξ : extZeroNL t f) :
    L.i ≫ ofExtZeroHom L ξ = L.i := sorry

/-- `ofExtZeroHom L ξ` is an isomorphism. -/
theorem ofExtZeroHom_isIso (L : FlatLift t f) (ξ : extZeroNL t f) :
    IsIso (ofExtZeroHom L ξ) := sorry

/-- The Ext⁰-action on reducing-to-identity automorphisms, via identity-cube
perturbation and reconstruction of morphisms of thickenings. -/
def ofExtZero (L : FlatLift t f) (ξ : extZeroNL t f) : ReduceIdAuto L :=
  { hom := ofExtZeroHom L ξ
    over := ofExtZeroHom_over L ξ
    restrict := ofExtZeroHom_restrict L ξ
    isIso := ofExtZeroHom_isIso L ξ }

/-- `ofExtZero L ξ` is the geometric reconstruction of the identity-cube perturbation of `ξ`. -/
theorem ofExtZero_spec (L : FlatLift t f) (ξ : extZeroNL t f) :
    (ofExtZero L ξ).hom = ofExtZeroHom L ξ ∧
      IsHom L.f' L.f' L.i L.i (𝟙 X) (perturbAlgebraMap L ξ) (ofExtZeroHom L ξ) ∧
        extZeroOfAlgebraMap (perturbAlgebraMap L ξ)
            (perturbAlgebraMap_commutes L ξ)
            (perturbAlgebraMap_isAlgebra L ξ) = ξ :=
  sorry

/-- The Ext⁰ class of a reducing-to-identity automorphism, as the Ext class of its
identity-cube algebra map. -/
def toExtZero {L : FlatLift t f} (φ : ReduceIdAuto L) : extZeroNL t f :=
  extZeroOfAlgebraMap (autoAlgebraMap φ) (autoAlgebraMap_commutes φ)
    (autoAlgebraMap_isAlgebra φ)

/-- `toExtZero φ` is the Ext⁰ class of the identity-cube algebra map of `φ`. -/
theorem toExtZero_spec {L : FlatLift t f} (φ : ReduceIdAuto L) :
    toExtZero φ = extZeroOfAlgebraMap (autoAlgebraMap φ)
        (autoAlgebraMap_commutes φ) (autoAlgebraMap_isAlgebra φ) ∧
      ofExtZero L (toExtZero φ) = φ := sorry

/-- The identity automorphism is the image of the zero Ext⁰ class. -/
theorem ofExtZero_zero (L : FlatLift t f) :
    ofExtZero L 0 = ReduceIdAuto.id L := sorry

/-- Automorphisms over the thickened base fixing the closed fibre correspond to Ext⁰ classes. -/
def reduceIdAutoEquiv (L : FlatLift t f) : ReduceIdAuto L ≃ extZeroNL t f where
  toFun φ := toExtZero φ
  invFun ξ := ofExtZero L ξ
  left_inv := sorry
  right_inv := sorry

/-- The forward chart sends a reducing-to-identity automorphism to its Ext⁰ class. -/
theorem reduceIdAutoEquiv_apply (L : FlatLift t f) (φ : ReduceIdAuto L) :
    reduceIdAutoEquiv L φ = toExtZero φ := rfl

/-- The inverse chart sends an Ext⁰ class to the identity-cube perturbation of
the identity automorphism. -/
theorem reduceIdAutoEquiv_symm_apply (L : FlatLift t f) (ξ : extZeroNL t f) :
    (reduceIdAutoEquiv L).symm ξ = ofExtZero L ξ := rfl

/-- The identity automorphism is sent to the zero Ext⁰ class. -/
theorem reduceIdAutoEquiv_zero (L : FlatLift t f) :
    reduceIdAutoEquiv L (ReduceIdAuto.id L) = 0 := sorry

end FlatLift
end AlgebraicGeometry.AlgebraicSpace.Thickening
