module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.ProjectionFormula
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver.Morphism
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Duality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.InternalHom

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Over CategoryTheory.StructuredArrow
open DerivedCategory.Plus.CohomologyIn
open RingedSite.Hom.DerivedAdjunction RingedSpace.ModuleDerived.KFlat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek

/-- Internal Hom from a bounded-below coherent complex into a dualizing complex has
quasicoherent cohomology. -/
theorem dualOfCoherent_isQuasicoherent
    {S : Scheme.{u}} [IsNoetherian S]
    {Y : Scheme.FiniteTypeSeparatedOver S}
    [MonoidalCategory (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace)]
    (H_Y : MonoidalClosed (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace))
    (K M : DerivedQCoh.Plus Y.obj.left)
    (hK : IsDualizingComplex K.obj.obj)
    (hM_coherent : DerivedCategory.Plus.cohomologyIn
      (SheafOfModules.isCoherent Y.obj.left.toRingedSpace.ringCatSheaf) M.obj) :
    DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty Y.obj.left.toRingedSpace)
      ((H_Y.ihomOf M.obj.obj).obj K.obj.obj) := sorry

/-- The canonical upper-shriek duality morphism obtained from a compactification,
projection formula, and compatibility of pullback with internal Hom. -/
noncomputable def dualityMap
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : Scheme.FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P))
    [HomotopyTensorDescends X.obj.left.toRingedSpace]
    [TensorDescends X.obj.left.toRingedSpace]
    [TensorDescends (Over.mk f.hom.left).left.toRingedSpace]
    [IsLocalization X.obj.left.toRingedSpace]
    [IsLocalization (Over.mk f.hom.left).left.toRingedSpace]
    [HomotopyTensorDescends Y.obj.left.toRingedSpace]
    [TensorDescends Y.obj.left.toRingedSpace]
    [IsLocalization Y.obj.left.toRingedSpace]
    [HomotopyTensorDescends (Of.ambient P).toRingedSpace]
    [TensorDescends (Of.ambient P).toRingedSpace]
    [IsLocalization (Of.ambient P).toRingedSpace]
    [HasPair (RingedSpace.opensRingedSiteHom (ambientMorphism P).toShHom)]
    [ambientPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory Y.obj.left.toRingedSpace)
      (RingedSpace.ModuleDerived (Of.ambient P).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory (Of.ambient P).toRingedSpace)
      (RingedSpace.modulePullbackDerived (ambientMorphism P).toShHom)]
    [interiorPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived (Of.ambient P).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory (Of.ambient P).toRingedSpace)
      (RingedSpace.ModuleDerived (Over.mk f.hom.left).left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Over.mk f.hom.left).left.toRingedSpace)
      (RingedSpace.modulePullbackDerived (Of.ι P).toShHom)]
    (H_Y : MonoidalClosed (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace))
    (H_P : MonoidalClosed
      (RingedSpace.ModuleDerived (Of.ambient P).toRingedSpace))
    (H_X : MonoidalClosed (RingedSpace.ModuleDerived X.obj.left.toRingedSpace))
    (K M : DerivedQCoh.Plus Y.obj.left)
    (hK : IsDualizingComplex K.obj.obj)
    (hM_coherent : DerivedCategory.Plus.cohomologyIn
      (SheafOfModules.isCoherent Y.obj.left.toRingedSpace.ringCatSheaf) M.obj) :
    ((upperShriek f P A.plus).obj M).obj.obj ⟶
      (H_X.ihomOf
        ((RingedSpace.modulePullbackDerived f.hom.left.toShHom).obj
          ((H_Y.ihomOf M.obj.obj).obj K.obj.obj))).obj
        ((upperShriek f P A.plus).obj K).obj.obj :=
  let qY := RingedSpace.quasiCoherentModuleProperty Y.obj.left.toRingedSpace
  let MY := (toUnbounded qY).obj M
  let KY := (toUnbounded qY).obj K
  let DYM : DerivedQCoh Y.obj.left :=
    ⟨(H_Y.ihomOf M.obj.obj).obj K.obj.obj,
      dualOfCoherent_isQuasicoherent H_Y K M hK hM_coherent⟩
  let ev : DerivedQCoh.tensorObj DYM MY ⟶ KY :=
    ⟨(DerivedQCoh.tensorObjIsoTensor DYM MY).hom ≫
      (β_ DYM.obj MY.obj).hom ≫
      (MonoidalClosed.adjunctionOf H_Y MY.obj).counit.app KY.obj⟩
  let adjointMap : (A.right.obj MY).obj ⟶
      (H_P.ihomOf ((DerivedQCoh.pullback (ambientMorphism P)).obj DYM).obj).obj
        (A.right.obj KY).obj :=
    (MonoidalClosed.adjunctionOf H_P
      ((DerivedQCoh.pullback (ambientMorphism P)).obj DYM).obj).homEquiv _ _
        ((DerivedQCoh.tensorObjIsoTensor
            ((DerivedQCoh.pullback (ambientMorphism P)).obj DYM)
            (A.right.obj MY)).inv ≫
          (DerivedQCoh.pullbackTensorRightAdjointMap
            (ambientMorphism P) A.right A.adjunction DYM MY).hom ≫
          (A.right.map ev).hom)
  let factorIso := (DerivedQCoh.inclusion X.obj.left).mapIso
    ((pullbackFactorIso f P).app DYM)
  ((restrictionIso f P A).hom.app M).hom ≫
    (RingedSpace.modulePullbackDerived (Of.ι P).toShHom).map adjointMap ≫
    Functor.PullbackInternalHom.comparisonOf
      H_P H_X (RingedSpace.modulePullbackDerived (Of.ι P).toShHom)
      (fun B C ↦ (@Functor.Monoidal.μIso
        (RingedSpace.ModuleDerived (Of.ambient P).toRingedSpace) _
          (RingedSpace.ModuleDerived.monoidalCategory (Of.ambient P).toRingedSpace)
        (RingedSpace.ModuleDerived X.obj.left.toRingedSpace) _
          (RingedSpace.ModuleDerived.monoidalCategory X.obj.left.toRingedSpace)
        (RingedSpace.modulePullbackDerived (Of.ι P).toShHom)
        interiorPullbackMonoidal B C).symm)
      ((DerivedQCoh.pullback (ambientMorphism P)).obj DYM).obj
      (A.right.obj KY).obj ≫
    ((MonoidalClosed.internalHomOf H_X).map factorIso.inv.op).app
      ((RingedSpace.modulePullbackDerived (Of.ι P).toShHom).obj
        (A.right.obj KY).obj) ≫
    (H_X.ihomOf
      ((RingedSpace.modulePullbackDerived f.hom.left.toShHom).obj DYM.obj)).map
      ((restrictionIso f P A).inv.app K).hom

/-- For a dualizing complex `K` and a bounded-below coherent complex `M`, the
canonical morphism `f⁺!M ⟶ Rℋom(Lf^*Rℋom(M, K), f⁺!K)` is invertible. -/
theorem dualityMap_isIso
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : Scheme.FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P))
    [HomotopyTensorDescends X.obj.left.toRingedSpace]
    [TensorDescends X.obj.left.toRingedSpace]
    [TensorDescends (Over.mk f.hom.left).left.toRingedSpace]
    [IsLocalization X.obj.left.toRingedSpace]
    [IsLocalization (Over.mk f.hom.left).left.toRingedSpace]
    [HomotopyTensorDescends Y.obj.left.toRingedSpace]
    [TensorDescends Y.obj.left.toRingedSpace]
    [IsLocalization Y.obj.left.toRingedSpace]
    [HomotopyTensorDescends (Of.ambient P).toRingedSpace]
    [TensorDescends (Of.ambient P).toRingedSpace]
    [IsLocalization (Of.ambient P).toRingedSpace]
    [HasPair (RingedSpace.opensRingedSiteHom (ambientMorphism P).toShHom)]
    [ambientPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory Y.obj.left.toRingedSpace)
      (RingedSpace.ModuleDerived (Of.ambient P).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory (Of.ambient P).toRingedSpace)
      (RingedSpace.modulePullbackDerived (ambientMorphism P).toShHom)]
    [interiorPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived (Of.ambient P).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory (Of.ambient P).toRingedSpace)
      (RingedSpace.ModuleDerived (Over.mk f.hom.left).left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Over.mk f.hom.left).left.toRingedSpace)
      (RingedSpace.modulePullbackDerived (Of.ι P).toShHom)]
    (H_Y : MonoidalClosed (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace))
    (H_P : MonoidalClosed
      (RingedSpace.ModuleDerived (Of.ambient P).toRingedSpace))
    (H_X : MonoidalClosed (RingedSpace.ModuleDerived X.obj.left.toRingedSpace))
    (K M : DerivedQCoh.Plus Y.obj.left)
    (hK : IsDualizingComplex K.obj.obj)
    (hM_coherent : DerivedCategory.Plus.cohomologyIn
      (SheafOfModules.isCoherent Y.obj.left.toRingedSpace.ringCatSheaf) M.obj) :
    IsIso (dualityMap f P A H_Y H_P H_X K M hK hM_coherent) := sorry

/-! Postcompose the canonical duality map with a specified comparison on the
dualizing object.  This is the reusable general-`M` component; no comparison is
chosen from an existence proposition. -/
noncomputable def dualityMap_postcomp
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : Scheme.FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    (P : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P))
    [HomotopyTensorDescends X.obj.left.toRingedSpace]
    [TensorDescends X.obj.left.toRingedSpace]
    [HomotopyTensorDescends (Over.mk f.hom.left).left.toRingedSpace]
    [TensorDescends (Over.mk f.hom.left).left.toRingedSpace]
    [IsLocalization X.obj.left.toRingedSpace]
    [IsLocalization (Over.mk f.hom.left).left.toRingedSpace]
    [HomotopyTensorDescends Y.obj.left.toRingedSpace]
    [TensorDescends Y.obj.left.toRingedSpace]
    [IsLocalization Y.obj.left.toRingedSpace]
    [HomotopyTensorDescends (Of.ambient P).toRingedSpace]
    [TensorDescends (Of.ambient P).toRingedSpace]
    [IsLocalization (Of.ambient P).toRingedSpace]
    [HasPair (RingedSpace.opensRingedSiteHom (ambientMorphism P).toShHom)]
    [ambientPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory Y.obj.left.toRingedSpace)
      (RingedSpace.ModuleDerived (Of.ambient P).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory (Of.ambient P).toRingedSpace)
      (RingedSpace.modulePullbackDerived (ambientMorphism P).toShHom)]
    [interiorPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived (Of.ambient P).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory (Of.ambient P).toRingedSpace)
      (RingedSpace.ModuleDerived (Over.mk f.hom.left).left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory (Over.mk f.hom.left).left.toRingedSpace)
      (RingedSpace.modulePullbackDerived (Of.ι P).toShHom)]
    (H_Y : MonoidalClosed (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace))
    (H_P : MonoidalClosed (RingedSpace.ModuleDerived (Of.ambient P).toRingedSpace))
    (H_X : MonoidalClosed (RingedSpace.ModuleDerived X.obj.left.toRingedSpace))
    (K M : DerivedQCoh.Plus Y.obj.left)
    (hK : IsDualizingComplex K.obj.obj)
    (hM_coherent : DerivedCategory.Plus.cohomologyIn
      (SheafOfModules.isCoherent Y.obj.left.toRingedSpace.ringCatSheaf) M.obj)
    (ωX : RingedSpace.ModuleDerived X.obj.left.toRingedSpace)
    (e₀ : ((upperShriek f P A.plus).obj K).obj.obj ⟶
      ωX) :
    ((upperShriek f P A.plus).obj M).obj.obj ⟶
      (H_X.ihomOf
        ((RingedSpace.modulePullbackDerived f.hom.left.toShHom).obj
          ((H_Y.ihomOf M.obj.obj).obj K.obj.obj))).obj ωX :=
  dualityMap f P A H_Y H_P H_X K M hK hM_coherent ≫
    (H_X.ihomOf
      ((RingedSpace.modulePullbackDerived f.hom.left.toShHom).obj
        ((H_Y.ihomOf M.obj.obj).obj K.obj.obj))).map e₀

section NormalizedComparison

variable {S : Scheme.{u}} [IsNoetherian S]
    {X Y : Scheme.FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [MonoidalCategory (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace)]
    (HY : MonoidalClosed (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace))
    [MonoidalCategory (RingedSpace.ModuleDerived X.obj.left.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.obj.left.toRingedSpace))
    (ωY : RingedSpace.ModuleDerived Y.obj.left.toRingedSpace)
    (hY : ωY.IsDualizingComplex HY)
    (ωX : RingedSpace.ModuleDerived X.obj.left.toRingedSpace)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY hY ωX)
    (E : UpperShriekAssignment S)

/-- Normalize `E(f)(omegaY)` on the given cover, using the compactification of `E(f)`.
First compare its actual proper right-adjoint model with the normalization's geometric
owner by common refinement, then use source restriction. The base lift is identified
with `omegaY` by `N.onCover.baseIso`; no desired comparison with `omegaX` is supplied. -/
def assignmentNormalizedOnCover :
    Hom.NormalizedDualizingComplexOnCover f.hom.left HY HX ωY hY N.cover N.duality :=
  let P := E.compactification f
  let A := (E.comparisonSystem f).model P
  (N.compactificationData P A).onCover.precompose
    (((E.map f).obj N.onCover.basePlus).obj.obj)
    ((DerivedCategory.Plus.CohomologyIn.ambient
      (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace)).mapIso
        ((eqToIso (E.map_spec f)).app N.onCover.basePlus))

/-- The actual normalization package for the specified `E(f)` object. -/
def assignmentNormalizationData :
    Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY hY
      (((E.map f).obj N.onCover.basePlus).obj.obj) :=
  Hom.NormalizedDualizingComplex.RelativeData.ofOnCover
    (assignmentNormalizedOnCover f HY HX ωY hY ωX N E)

/-- The designated comparison for a general separated finite-type morphism in the
original slice. Its local components are forward and reverse normalization maps. -/
def normalizedComparison : ((E.map f).obj N.onCover.basePlus).obj.obj ⟶ ωX :=
  Hom.NormalizedDualizingComplexOnCover.comparisonHom
    (assignmentNormalizedOnCover f HY HX ωY hY ωX N E) N.onCover ≫
      eqToHom N.complex_eq

/-- Both maps of the comparison isomorphism come from Hom descent. -/
def normalizedComparisonIso : ((E.map f).obj N.onCover.basePlus).obj.obj ≅ ωX :=
  Hom.NormalizedDualizingComplexOnCover.comparisonIso
    (assignmentNormalizedOnCover f HY HX ωY hY ωX N E) N.onCover ≪≫
      eqToIso N.complex_eq

@[simp] theorem normalizedComparisonIso_hom :
    (normalizedComparisonIso f HY HX ωY hY ωX N E).hom =
      normalizedComparison f HY HX ωY hY ωX N E := rfl

/-- The designated comparison is invertible; the inverse was explicitly descended. -/
theorem normalizedComparison_isIso :
    IsIso (normalizedComparison f HY HX ωY hY ωX N E) := by
  change IsIso (normalizedComparisonIso f HY HX ωY hY ωX N E).hom
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the designated map is exactly the two normalization components. -/
theorem normalizedComparison_restrict (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.obj.left.toRingedSpace
      (N.cover.opens i)).map (normalizedComparison f HY HX ωY hY ωX N E) =
    ((assignmentNormalizedOnCover f HY HX ωY hY ωX N E).normalizationIso i).hom ≫
      (N.onCover.normalizationIso i).inv ≫
        (RingedSpace.moduleRestrictionToOpenDerived X.obj.left.toRingedSpace
          (N.cover.opens i)).map (eqToHom N.complex_eq) := by
  rw [normalizedComparison, Functor.map_comp]
  simpa only [Category.assoc] using congrArg
    (fun q ↦ q ≫ (RingedSpace.moduleRestrictionToOpenDerived X.obj.left.toRingedSpace
      (N.cover.opens i)).map (eqToHom N.complex_eq))
    (Hom.NormalizedDualizingComplexOnCover.comparisonHom_restrict
      (assignmentNormalizedOnCover f HY HX ωY hY ωX N E) N.onCover i)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse restriction is the reverse local normalization composite. -/
theorem normalizedComparisonIso_inv_restrict (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.obj.left.toRingedSpace
      (N.cover.opens i)).map
        (normalizedComparisonIso f HY HX ωY hY ωX N E).inv =
      (RingedSpace.moduleRestrictionToOpenDerived X.obj.left.toRingedSpace
        (N.cover.opens i)).map (eqToHom N.complex_eq.symm) ≫
      (N.onCover.normalizationIso i).hom ≫
      ((assignmentNormalizedOnCover f HY HX ωY hY ωX N E).normalizationIso i).inv := by
  rw [normalizedComparisonIso, Iso.trans_inv, Functor.map_comp]
  rw [Hom.NormalizedDualizingComplexOnCover.comparisonIso_inv_restrict]
  simp [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison satisfies the specified normalization square on every cover member. -/
theorem normalizedComparison_normalization (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.obj.left.toRingedSpace
      (N.cover.opens i)).map (normalizedComparison f HY HX ωY hY ωX N E) ≫
        (N.normalizationIso i).hom =
      ((assignmentNormalizedOnCover f HY HX ωY hY ωX N E).normalizationIso i).hom := by
  rw [normalizedComparison_restrict]
  simp [Hom.NormalizedDualizingComplex.RelativeData.normalizationIso, Category.assoc]

end NormalizedComparison

end AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek
