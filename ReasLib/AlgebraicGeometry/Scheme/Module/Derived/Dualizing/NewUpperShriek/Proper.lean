module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Assignment
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Duality
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver.Base
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Pseudofunctor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coherent.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.PlusModel
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.SheafyTrace.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Trace
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Uniqueness

@[expose] public section

open AlgebraicGeometry CategoryTheory
open RingedSpace.ModuleDerived.KFlat
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/-- Coherent cohomology on a locally Noetherian scheme is quasicoherent cohomology in the
unbounded derived category. -/
theorem coherentCohomology_le_quasicoherentCohomologyUnbounded (X : Scheme.{u})
    [IsLocallyNoetherian X] :
    DerivedCategory.cohomologyIn
        (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf) ≤
      DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) := by
  apply DerivedCategory.CohomologyIn.monotone
  intro F hF
  exact (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType F).mp hF |>.1

/-- The canonical inclusion from complexes with coherent cohomology to derived
quasicoherent complexes. -/
noncomputable def coherentInclusion (X : Scheme.{u}) [IsLocallyNoetherian X] :
    D[SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf] ⥤ DerivedQCoh X :=
  ObjectProperty.ιOfLE (coherentCohomology_le_quasicoherentCohomologyUnbounded X)

/-- The underlying unbounded derived object of `coherentInclusion X` is unchanged. -/
theorem coherentInclusion_obj_obj (X : Scheme.{u}) [IsLocallyNoetherian X]
    (K : D[SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf]) :
    ((coherentInclusion X).obj K).obj = K.obj := rfl

/-- The canonical passage from bounded-above coherent complexes to derived
quasicoherent complexes. -/
noncomputable def coherentMinusToDerivedQCoh (X : Scheme.{u}) [IsLocallyNoetherian X] :
    D⁻[SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf] ⥤ DerivedQCoh X :=
  DerivedCategory.Minus.CohomologyIn.toUnbounded
      (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf) ⋙ coherentInclusion X

/-- Forgetting boundedness and coherence through `coherentMinusToDerivedQCoh` leaves the
underlying derived object unchanged. -/
theorem coherentMinusToDerivedQCoh_obj_obj (X : Scheme.{u}) [IsLocallyNoetherian X]
    (K : D⁻[SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf]) :
    ((coherentMinusToDerivedQCoh X).obj K).obj = K.obj.obj := rfl

/-- The canonical passage from bounded-below coherent complexes to derived
quasicoherent complexes. -/
noncomputable def coherentPlusToDerivedQCoh (X : Scheme.{u}) [IsLocallyNoetherian X] :
    D⁺[SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf] ⥤ DerivedQCoh X :=
  coherentPlusInclusion X ⋙ DerivedCategory.Plus.CohomologyIn.toUnbounded
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)

/-- Forgetting boundedness and coherence through `coherentPlusToDerivedQCoh` leaves the
underlying derived object unchanged. -/
theorem coherentPlusToDerivedQCoh_obj_obj (X : Scheme.{u}) [IsLocallyNoetherian X]
    (K : D⁺[SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf]) :
    ((coherentPlusToDerivedQCoh X).obj K).obj = K.obj.obj := rfl

end AlgebraicGeometry.Scheme.DerivedQCoh

namespace AlgebraicGeometry.Scheme.NewUpperShriekAssignment

variable {S : Scheme.{u}} [IsNoetherian S]
variable [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
variable {H : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
variable {ωS : RingedSpace.ModuleDerived S.toRingedSpace} {hωS : ωS.IsDualizingComplex H}

/-! The specified normalized comparison is consumed on an arbitrary coherent input.
The ambient morphism is transported along `E.map_spec` and `D.map_obj_obj`; all
noncanonical compactification hypotheses remain explicit arguments. -/
noncomputable def separatedComparisonAmbientApp
    (D : NewUpperShriekAssignment S H ωS hωS) (E : UpperShriekAssignment S)
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Scheme.Hom.FiniteType f.hom.left]
    [Scheme.Hom.FiniteType (FiniteTypeSeparatedOver.homToFiniteTypeOver f).hom.left]
    (N : D.relativeNormalizationData
      (FiniteTypeSeparatedOver.homToFiniteTypeOver f))
    [HomotopyTensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [TensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [IsLocalization (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [RingedSite.Hom.DerivedAdjunction.HasPair (RingedSpace.opensRingedSiteHom
      (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [ambientPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory Y.obj.left.toRingedSpace)
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [interiorPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.ModuleDerived (Over.mk f.hom.left).left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Over.mk f.hom.left).left.toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ι (E.compactification f)).toShHom)]
    (H_P : MonoidalClosed
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace))
    (M : DerivedCoh.Plus Y.obj.left)
    (hBase : Scheme.IsDualizingComplex
      (((N.onCover.basePlus).obj.obj))) :
    ((E.map f).obj ((DerivedQCoh.coherentPlusInclusion Y.obj.left).obj M)).obj.obj ⟶
      ((D.map (FiniteTypeSeparatedOver.homToFiniteTypeOver f)).obj M).obj.obj := by
  let X₀ := FiniteTypeSeparatedOver.toFiniteTypeOver X
  let Y₀ := FiniteTypeSeparatedOver.toFiniteTypeOver Y
  letI := D.homotopyTensorDescends X₀
  letI := D.tensorDescends X₀
  letI := D.isLocalization X₀
  letI := D.homotopyTensorDescends Y₀
  letI := D.tensorDescends Y₀
  letI := D.isLocalization Y₀
  let P := E.compactification f
  let A := (E.comparisonSystem f).model P
  let M₀ := (DerivedQCoh.coherentPlusInclusion Y.obj.left).obj M
  let ambient := DerivedCategory.Plus.CohomologyIn.ambient
    (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace)
  let e₀ := (ambient.mapIso ((eqToIso (E.map_spec f)).app N.onCover.basePlus)).inv ≫
    Compactification.Of.UpperShriek.normalizedComparison f (D.closed Y₀) (D.closed X₀)
      (D.omega Y₀).obj.obj (D.moduleDualizing Y₀) (D.omega X₀).obj.obj N E
  let baseTransport :=
    (RingedSpace.modulePullbackDerived f.hom.left.toShHom).mapIso
      (((D.closed Y₀).ihomOf M.obj.obj).mapIso N.onCover.baseIso)
  exact (ambient.mapIso ((eqToIso (E.map_spec f)).app M₀)).hom ≫
    @_root_.AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek.dualityMap_postcomp
      _ _ _ _ f P A
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance (D.closed Y₀) H_P (D.closed X₀)
      N.onCover.basePlus M₀ hBase M.property (D.omega X₀).obj.obj e₀ ≫
    ((@MonoidalClosed.internalHom _ _ (D.monoidal X₀) (D.closed X₀)).map
      (Opposite.op baseTransport.inv)).app ((D.omega X₀).obj.obj) ≫
    eqToHom (D.map_obj_obj (FiniteTypeSeparatedOver.homToFiniteTypeOver f) M).symm

/-- The bounded-below coherent component obtained from the ambient canonical formula. -/
noncomputable def separatedComparisonApp
    (D : NewUpperShriekAssignment S H ωS hωS) (E : UpperShriekAssignment S)
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Scheme.Hom.FiniteType f.hom.left]
    [Scheme.Hom.FiniteType (FiniteTypeSeparatedOver.homToFiniteTypeOver f).hom.left]
    (N : D.relativeNormalizationData
      (FiniteTypeSeparatedOver.homToFiniteTypeOver f))
    [HomotopyTensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [TensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [IsLocalization (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [RingedSite.Hom.DerivedAdjunction.HasPair (RingedSpace.opensRingedSiteHom
      (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [ambientPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory Y.obj.left.toRingedSpace)
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [interiorPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.ModuleDerived (Over.mk f.hom.left).left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Over.mk f.hom.left).left.toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ι (E.compactification f)).toShHom)]
    (H_P : MonoidalClosed
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace))
    (M : DerivedCoh.Plus Y.obj.left)
    (hBase : Scheme.IsDualizingComplex
      (((N.onCover.basePlus).obj.obj))) :
    (DerivedQCoh.coherentPlusInclusion Y.obj.left ⋙ E.map f).obj M ⟶
      (D.map (FiniteTypeSeparatedOver.homToFiniteTypeOver f) ⋙
        DerivedQCoh.coherentPlusInclusion X.obj.left).obj M :=
  ObjectProperty.homMk (ObjectProperty.homMk
    (separatedComparisonAmbientApp D E f N H_P M hBase))

set_option maxHeartbeats 800000 in
/-- Naturality of the canonical general-`M` component.  The proof is the remaining
coherence statement for the displayed internal-Hom construction. -/
theorem separatedComparisonApp_naturality
    (D : NewUpperShriekAssignment S H ωS hωS) (E : UpperShriekAssignment S)
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Scheme.Hom.FiniteType f.hom.left]
    [Scheme.Hom.FiniteType (FiniteTypeSeparatedOver.homToFiniteTypeOver f).hom.left]
    (N : D.relativeNormalizationData
      (FiniteTypeSeparatedOver.homToFiniteTypeOver f))
    [HomotopyTensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [TensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [IsLocalization (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [RingedSite.Hom.DerivedAdjunction.HasPair (RingedSpace.opensRingedSiteHom
      (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [ambientPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory Y.obj.left.toRingedSpace)
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [interiorPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.ModuleDerived (Over.mk f.hom.left).left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Over.mk f.hom.left).left.toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ι (E.compactification f)).toShHom)]
    (H_P : MonoidalClosed
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace))
    (hBase : Scheme.IsDualizingComplex
      (((N.onCover.basePlus).obj.obj)))
    {M M' : DerivedCoh.Plus Y.obj.left} (g : M ⟶ M') :
    ((DerivedQCoh.coherentPlusInclusion Y.obj.left ⋙ E.map f).map g) ≫
        separatedComparisonApp D E f N H_P M' hBase =
      separatedComparisonApp D E f N H_P M hBase ≫
        ((D.map (FiniteTypeSeparatedOver.homToFiniteTypeOver f) ⋙
          DerivedQCoh.coherentPlusInclusion X.obj.left).map g) := by
  sorry

set_option maxHeartbeats 800000 in
/-- The specified general separated comparison on bounded-below coherent complexes. -/
noncomputable def separatedComparison
    (D : NewUpperShriekAssignment S H ωS hωS) (E : UpperShriekAssignment S)
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Scheme.Hom.FiniteType f.hom.left]
    [Scheme.Hom.FiniteType (FiniteTypeSeparatedOver.homToFiniteTypeOver f).hom.left]
    (N : D.relativeNormalizationData
      (FiniteTypeSeparatedOver.homToFiniteTypeOver f))
    [HomotopyTensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [TensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [IsLocalization (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [RingedSite.Hom.DerivedAdjunction.HasPair (RingedSpace.opensRingedSiteHom
      (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [ambientPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory Y.obj.left.toRingedSpace)
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [interiorPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.ModuleDerived (Over.mk f.hom.left).left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Over.mk f.hom.left).left.toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ι (E.compactification f)).toShHom)]
    (H_P : MonoidalClosed
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace))
    (hBase : Scheme.IsDualizingComplex
      (((N.onCover.basePlus).obj.obj))) :
    (DerivedQCoh.coherentPlusInclusion Y.obj.left ⋙ E.map f) ⟶
      (D.map (FiniteTypeSeparatedOver.homToFiniteTypeOver f) ⋙
        DerivedQCoh.coherentPlusInclusion X.obj.left) where
  app M := separatedComparisonApp D E f N H_P M hBase
  naturality _ _ g := separatedComparisonApp_naturality D E f N H_P hBase g

@[simp] theorem separatedComparison_app
    (D : NewUpperShriekAssignment S H ωS hωS) (E : UpperShriekAssignment S)
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Scheme.Hom.FiniteType f.hom.left]
    [Scheme.Hom.FiniteType (FiniteTypeSeparatedOver.homToFiniteTypeOver f).hom.left]
    (N : D.relativeNormalizationData
      (FiniteTypeSeparatedOver.homToFiniteTypeOver f))
    [HomotopyTensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [TensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [IsLocalization (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [RingedSite.Hom.DerivedAdjunction.HasPair (RingedSpace.opensRingedSiteHom
      (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [ambientPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory Y.obj.left.toRingedSpace)
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [interiorPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.ModuleDerived (Over.mk f.hom.left).left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Over.mk f.hom.left).left.toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ι (E.compactification f)).toShHom)]
    (H_P : MonoidalClosed
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace))
    (hBase : Scheme.IsDualizingComplex
      (((N.onCover.basePlus).obj.obj))) (M : DerivedCoh.Plus Y.obj.left) :
    (D.separatedComparison E f N H_P hBase).app M =
      D.separatedComparisonApp E f N H_P M hBase := rfl

section SeparatedComparisonIso

variable (D : NewUpperShriekAssignment S H ωS hωS) (E : UpperShriekAssignment S)
  {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
  [Scheme.Hom.FiniteType f.hom.left]
  [Scheme.Hom.FiniteType (FiniteTypeSeparatedOver.homToFiniteTypeOver f).hom.left]
  (N : D.relativeNormalizationData
    (FiniteTypeSeparatedOver.homToFiniteTypeOver f))
  [HomotopyTensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
  [TensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
  [IsLocalization (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
  [RingedSite.Hom.DerivedAdjunction.HasPair (RingedSpace.opensRingedSiteHom
    (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
  [ambientPullbackMonoidal : @Functor.Monoidal
    (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace) _
      (RingedSpace.ModuleDerived.monoidalCategory Y.obj.left.toRingedSpace)
    (RingedSpace.ModuleDerived
      (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
      (RingedSpace.ModuleDerived.monoidalCategory
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
    (RingedSpace.modulePullbackDerived
      (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
  [interiorPullbackMonoidal : @Functor.Monoidal
    (RingedSpace.ModuleDerived
      (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
      (RingedSpace.ModuleDerived.monoidalCategory
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
    (RingedSpace.ModuleDerived (Over.mk f.hom.left).left.toRingedSpace) _
      (RingedSpace.ModuleDerived.monoidalCategory
        (Over.mk f.hom.left).left.toRingedSpace)
    (RingedSpace.modulePullbackDerived
      (Compactification.Of.ι (E.compactification f)).toShHom)]
  (H_P : MonoidalClosed
    (RingedSpace.ModuleDerived
      (Compactification.Of.ambient (E.compactification f)).toRingedSpace))
  (hBase : Scheme.IsDualizingComplex (((N.onCover.basePlus).obj.obj)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Invertibility follows componentwise from duality and the specified normalization map. -/
theorem separatedComparison_isIso :
    IsIso (D.separatedComparison E f N H_P hBase) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro M
  apply (ObjectProperty.isIso_hom_iff _).mp
  apply (ObjectProperty.isIso_hom_iff _).mp
  change IsIso (D.separatedComparisonAmbientApp E f N H_P M hBase)
  let X₀ := FiniteTypeSeparatedOver.toFiniteTypeOver X
  let Y₀ := FiniteTypeSeparatedOver.toFiniteTypeOver Y
  letI := D.homotopyTensorDescends X₀
  letI := D.tensorDescends X₀
  letI := D.isLocalization X₀
  letI := D.homotopyTensorDescends Y₀
  letI := D.tensorDescends Y₀
  letI := D.isLocalization Y₀
  let P := E.compactification f
  let A := (E.comparisonSystem f).model P
  let M₀ := (DerivedQCoh.coherentPlusInclusion Y.obj.left).obj M
  let ambient := DerivedCategory.Plus.CohomologyIn.ambient
    (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace)
  let e₀ := (ambient.mapIso ((eqToIso (E.map_spec f)).app N.onCover.basePlus)).symm ≪≫
    Compactification.Of.UpperShriek.normalizedComparisonIso f (D.closed Y₀) (D.closed X₀)
      (D.omega Y₀).obj.obj (D.moduleDualizing Y₀) (D.omega X₀).obj.obj N E
  let baseTransport :=
    (RingedSpace.modulePullbackDerived f.hom.left.toShHom).mapIso
      (((D.closed Y₀).ihomOf M.obj.obj).mapIso N.onCover.baseIso)
  let eDual := @asIso _ _ _ _ _
    (Compactification.Of.UpperShriek.dualityMap_isIso f P A
      (D.closed Y₀) H_P (D.closed X₀) N.onCover.basePlus M₀ hBase M.property)
  let e := ambient.mapIso ((eqToIso (E.map_spec f)).app M₀) ≪≫ eDual ≪≫
    ((D.closed X₀).ihomOf
      ((RingedSpace.modulePullbackDerived f.hom.left.toShHom).obj
        (((D.closed Y₀).ihomOf M.obj.obj).obj N.onCover.basePlus.obj.obj))).mapIso e₀ ≪≫
    ((@MonoidalClosed.internalHom _ _ (D.monoidal X₀) (D.closed X₀)).mapIso
      baseTransport.symm.op).app (D.omega X₀).obj.obj ≪≫
    eqToIso (D.map_obj_obj (FiniteTypeSeparatedOver.homToFiniteTypeOver f) M).symm
  have he : e.hom = D.separatedComparisonAmbientApp E f N H_P M hBase := by
    simp only [e, eDual, e₀, baseTransport, ambient, M₀, P, A, X₀, Y₀,
      separatedComparisonAmbientApp,
      Compactification.Of.UpperShriek.dualityMap_postcomp, Iso.trans_hom,
      Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.op_hom, asIso_hom,
      Compactification.Of.UpperShriek.normalizedComparisonIso_hom, eqToIso.hom,
      Category.assoc]
    rfl
  rw [← he]
  exact e.isIso_hom

set_option maxHeartbeats 800000 in
/-- The natural isomorphism associated to the specified comparison. -/
noncomputable def separatedComparisonIso :
    (DerivedQCoh.coherentPlusInclusion Y.obj.left ⋙ E.map f) ≅
      (D.map (FiniteTypeSeparatedOver.homToFiniteTypeOver f) ⋙
        DerivedQCoh.coherentPlusInclusion X.obj.left) :=
  @asIso _ _ _ _ (D.separatedComparison E f N H_P hBase)
    (D.separatedComparison_isIso E f N H_P hBase)


@[simp] theorem separatedComparisonIso_hom :
    (D.separatedComparisonIso E f N H_P hBase).hom =
      D.separatedComparison E f N H_P hBase := rfl

/-- The component formula after forgetting boundedness and quasicoherence. -/
@[simp] theorem separatedComparison_app_hom (M : DerivedCoh.Plus Y.obj.left) :
    ((D.separatedComparison E f N H_P hBase).app M).hom.hom =
      D.separatedComparisonAmbientApp E f N H_P M hBase := rfl

include N H_P hBase in
/-- The former objectwise conclusion follows from the specified natural isomorphism
when the actual normalization data are supplied. No isomorphism is chosen from a Prop. -/
theorem map_obj_isIsomorphic_upperShriek_of_normalization
    (M : DerivedCoh.Plus Y.obj.left) :
    IsIsomorphic
      ((D.map (FiniteTypeSeparatedOver.homToFiniteTypeOver f)).obj M).obj.obj
      ((E.map f).obj ((DerivedQCoh.coherentPlusInclusion Y.obj.left).obj M)).obj.obj :=
  ⟨((DerivedCategory.Plus.CohomologyIn.ambient
      (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace)).mapIso
        ((D.separatedComparisonIso E f N H_P hBase).app M)).symm⟩

/-- Evaluate new upper shriek of omega at the pullback of its canonical homothety.
The unit map is the composite of the two specified monoidal pullbacks in the
compactification, transported by `pullbackFactorIso`. Thus the evaluation uses
exactly the monoidal structures used by the comparison. -/
noncomputable def separatedOmegaEvaluation :
    ((D.map (FiniteTypeSeparatedOver.homToFiniteTypeOver f)).obj
      (D.omega (FiniteTypeSeparatedOver.toFiniteTypeOver Y))).obj.obj ⟶
        (D.omega (FiniteTypeSeparatedOver.toFiniteTypeOver X)).obj.obj := by
  let X₀ := FiniteTypeSeparatedOver.toFiniteTypeOver X
  let Y₀ := FiniteTypeSeparatedOver.toFiniteTypeOver Y
  letI := D.homotopyTensorDescends X₀
  letI := D.tensorDescends X₀
  letI := D.isLocalization X₀
  letI := D.homotopyTensorDescends Y₀
  letI := D.tensorDescends Y₀
  letI := D.isLocalization Y₀
  let P := E.compactification f
  let p := RingedSpace.modulePullbackDerived (Compactification.Of.ambientMorphism P).toShHom
  let q := RingedSpace.modulePullbackDerived (Compactification.Of.ι P).toShHom
  let ωY := (DerivedQCoh.coherentPlusInclusion Y.obj.left).obj (D.omega Y₀)
  let DYω : DerivedQCoh Y.obj.left :=
    ⟨((D.closed Y₀).ihomOf ωY.obj.obj).obj ωY.obj.obj,
      Compactification.Of.UpperShriek.dualOfCoherent_isQuasicoherent
        (D.closed Y₀) ωY ωY (D.dualizing Y₀) (D.omega Y₀).property⟩
  let δ := (Functor.Monoidal.εIso q).hom ≫
    q.map ((Functor.Monoidal.εIso p).hom ≫
      p.map (@MonoidalClosed.curry' _ _ (D.monoidal Y₀) _ _
        ((D.closed Y₀).closed (D.omega Y₀).obj.obj) (𝟙 (D.omega Y₀).obj.obj))) ≫
    ((DerivedQCoh.inclusion X.obj.left).mapIso
      ((Compactification.Of.UpperShriek.pullbackFactorIso f P).app DYω)).hom
  exact eqToHom (D.map_obj_obj (FiniteTypeSeparatedOver.homToFiniteTypeOver f)
      (D.omega Y₀)) ≫
    ((@MonoidalClosed.internalHom _ _ (D.monoidal X₀) (D.closed X₀)).map
      (Opposite.op δ)).app (D.omega X₀).obj.obj ≫
    (@MonoidalClosed.unitIsoSelf _ _ (D.monoidal X₀) (D.omega X₀).obj.obj
      ((D.closed X₀).closed _)).hom


end SeparatedComparisonIso

/-- On omega, evaluation of the general comparison is the designated normalization
map. The source transport is the old functor applied to `N.onCover.baseIso.inv`.
This is the normalization compatibility square, rather than just an app-unfolding rule. -/
theorem separatedComparison_omega
    (D : NewUpperShriekAssignment S H ωS hωS) (E : UpperShriekAssignment S)
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    [Scheme.Hom.FiniteType f.hom.left]
    [Scheme.Hom.FiniteType (FiniteTypeSeparatedOver.homToFiniteTypeOver f).hom.left]
    (N : D.relativeNormalizationData
      (FiniteTypeSeparatedOver.homToFiniteTypeOver f))
    [HomotopyTensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [TensorDescends (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [IsLocalization (Compactification.Of.ambient (E.compactification f)).toRingedSpace]
    [RingedSite.Hom.DerivedAdjunction.HasPair (RingedSpace.opensRingedSiteHom
      (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [ambientPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory Y.obj.left.toRingedSpace)
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ambientMorphism (E.compactification f)).toShHom)]
    [interiorPullbackMonoidal : @Functor.Monoidal
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Compactification.Of.ambient (E.compactification f)).toRingedSpace)
      (RingedSpace.ModuleDerived (Over.mk f.hom.left).left.toRingedSpace) _
        (RingedSpace.ModuleDerived.monoidalCategory
          (Over.mk f.hom.left).left.toRingedSpace)
      (RingedSpace.modulePullbackDerived
        (Compactification.Of.ι (E.compactification f)).toShHom)]
    (H_P : MonoidalClosed
      (RingedSpace.ModuleDerived
        (Compactification.Of.ambient (E.compactification f)).toRingedSpace))
    (hBase : Scheme.IsDualizingComplex
      (((N.onCover.basePlus).obj.obj))) :
    ((D.separatedComparison E f N H_P hBase).app
        (D.omega (FiniteTypeSeparatedOver.toFiniteTypeOver Y))).hom.hom ≫
      D.separatedOmegaEvaluation E f =
    ((E.map f).map (ObjectProperty.homMk
      (ObjectProperty.homMk N.onCover.baseIso.inv))).hom.hom ≫
      Compactification.Of.UpperShriek.normalizedComparison f
        (D.closed (FiniteTypeSeparatedOver.toFiniteTypeOver Y))
        (D.closed (FiniteTypeSeparatedOver.toFiniteTypeOver X))
        (D.omega (FiniteTypeSeparatedOver.toFiniteTypeOver Y)).obj.obj
        (D.moduleDualizing (FiniteTypeSeparatedOver.toFiniteTypeOver Y))
        (D.omega (FiniteTypeSeparatedOver.toFiniteTypeOver X)).obj.obj N E := by
  sorry


/-- A proper right-adjoint model takes bounded-below coherent inputs to objects with
bounded-below coherent cohomology. -/
theorem properRestriction_coherent {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeOver S} (f : X ⟶ Y)
    [IsProper f.hom.left] (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (K : D⁺[SheafOfModules.isCoherent Y.obj.left.toRingedSpace.ringCatSheaf]) :
    DerivedCategory.Plus.cohomologyIn
      (SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf)
      (((DerivedQCoh.coherentPlusInclusion Y.obj.left ⋙ A.plus) ⋙
        (DerivedCategory.Plus.cohomologyIn
          (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace)).ι).obj K) := sorry

/-- The restriction of a chosen proper right adjoint to bounded-below coherent objects. -/
noncomputable def properRestriction {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeOver S} (f : X ⟶ Y)
    [IsProper f.hom.left] (A : DerivedQCoh.PlusRightAdjoint f.hom.left) :
    D⁺[SheafOfModules.isCoherent Y.obj.left.toRingedSpace.ringCatSheaf] ⥤
      D⁺[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf] :=
  (DerivedCategory.Plus.cohomologyIn
    (SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf)).lift
      ((DerivedQCoh.coherentPlusInclusion Y.obj.left ⋙ A.plus) ⋙
        (DerivedCategory.Plus.cohomologyIn
          (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace)).ι)
      (properRestriction_coherent f A)

/-- The underlying bounded-below derived object of the proper restriction is the value of
the chosen bounded-below right-adjoint model. -/
theorem properRestriction_obj_obj {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeOver S} (f : X ⟶ Y)
    [IsProper f.hom.left] (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (K : D⁺[SheafOfModules.isCoherent Y.obj.left.toRingedSpace.ringCatSheaf]) :
    ((properRestriction f A).obj K).obj =
      (A.plus.obj ((DerivedQCoh.coherentPlusInclusion Y.obj.left).obj K)).obj := rfl

/-- Forgetting all boundedness and cohomology conditions identifies the proper restriction
with the bounded-below right-adjoint model. -/
theorem properRestriction_obj_obj_obj
    {X Y : FiniteTypeOver S} (f : X ⟶ Y) [IsProper f.hom.left]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left) (M : DerivedCoh.Plus Y.obj.left) :
    ((properRestriction f A).obj M).obj.obj =
      (A.plus.obj ((DerivedQCoh.coherentPlusInclusion Y.obj.left).obj M)).obj.obj := rfl

/-- Forgetting all boundedness and cohomology conditions identifies the proper restriction
with the bounded-below right-adjoint model. -/
noncomputable def properRestrictionToPlusAmbientIso
    {X Y : FiniteTypeOver S} (f : X ⟶ Y) [IsProper f.hom.left]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left) (M : DerivedCoh.Plus Y.obj.left) :
    ((properRestriction f A).obj M).obj.obj ≅
      (A.plus.obj ((DerivedQCoh.coherentPlusInclusion Y.obj.left).obj M)).obj.obj :=
  eqToIso (properRestriction_obj_obj_obj f A M)

section ProperComparison

variable (D : NewUpperShriekAssignment S H ωS hωS)
  {X Y : FiniteTypeOver S} (f : X ⟶ Y) [IsProper f.hom.left]

/-- The fixed opens-site monoidal pullback associated to the assignment's K-flat tensor. -/
abbrev properPullbackMonoidal : @Functor.Monoidal
    (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace) _ (D.monoidal Y)
    (RingedSpace.ModuleDerived X.obj.left.toRingedSpace) _ (D.monoidal X)
    (RingedSpace.modulePullbackDerived f.hom.left.toShHom) := by
  letI := D.homotopyTensorDescends X
  letI := D.tensorDescends X
  letI := D.isLocalization X
  letI := D.homotopyTensorDescends Y
  letI := D.tensorDescends Y
  letI := D.isLocalization Y
  exact RingedSpace.modulePullbackDerived.opensSiteMonoidal f.hom.left.toShHom

/-- The counit for the proper comparison, on an arbitrary bounded-below coherent `M`.
It is the normalized sheafy-duality map for `Lf* D_Y M`, followed by the dual
of the pullback unit and inverse canonical biduality of `M`. The monoidal
pullback is the fixed opens-site construction. -/
def properComparisonCounit (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f) (M : DerivedCoh.Plus Y.obj.left) :
    (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj
      ((D.map f).obj M).obj.obj ⟶ M.obj.obj :=
  @DerivedQCoh.normalizedDualizingSheafyTraceMap
    S _ X Y f inferInstance inferInstance H
    (D.homotopyTensorDescends X) (D.tensorDescends X) (D.isLocalization X)
    (D.homotopyTensorDescends Y) (D.tensorDescends Y) (D.isLocalization Y)
    (D.closed X) (D.closed Y) ωS hωS
    ((DerivedQCoh.coherentPlusToDerivedQCoh X.obj.left).obj (D.omega X))
    ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))
    (DerivedQCoh.pullbackPushforwardAdjunctionHasPair f.hom.left)
    (D.properPullbackMonoidal f)
    (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized X)
    (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized Y)
    A N ((DerivedQCoh.coherentInclusion X.obj.left).obj (D.pullbackDualCoherent f M)) ≫
  (D.dual Y).map (Opposite.op
    ((RingedSpace.moduleDerivedAdjunction f.hom.left.toShHom).unit.app
      ((D.dual Y).obj (Opposite.op M.obj.obj)))) ≫
  (D.coherentBidualIso Y (coherentOfPlus Y M)).inv

/-- The comparison component is the adjoint transpose of the displayed normalized
counit, transported back through the actual bounded-below right-adjoint model. -/
def properComparisonApp (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f) (M : DerivedCoh.Plus Y.obj.left) :
    (D.map f).obj M ⟶ (properRestriction f A).obj M :=
  ObjectProperty.homMk (ObjectProperty.homMk
    ((A.adjunction.homEquiv
      ((DerivedQCoh.coherentPlusToDerivedQCoh X.obj.left).obj ((D.map f).obj M))
      ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj M)
      (ObjectProperty.homMk (D.properComparisonCounit f A N M))).hom ≫
    ((DerivedQCoh.inclusion X.obj.left).mapIso
      (A.restrictionIso.app ((DerivedQCoh.coherentPlusInclusion Y.obj.left).obj M))).inv ≫
    (properRestrictionToPlusAmbientIso f A M).inv))

/-- Naturality of the specified transpose in the general coherent input. -/
theorem properComparisonApp_naturality (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f) {M M' : DerivedCoh.Plus Y.obj.left} (g : M ⟶ M') :
    (D.map f).map g ≫ D.properComparisonApp f A N M' =
      D.properComparisonApp f A N M ≫ (properRestriction f A).map g := sorry

/-- The fixed natural comparison from new upper shriek to the actual proper right adjoint.
The normalization datum is explicit; no arbitrary comparison is an input. -/
def properComparison (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f) : D.map f ⟶ properRestriction f A where
  app M := D.properComparisonApp f A N M
  naturality _ _ g := D.properComparisonApp_naturality f A N g

/-- The general-`M` component formula, with its adjunction, duality and bidual maps
exposed by `properComparisonApp` and `properComparisonCounit`. -/
@[simp] theorem properComparison_app (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f) (M : DerivedCoh.Plus Y.obj.left) :
    (D.properComparison f A N).app M = D.properComparisonApp f A N M := rfl

/-- Proper duality makes the specified natural transformation invertible.
This is a property of an already constructed arrow, not a choice of comparison. -/
theorem properComparison_isIso (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f) : IsIso (D.properComparison f A N) := sorry

/-- The natural isomorphism assembled from the fixed proper comparison and its unique inverse. -/
def properComparisonIso (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f) : D.map f ≅ properRestriction f A :=
  @asIso _ _ _ _ (D.properComparison f A N) (D.properComparison_isIso f A N)

@[simp] theorem properComparisonIso_hom (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f) :
    (D.properComparisonIso f A N).hom = D.properComparison f A N := rfl

end ProperComparison

/-- The proper natural comparison, with the relative normalization supplied as actual data. -/
theorem properRestriction_isIsomorphic
    (D : NewUpperShriekAssignment S H ωS hωS)
    {X Y : FiniteTypeOver S} (f : X ⟶ Y)
    [IsProper f.hom.left] (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f) :
    IsIsomorphic (D.map f) (properRestriction f A) :=
  ⟨D.properComparisonIso f A N⟩

/-- The comparison with a chosen proper right adjoint, after forgetting the bounded and
coherent subcategories. -/
noncomputable def properRestrictionAmbientIso
    (D : NewUpperShriekAssignment S H ωS hωS)
    {X Y : FiniteTypeOver S} (f : X ⟶ Y) [IsProper f.hom.left]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f)
    (M : DerivedCoh.Plus Y.obj.left) :
    ((D.map f).obj M).obj.obj ≅
      (A.right.obj ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj M)).obj :=
    (DerivedCategory.Plus.CohomologyIn.ambient
      (SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf)).mapIso
      ((D.properComparisonIso f A N).app M) ≪≫
    properRestrictionToPlusAmbientIso f A M ≪≫
    (DerivedQCoh.inclusion X.obj.left).mapIso
      (A.restrictionIso.app ((DerivedQCoh.coherentPlusInclusion Y.obj.left).obj M))

/-- The proper trace morphism for new upper shriek, obtained by transporting the named
right-adjoint trace morphism through the fixed normalized comparison with `D.map f`. -/
noncomputable def properTraceMap
    (D : NewUpperShriekAssignment S H ωS hωS)
    {X Y : FiniteTypeOver S} (f : X ⟶ Y) [IsProper f.hom.left]
    [RingedSite.Hom.DerivedAdjunction.HasPair
      (RingedSpace.opensRingedSiteHom f.hom.left.toShHom)]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f)
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf])
    (M : DerivedCoh.Plus Y.obj.left) :
    (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj
        ((@MonoidalClosed.ihomOf _ _ (D.monoidal X) (D.closed X) K.obj.obj).obj
          ((D.map f).obj M).obj.obj) ⟶
      (@MonoidalClosed.ihomOf _ _ (D.monoidal Y) (D.closed Y)
        ((RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj K.obj.obj)).obj
          M.obj.obj :=
  (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).map
      ((@MonoidalClosed.ihomOf _ _ (D.monoidal X) (D.closed X) K.obj.obj).map
        (D.properRestrictionAmbientIso f A N M).hom) ≫
    @DerivedQCoh.canonicalUncoheratedSheafyTraceMap X.obj.left Y.obj.left f.hom.left
      inferInstance inferInstance inferInstance
      (D.homotopyTensorDescends X) (D.tensorDescends X) (D.isLocalization X)
      (D.homotopyTensorDescends Y) (D.tensorDescends Y) (D.isLocalization Y)
      (D.closed X) (D.closed Y) inferInstance A.right A.adjunction
      ((DerivedQCoh.coherentMinusToDerivedQCoh X.obj.left).obj K)
      ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj M)

set_option backward.isDefEq.respectTransparency false in
/-- Proper sheafy duality for `K ∈ D⁻_Coh` and `M ∈ D⁺_Coh`. Invertibility is transported
from the canonical sheafy trace using the same fixed opens-site monoidal structure. -/
theorem properTraceMap_isIso
    (D : NewUpperShriekAssignment S H ωS hωS)
    {X Y : FiniteTypeOver S} (f : X ⟶ Y) [IsProper f.hom.left]
    [RingedSite.Hom.DerivedAdjunction.HasPair
      (RingedSpace.opensRingedSiteHom f.hom.left.toShHom)]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f)
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf])
    (M : DerivedCoh.Plus Y.obj.left) :
    IsIso (D.properTraceMap f A N K M) := by
  letI := D.homotopyTensorDescends X
  letI := D.tensorDescends X
  letI := D.isLocalization X
  letI := D.homotopyTensorDescends Y
  letI := D.tensorDescends Y
  letI := D.isLocalization Y
  letI := D.closed X
  letI := D.closed Y
  let L := (DerivedQCoh.coherentMinusToDerivedQCoh X.obj.left).obj K
  let Q := (DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj M
  letI : Fact ((t.minus : ObjectProperty
      (RingedSpace.ModuleDerived X.obj.left.toRingedSpace)) L.obj) := ⟨K.obj.property⟩
  letI : Fact (DerivedCategory.cohomologyIn
      (SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf) L.obj) := ⟨K.property⟩
  letI : Fact ((t.plus : ObjectProperty
      (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace)) Q.obj) := ⟨M.obj.property⟩
  letI := DerivedQCoh.canonicalUncoheratedSheafyTraceMapIsIsoOfProper
    f.hom.left A.right A.adjunction L Q
  let e := (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).mapIso
    (((D.closed X).ihomOf K.obj.obj).mapIso (D.properRestrictionAmbientIso f A N M))
  letI : IsIso e.hom := e.isIso_hom
  change IsIso (e.hom ≫ DerivedQCoh.canonicalUncoheratedSheafyTraceMap
    f.hom.left A.right A.adjunction L Q)
  exact IsIso.comp_isIso' e.isIso_hom
    (DerivedQCoh.canonicalUncoheratedSheafyTraceMapIsIsoOfProper
      f.hom.left A.right A.adjunction L Q)

/-- The proper trace map is exactly the explicit transport of the named sheafy trace through
the fixed normalized comparison. -/
theorem properTraceMap_eq_transport
    (D : NewUpperShriekAssignment S H ωS hωS)
    {X Y : FiniteTypeOver S} (f : X ⟶ Y) [IsProper f.hom.left]
    [RingedSite.Hom.DerivedAdjunction.HasPair
      (RingedSpace.opensRingedSiteHom f.hom.left.toShHom)]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : D.relativeNormalizationData f)
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf])
    (M : DerivedCoh.Plus Y.obj.left) :
    D.properTraceMap f A N K M =
      (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).map
        ((@MonoidalClosed.ihomOf _ _ (D.monoidal X) (D.closed X) K.obj.obj).map
          (D.properRestrictionAmbientIso f A N M).hom) ≫
      @DerivedQCoh.canonicalUncoheratedSheafyTraceMap X.obj.left Y.obj.left f.hom.left
        inferInstance inferInstance inferInstance
        (D.homotopyTensorDescends X) (D.tensorDescends X) (D.isLocalization X)
        (D.homotopyTensorDescends Y) (D.tensorDescends Y) (D.isLocalization Y)
        (D.closed X) (D.closed Y) inferInstance A.right A.adjunction
        ((DerivedQCoh.coherentMinusToDerivedQCoh X.obj.left).obj K)
        ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj M) := rfl

section ProperTraceFormulas

variable (D : NewUpperShriekAssignment S H ωS hωS)
  {X Y : FiniteTypeOver S} (f : X ⟶ Y) [IsProper f.hom.left]
  (A : DerivedQCoh.PlusRightAdjoint f.hom.left) (N : D.relativeNormalizationData f)

/-- The actual right-adjoint counit transported along the specified natural comparison.
The comparison, its normalization and the adjunction are fixed data, so rescaling an
unrelated objectwise isomorphism cannot change this arrow. -/
noncomputable def properTraceCounit (M : DerivedCoh.Plus Y.obj.left) :
    (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj
      ((D.map f).obj M).obj.obj ⟶ M.obj.obj :=
  (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).map
      (D.properRestrictionAmbientIso f A N M).hom ≫
    ((DerivedQCoh.pushforwardCohomologyIn.inclusionIso f.hom.left).inv.app
      (A.right.obj ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj M)) ≫
    (DerivedQCoh.inclusion Y.obj.left).map
      (A.adjunction.counit.app ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj M)))

/-- The specified normalized comparison on omega, in the ambient derived category.
Its inverse is the unique inverse of the named normalized comparison morphism. -/
noncomputable def properNormalizedComparisonIso :
    (A.right.obj ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))).obj ≅
      (D.omega X).obj.obj :=
  (DerivedQCoh.inclusion X.obj.left).mapIso
    (@DerivedQCoh.normalizedDualizingRightAdjointIso
      S _ X Y f inferInstance inferInstance H
      (D.homotopyTensorDescends X) (D.tensorDescends X) (D.isLocalization X)
      (D.homotopyTensorDescends Y) (D.tensorDescends Y) (D.isLocalization Y)
      (D.closed X) (D.closed Y) ωS hωS
      ((DerivedQCoh.coherentPlusToDerivedQCoh X.obj.left).obj (D.omega X))
      ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))
      (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized X)
      (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized Y) A N)

/-- The omega component of the fixed proper comparison, followed by the specified
normalization of the actual right adjoint. No object is selected from `IsIsomorphic`. -/
noncomputable def properOmegaIso :
    ((D.map f).obj (D.omega Y)).obj.obj ≅ (D.omega X).obj.obj :=
  D.properRestrictionAmbientIso f A N (D.omega Y) ≪≫
    D.properNormalizedComparisonIso f A N

/-- The omega comparison uses the omega component of the specified natural comparison. -/
@[simp] theorem properOmegaIso_hom :
    (D.properOmegaIso f A N).hom =
      (D.properRestrictionAmbientIso f A N (D.omega Y)).hom ≫
        (D.properNormalizedComparisonIso f A N).hom := rfl

/-- The normalized trace is the actual counit transported across the specified
normalized comparison on omega. -/
noncomputable def properNormalizedTrace :
    (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj (D.omega X).obj.obj ⟶
      (D.omega Y).obj.obj :=
  (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).map
      (D.properNormalizedComparisonIso f A N).inv ≫
    ((DerivedQCoh.pushforwardCohomologyIn.inclusionIso f.hom.left).inv.app
      (A.right.obj ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))) ≫
    (DerivedQCoh.inclusion Y.obj.left).map
      (A.adjunction.counit.app
        ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))))

set_option backward.isDefEq.respectTransparency false in
/-- Agreement with the normalized-dualizing trace owner, including the canonical
comparison between quasicoherent and ambient pushforward. -/
theorem properNormalizedTrace_eq :
    D.properNormalizedTrace f A N =
      (DerivedQCoh.pushforwardCohomologyIn.inclusionIso f.hom.left).inv.app
          ((DerivedQCoh.coherentPlusToDerivedQCoh X.obj.left).obj (D.omega X)) ≫
        (DerivedQCoh.inclusion Y.obj.left).map
          (@DerivedQCoh.normalizedDualizingTrace
            S _ X Y f inferInstance inferInstance H
            (D.homotopyTensorDescends X) (D.tensorDescends X) (D.isLocalization X)
            (D.homotopyTensorDescends Y) (D.tensorDescends Y) (D.isLocalization Y)
            (D.closed X) (D.closed Y) ωS hωS
            ((DerivedQCoh.coherentPlusToDerivedQCoh X.obj.left).obj (D.omega X))
            ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))
            (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized X)
            (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized Y) A N) := by
  let e := @DerivedQCoh.normalizedDualizingRightAdjointIso
    S _ X Y f inferInstance inferInstance H
    (D.homotopyTensorDescends X) (D.tensorDescends X) (D.isLocalization X)
    (D.homotopyTensorDescends Y) (D.tensorDescends Y) (D.isLocalization Y)
    (D.closed X) (D.closed Y) ωS hωS
    ((DerivedQCoh.coherentPlusToDerivedQCoh X.obj.left).obj (D.omega X))
    ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))
    (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized X)
    (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized Y) A N
  let QX := (DerivedQCoh.coherentPlusToDerivedQCoh X.obj.left).obj (D.omega X)
  let QY := (DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y)
  let P := RingedSpace.moduleDerivedPushforward f.hom.left.toShHom
  let U := DerivedQCoh.inclusion X.obj.left
  let V := DerivedQCoh.inclusion Y.obj.left
  let α := DerivedQCoh.pushforwardCohomologyIn.inclusionIso f.hom.left
  have h : P.map (U.map e.inv) ≫ α.inv.app (A.right.obj QY) =
      α.inv.app QX ≫ V.map ((DerivedQCoh.pushforwardCohomologyIn f.hom.left).map e.inv) :=
    α.inv.naturality e.inv
  change P.map (U.map e.inv) ≫ α.inv.app (A.right.obj QY) ≫
      V.map (A.adjunction.counit.app QY) =
    α.inv.app QX ≫ V.map
      ((DerivedQCoh.pushforwardCohomologyIn f.hom.left).map e.inv ≫ A.adjunction.counit.app QY)
  erw [Functor.map_comp, ← Category.assoc, h, Category.assoc]

variable [RingedSite.Hom.DerivedAdjunction.HasPair
  (RingedSpace.opensRingedSiteHom f.hom.left.toShHom)]

/-- Specialize the fixed opens-site internal-Hom comparison to the assignment's
explicit K-flat tensor and closed structures. -/
noncomputable def properSheafyTraceComparison
    (L V : RingedSpace.ModuleDerived X.obj.left.toRingedSpace) :
    (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj
        (((D.closed X).ihomOf L).obj V) ⟶
      ((D.closed Y).ihomOf
        ((RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj L)).obj
          ((RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj V) :=
  @DerivedQCoh.canonicalSheafyTraceComparison X.obj.left Y.obj.left f.hom.left
    (D.homotopyTensorDescends X) (D.tensorDescends X) (D.isLocalization X)
    (D.homotopyTensorDescends Y) (D.tensorDescends Y) (D.isLocalization Y)
    (D.closed X) (D.closed Y) inferInstance L V

set_option backward.isDefEq.respectTransparency false in
/-- The source-facing proper trace is the canonical internal-Hom comparison followed
by the actual transported counit. -/
theorem properTraceMap_eq_counit
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf])
    (M : DerivedCoh.Plus Y.obj.left) :
    D.properTraceMap f A N K M =
      D.properSheafyTraceComparison f K.obj.obj
          ((D.map f).obj M).obj.obj ≫
        ((D.closed Y).ihomOf
          ((RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj K.obj.obj)).map
          (D.properTraceCounit f A N M) := by
  letI := D.homotopyTensorDescends X
  letI := D.tensorDescends X
  letI := D.isLocalization X
  letI := D.homotopyTensorDescends Y
  letI := D.tensorDescends Y
  letI := D.isLocalization Y
  letI := D.closed X
  letI := D.closed Y
  exact DerivedQCoh.canonicalSheafyTraceComparison_postcomp f.hom.left K.obj.obj
    (D.properRestrictionAmbientIso f A N M).hom
    ((DerivedQCoh.pushforwardCohomologyIn.inclusionIso f.hom.left).inv.app
      (A.right.obj ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj M)) ≫
      (DerivedQCoh.inclusion Y.obj.left).map
        (A.adjunction.counit.app ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj M)))

/-- The canonical normalized sheafy trace on an arbitrary quasicoherent input, as in
Stacks Example 48.20.11. The generic normalized trace owner is specialized internally
to the fixed opens-site monoidal pullback. -/
noncomputable def properNormalizedSheafyTraceMap (L : DerivedQCoh X.obj.left) :
    (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj
        (((D.closed X).ihomOf L.obj).obj (D.omega X).obj.obj) ⟶
      ((D.closed Y).ihomOf
        ((RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj L.obj)).obj
          (D.omega Y).obj.obj :=
  (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).map
      (((D.closed X).ihomOf L.obj).map (D.properNormalizedComparisonIso f A N).inv) ≫
    @DerivedQCoh.canonicalUncoheratedSheafyTraceMap X.obj.left Y.obj.left f.hom.left
      inferInstance inferInstance inferInstance
      (D.homotopyTensorDescends X) (D.tensorDescends X) (D.isLocalization X)
      (D.homotopyTensorDescends Y) (D.tensorDescends Y) (D.isLocalization Y)
      (D.closed X) (D.closed Y) inferInstance A.right A.adjunction L
      ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))

/-- The all-quasicoherent-input normalized statement specializes the existing
normalized-dualizing theorem to the same fixed monoidal implementation. -/
theorem properNormalizedSheafyTraceMap_isIso (L : DerivedQCoh X.obj.left) :
    IsIso (D.properNormalizedSheafyTraceMap f A N L) := by
  exact @DerivedQCoh.normalizedDualizingSheafyTraceMapIsIso
    S _ X Y f inferInstance inferInstance H
    (D.homotopyTensorDescends X) (D.tensorDescends X) (D.isLocalization X)
    (D.homotopyTensorDescends Y) (D.tensorDescends Y) (D.isLocalization Y)
    (D.closed X) (D.closed Y) ωS hωS
    ((DerivedQCoh.coherentPlusToDerivedQCoh X.obj.left).obj (D.omega X))
    ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))
    inferInstance (D.properPullbackMonoidal f)
    (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized X)
    (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized Y) A N L

set_option backward.isDefEq.respectTransparency false in
/-- The normalized trace formula on every quasicoherent input of Example 48.20.11. -/
theorem properNormalizedSheafyTraceMap_eq_trace (L : DerivedQCoh X.obj.left) :
    D.properNormalizedSheafyTraceMap f A N L =
      D.properSheafyTraceComparison f L.obj (D.omega X).obj.obj ≫
        ((D.closed Y).ihomOf
          ((RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj L.obj)).map
          (D.properNormalizedTrace f A N) := by
  letI := D.homotopyTensorDescends X
  letI := D.tensorDescends X
  letI := D.isLocalization X
  letI := D.homotopyTensorDescends Y
  letI := D.tensorDescends Y
  letI := D.isLocalization Y
  letI := D.closed X
  letI := D.closed Y
  exact DerivedQCoh.canonicalSheafyTraceComparison_postcomp f.hom.left L.obj
    (D.properNormalizedComparisonIso f A N).inv
    ((DerivedQCoh.pushforwardCohomologyIn.inclusionIso f.hom.left).inv.app
      (A.right.obj ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))) ≫
      (DerivedQCoh.inclusion Y.obj.left).map
        (A.adjunction.counit.app
          ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))))

/-- Sheafy duality against the normalized complexes, with the same fixed monoidal
pullback as the general proper trace. -/
noncomputable def properDualizingTraceMap
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf]) :
    (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj
        (((D.closed X).ihomOf K.obj.obj).obj (D.omega X).obj.obj) ⟶
      ((D.closed Y).ihomOf
        ((RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj K.obj.obj)).obj
          (D.omega Y).obj.obj :=
  D.properNormalizedSheafyTraceMap f A N
    ((DerivedQCoh.coherentMinusToDerivedQCoh X.obj.left).obj K)

/-- The normalized sheafy trace is the canonical internal-Hom comparison followed by
postcomposition with the normalized trace. This is the trace formula of Stacks 0B6X. -/
theorem properDualizingTraceMap_eq_trace
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf]) :
    D.properDualizingTraceMap f A N K =
      D.properSheafyTraceComparison f K.obj.obj (D.omega X).obj.obj ≫
        ((D.closed Y).ihomOf
          ((RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj K.obj.obj)).map
          (D.properNormalizedTrace f A N) := by
  exact D.properNormalizedSheafyTraceMap_eq_trace f A N
    ((DerivedQCoh.coherentMinusToDerivedQCoh X.obj.left).obj K)

set_option backward.isDefEq.respectTransparency false in
/-- Specializing the general proper trace to `M = omega_Y` gives the normalized trace
through the omega component of that same specified natural comparison. -/
theorem properTraceMap_omega
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf]) :
    D.properTraceMap f A N K (D.omega Y) =
      (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).map
          (((D.closed X).ihomOf K.obj.obj).map (D.properOmegaIso f A N).hom) ≫
        D.properDualizingTraceMap f A N K := by
  let P := RingedSpace.moduleDerivedPushforward f.hom.left.toShHom
  let I := (D.closed X).ihomOf K.obj.obj
  let c := D.properRestrictionAmbientIso f A N (D.omega Y)
  let e := D.properNormalizedComparisonIso f A N
  let τ := @DerivedQCoh.canonicalUncoheratedSheafyTraceMap X.obj.left Y.obj.left f.hom.left
    inferInstance inferInstance inferInstance
    (D.homotopyTensorDescends X) (D.tensorDescends X) (D.isLocalization X)
    (D.homotopyTensorDescends Y) (D.tensorDescends Y) (D.isLocalization Y)
    (D.closed X) (D.closed Y) inferInstance A.right A.adjunction
    ((DerivedQCoh.coherentMinusToDerivedQCoh X.obj.left).obj K)
    ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))
  change P.map (I.map c.hom) ≫ τ =
    P.map (I.map (c.hom ≫ e.hom)) ≫ (P.map (I.map e.inv) ≫ τ)
  have hinv : (c.hom ≫ e.hom) ≫ e.inv = c.hom := by
    calc
      _ = c.hom ≫ (e.hom ≫ e.inv) := Category.assoc _ _ _
      _ = c.hom ≫ 𝟙 _ := congrArg (fun t => c.hom ≫ t) e.hom_inv_id
      _ = c.hom := Category.comp_id _
  have h : P.map (I.map (c.hom ≫ e.hom)) ≫ P.map (I.map e.inv) = P.map (I.map c.hom) :=
    (P.map_comp _ _).symm.trans
      ((congrArg P.map (I.map_comp _ _).symm).trans
        (congrArg (fun t => P.map (I.map t)) hinv))
  exact (congrArg (fun t => t ≫ τ) h).symm.trans (Category.assoc _ _ _)

/-- Invertibility of the normalized sheafy trace follows from the general proper
trace on `omega_Y`; the normalization is the specified comparison, with its unique inverse. -/
theorem properDualizingTraceMap_isIso
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf]) :
    IsIso (D.properDualizingTraceMap f A N K) := by
  let e := (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).mapIso
    (((D.closed X).ihomOf K.obj.obj).mapIso (D.properOmegaIso f A N))
  have h : D.properDualizingTraceMap f A N K =
      e.inv ≫ D.properTraceMap f A N K (D.omega Y) := by
    rw [D.properTraceMap_omega f A N K]
    change _ = e.inv ≫ e.hom ≫ _
    simp
  letI := D.properTraceMap_isIso f A N K (D.omega Y)
  rw [h]
  infer_instance

/-- The normalized sheafy-duality isomorphism is bundled from the specified arrow.
The only inverse used is its unique categorical inverse. -/
noncomputable def properDualizingTraceIso
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf]) :
    (RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj
        (((D.closed X).ihomOf K.obj.obj).obj (D.omega X).obj.obj) ≅
      ((D.closed Y).ihomOf
        ((RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj K.obj.obj)).obj
          (D.omega Y).obj.obj :=
  @asIso _ _ _ _ (D.properDualizingTraceMap f A N K)
    (D.properDualizingTraceMap_isIso f A N K)

/-- The bundled normalized trace has exactly the specified forward morphism. -/
@[simp] theorem properDualizingTraceIso_hom
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf]) :
    (D.properDualizingTraceIso f A N K).hom = D.properDualizingTraceMap f A N K := rfl

end ProperTraceFormulas

/-- The canonical normalized sheafy trace is invertible.  Its comparison is the named
`normalizedDualizingRightAdjointIso` owned by the normalized-dualizing API, rather than a
caller-supplied functor comparison. -/
theorem canonicalNormalizedDualizingSheafyTraceMap_isIso
    (D : NewUpperShriekAssignment S H ωS hωS)
    {X Y : FiniteTypeOver S} (f : X ⟶ Y) [IsProper f.hom.left]
    [RingedSite.Hom.DerivedAdjunction.HasPair
      (RingedSpace.opensRingedSiteHom f.hom.left.toShHom)]
    (A : DerivedQCoh.PlusRightAdjoint f.hom.left)
    (N : @Hom.NormalizedDualizingComplex.RelativeData Y.obj.left X.obj.left inferInstance
      f.hom.left inferInstance (D.monoidal Y) (D.closed Y) (D.monoidal X) (D.closed X)
      (D.omega Y).obj.obj
      (@Hom.NormalizedDualizingComplex.RelativeTo.isDualizing S Y.obj.left _ Y.obj.hom
        (FiniteTypeOver.instFiniteType Y) _ H (D.monoidal Y) (D.closed Y)
        ωS hωS (D.omega Y).obj.obj (D.normalized Y)) (D.omega X).obj.obj)
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf]) :
    IsIso (@DerivedQCoh.normalizedDualizingSheafyTraceMap
      S _ X Y f inferInstance inferInstance H
      (D.homotopyTensorDescends X) (D.tensorDescends X) (D.isLocalization X)
      (D.homotopyTensorDescends Y) (D.tensorDescends Y) (D.isLocalization Y)
      (D.closed X) (D.closed Y)
      ωS hωS
      ((DerivedQCoh.coherentPlusToDerivedQCoh X.obj.left).obj (D.omega X))
      ((DerivedQCoh.coherentPlusToDerivedQCoh Y.obj.left).obj (D.omega Y))
      inferInstance (D.properPullbackMonoidal f)
      (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized X)
      (by rw [DerivedQCoh.coherentPlusToDerivedQCoh_obj_obj]; exact D.normalized Y)
      A N
      ((DerivedQCoh.coherentMinusToDerivedQCoh X.obj.left).obj K)) := by
  exact D.properDualizingTraceMap_isIso f A N K

/-- For a proper morphism, duality against the normalized complexes commutes with derived
pushforward on bounded-above coherent complexes, up to canonical isomorphism. -/
theorem dualizingTrace_isIsomorphic
    (D : NewUpperShriekAssignment S H ωS hωS)
    {X Y : FiniteTypeOver S} (f : X ⟶ Y)
    [IsProper f.hom.left]
    (K : D⁻[SheafOfModules.isCoherent X.obj.left.toRingedSpace.ringCatSheaf]) :
    IsIsomorphic
      ((RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj
        ((@MonoidalClosed.ihomOf _ _ (D.monoidal X) (D.closed X) K.obj.obj).obj
          (D.omega X).obj.obj))
      ((@MonoidalClosed.ihomOf _ _ (D.monoidal Y) (D.closed Y)
        ((RingedSpace.moduleDerivedPushforward f.hom.left.toShHom).obj K.obj.obj)).obj
          (D.omega Y).obj.obj) := sorry

end AlgebraicGeometry.Scheme.NewUpperShriekAssignment

namespace AlgebraicGeometry.Scheme.NewUpperShriekAssignment

variable {S : Scheme.{u}} [IsNoetherian S]
variable [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
variable {H : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)}
variable {ωS : RingedSpace.ModuleDerived S.toRingedSpace} {hωS : ωS.IsDualizingComplex H}

/-- On a finite-type separated `S`-scheme, the normalized complex agrees objectwise with
the earlier compactification-based upper shriek of the normalized base complex. -/
theorem omega_isIsomorphic_upperShriek
    (D : NewUpperShriekAssignment S H ωS hωS) (E : UpperShriekAssignment S)
    (X : FiniteTypeSeparatedOver S) :
    IsIsomorphic (D.omega (FiniteTypeSeparatedOver.toFiniteTypeOver X)).obj.obj
      ((E.map (FiniteTypeSeparatedOver.toBase X)).obj
        ((DerivedQCoh.coherentPlusInclusion S).obj
          (D.omega (FiniteTypeOver.base S)))).obj.obj := sorry

/-- A normalized-cover comparison gives a named comparison for the separated `omega` statement.
The compatibility condition is the existing uniqueness owner for normalized dualizing complexes;
the equalities `hK` and `hK'` transport that comparison to the two object terms used by the
source-facing theorem. -/
theorem omega_upperShriek_canonicalComparison
    (D : NewUpperShriekAssignment S H ωS hωS) (E : UpperShriekAssignment S)
    (X : FiniteTypeSeparatedOver S)
    [MX : MonoidalCategory (RingedSpace.ModuleDerived X.obj.left.toRingedSpace)]
    (HX : MonoidalClosed (RingedSpace.ModuleDerived X.obj.left.toRingedSpace))
    (cover : Hom.FiniteSeparatedOpenCover X.obj.hom)
    (duality : Hom.ExceptionalInverseImageSetup X.obj.hom cover)
    (K K' : @Hom.NormalizedDualizingComplexOnCover S X.obj.left _
      X.obj.hom (FiniteTypeOver.instFiniteType (FiniteTypeSeparatedOver.toFiniteTypeOver X))
      inferInstance H MX HX ωS hωS cover duality)
    (hK : K.complex =
      (D.omega (FiniteTypeSeparatedOver.toFiniteTypeOver X)).obj.obj)
    (hK' : K'.complex =
      ((E.map (FiniteTypeSeparatedOver.toBase X)).obj
        ((DerivedQCoh.coherentPlusInclusion S).obj
          (D.omega (FiniteTypeOver.base S)))).obj.obj) :
    ∃! e0 : (D.omega (FiniteTypeSeparatedOver.toFiniteTypeOver X)).obj.obj ≅
      ((E.map (FiniteTypeSeparatedOver.toBase X)).obj
        ((DerivedQCoh.coherentPlusInclusion S).obj
          (D.omega (FiniteTypeOver.base S)))).obj.obj,
      ∃ e : K.complex ≅ K'.complex,
        Hom.NormalizedDualizingComplexOnCover.IsCompatibleIso K K' e ∧
          e0 = eqToIso hK.symm ≪≫ e ≪≫ eqToIso hK' := by
  obtain ⟨e, he, huniq⟩ := Hom.NormalizedDualizingComplexOnCover.existsUniqueIso
    X.obj.hom H HX ωS hωS cover duality K K'
  let e0 := eqToIso hK.symm ≪≫ e ≪≫ eqToIso hK'
  refine ⟨e0, ⟨e, he, rfl⟩, ?_⟩
  intro e0' he0'
  obtain ⟨e', he', hEq⟩ := he0'
  have heq : e' = e := huniq e' he'
  rw [hEq, heq]

/-- On finite-type separated `S`-schemes, new upper shriek and the earlier
compactification-based upper shriek agree objectwise. No compatibility with composition
comparisons is asserted. -/
theorem map_obj_isIsomorphic_upperShriek
    (D : NewUpperShriekAssignment S H ωS hωS) (E : UpperShriekAssignment S)
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y)
    (K : D⁺[SheafOfModules.isCoherent Y.obj.left.toRingedSpace.ringCatSheaf]) :
    IsIsomorphic
      ((D.map (FiniteTypeSeparatedOver.homToFiniteTypeOver f)).obj K).obj.obj
      ((E.map f).obj ((DerivedQCoh.coherentPlusInclusion Y.obj.left).obj K)).obj.obj := sorry

end AlgebraicGeometry.Scheme.NewUpperShriekAssignment
