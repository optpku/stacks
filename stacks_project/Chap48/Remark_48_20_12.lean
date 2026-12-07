module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Proper
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory
open DerivedCategory.Plus
open CohomologyIn
open SheafOfModules.RingedSite
open LocallyRingedSpace.Hom
open RingedSpace.ModuleDerived.KFlat
open Scheme
open Scheme.Hom

noncomputable section

universe u

/- Remark 48.20.12 -/
@[stacks 0AX4] #check (AlgebraicGeometry.Scheme.DerivedQCoh.normalizedDualizing_affinePushforward_isIsomorphic_internalHom : ∀ {S : Scheme.{u}} [IsNoetherian S] {X Y : Scheme.FiniteTypeOver S} (f : X ⟶ Y) [IsFinite f.hom.left] [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)] (HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)) [MonoidalCategory (RingedSpace.ModuleDerived X.obj.left.toRingedSpace)] (HX : MonoidalClosed (RingedSpace.ModuleDerived X.obj.left.toRingedSpace)) [MonoidalCategory (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace)] (HY : MonoidalClosed (RingedSpace.ModuleDerived Y.obj.left.toRingedSpace)) (ωS : RingedSpace.ModuleDerived S.toRingedSpace) (hωS : ωS.IsDualizingComplex HS) (ωX : Scheme.DerivedQCoh.Plus X.obj.left) (ωY : Scheme.DerivedQCoh.Plus Y.obj.left) (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj.obj) (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj.obj), IsIsomorphic ((Scheme.DerivedQCoh.affinePushforwardToPushforwardStructurePlus f.hom.left).obj ωX) ((Scheme.DerivedQCoh.derivedInternalHomPlus f.hom.left).obj ωY))

-- The ambient trace used by new upper shriek is the included normalized-dualizing
-- trace above, so the evaluation-at-one formula uses that same specified arrow.
@[stacks 0AX4] #check @AlgebraicGeometry.Scheme.NewUpperShriekAssignment.properNormalizedTrace_eq

/- Remark 48.20.12 (2) -/
@[stacks 0AX4] #check @AlgebraicGeometry.Scheme.DerivedQCoh.normalizedDualizingTrace_eq_evaluationAtOne
