module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.SheafyTrace

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalClosed
open LocallyRingedSpace.Hom
open RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction
open Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {S : Scheme.{u}} [hS : IsNoetherian S]
variable {X Y : Scheme.FiniteTypeOver S} (f : X ⟶ Y) [hProper : IsProper f.hom.left]
local instance : Scheme.Hom.FiniteType Y.obj.hom := Scheme.FiniteTypeOver.instFiniteType Y
variable [MonoidalCategory (RingedSpace.ModuleDerived S.toRingedSpace)]
  [HS : MonoidalClosed (RingedSpace.ModuleDerived S.toRingedSpace)]
variable [homotopyTensorX : HomotopyTensorDescends
    (LocallyRingedSpace.toRingedSpace (Scheme.toLocallyRingedSpace X.obj.left))]
  [tensorX : TensorDescends
    (LocallyRingedSpace.toRingedSpace (Scheme.toLocallyRingedSpace X.obj.left))]
  [localizationX : IsLocalization
    (LocallyRingedSpace.toRingedSpace (Scheme.toLocallyRingedSpace X.obj.left))]
variable [homotopyTensorY : HomotopyTensorDescends
    (LocallyRingedSpace.toRingedSpace (Scheme.toLocallyRingedSpace Y.obj.left))]
  [tensorY : TensorDescends
    (LocallyRingedSpace.toRingedSpace (Scheme.toLocallyRingedSpace Y.obj.left))]
  [localizationY : IsLocalization
    (LocallyRingedSpace.toRingedSpace (Scheme.toLocallyRingedSpace Y.obj.left))]
variable [HX : MonoidalClosed (RingedSpace.ModuleDerived
    (LocallyRingedSpace.toRingedSpace (Scheme.toLocallyRingedSpace X.obj.left)))]
  [HY : MonoidalClosed (RingedSpace.ModuleDerived
    (LocallyRingedSpace.toRingedSpace (Scheme.toLocallyRingedSpace Y.obj.left)))]
variable (ωS : RingedSpace.ModuleDerived S.toRingedSpace)
  (hωS : ωS.IsDualizingComplex HS)
variable (ωX : DerivedQCoh X.obj.left) (ωY : DerivedQCoh Y.obj.left)

/-- Descend the local normalization maps for the specified actual right adjoint. The
normalization of the source relative to the target is supplied as data, as in the
transitivity step in Stacks; no global comparison or invertibility is an input. -/
noncomputable def normalizedDualizingRightAdjointHom
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj) :
    A.right.obj ωY ⟶ ωX :=
  NormalizedComparison.hom f.hom.left HY HX ωX ωY
    (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) N A

/-- The fixed locally normalized comparison is invertible. -/
theorem normalizedDualizingRightAdjointHom_isIso
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj) :
    IsIso (normalizedDualizingRightAdjointHom f ωS hωS ωX ωY hX hY A N) :=
  NormalizedComparison.hom_isIso f.hom.left HY HX ωX ωY
    (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) N A

/-- Package the fixed descended comparison, using only its unique inverse. -/
noncomputable def normalizedDualizingRightAdjointIso
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj) :
    A.right.obj ωY ≅ ωX :=
  @asIso _ _ _ _ (normalizedDualizingRightAdjointHom f ωS hωS ωX ωY hX hY A N)
    (normalizedDualizingRightAdjointHom_isIso f ωS hωS ωX ωY hX hY A N)

/-- The named global comparison commutes with every supplied local normalization. -/
theorem normalizedDualizingRightAdjointHom_normalization
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj)
    (i : N.cover.index) :
    (RingedSpace.moduleRestrictionToOpenDerived X.obj.left.toRingedSpace (N.cover.opens i)).map
        (normalizedDualizingRightAdjointHom f ωS hωS ωX ωY hX hY A N).hom ≫
      (NormalizedComparison.sourceNormalizationIso f.hom.left HY HX ωX ωY
        (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) N i).hom =
      (NormalizedComparison.localNormalizationIso f.hom.left HY HX ωX ωY
        (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) N A i).hom :=
  NormalizedComparison.hom_normalization f.hom.left HY HX ωX ωY
    (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) N A i

/-- Uniqueness is relative to the actual local normalization data. -/
theorem normalizedDualizingRightAdjointHom_unique
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj)
    (g : A.right.obj ωY ⟶ ωX)
    (hg : ∀ i,
      (RingedSpace.moduleRestrictionToOpenDerived X.obj.left.toRingedSpace
          (N.cover.opens i)).map g.hom ≫
        (NormalizedComparison.sourceNormalizationIso f.hom.left HY HX ωX ωY
          (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) N i).hom =
        (NormalizedComparison.localNormalizationIso f.hom.left HY HX ωX ωY
          (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) N A i).hom) :
    g = normalizedDualizingRightAdjointHom f ωS hωS ωX ωY hX hY A N :=
  NormalizedComparison.hom_unique f.hom.left HY HX ωX ωY
    (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) N A g hg

/-- The trace of a proper morphism on normalized dualizing complexes is the specified
pushforward counit transported across the descended normalized comparison. -/
noncomputable def normalizedDualizingTrace
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj) :
    (pushforwardCohomologyIn f.hom.left).obj ωX ⟶ ωY := by
  let e := normalizedDualizingRightAdjointIso f ωS hωS ωX ωY hX hY
    A N
  exact (pushforwardCohomologyIn f.hom.left).map e.inv ≫ A.adjunction.counit.app ωY

/-- The normalized trace is the specified counit transported along the descended comparison. -/
theorem normalizedDualizingTrace_eq
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj) :
    normalizedDualizingTrace f ωS hωS ωX ωY hX hY A N =
      (pushforwardCohomologyIn f.hom.left).map
          (normalizedDualizingRightAdjointIso f ωS hωS ωX ωY hX hY
            A N).inv ≫
        A.adjunction.counit.app ωY := rfl

/-- The normalized dualizing Hom equivalence identifies maps into the source dualizing complex
with maps from their proper pushforward into the target dualizing complex. -/
noncomputable def normalizedDualizingHomEquiv
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj)
    (L : DerivedQCoh X.obj.left) :
    (L ⟶ ωX) ≃ ((pushforwardCohomologyIn f.hom.left).obj L ⟶ ωY) := by
  let e := normalizedDualizingRightAdjointIso f ωS hωS ωX ωY hX hY
    A N
  exact ((Iso.refl L).homCongr e.symm).trans (A.adjunction.homEquiv L ωY).symm

/-- The normalized dualizing Hom equivalence sends a morphism to its pushforward followed by
the normalized dualizing trace. -/
theorem normalizedDualizingHomEquiv_apply
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj)
    (L : DerivedQCoh X.obj.left) (g : L ⟶ ωX) :
    normalizedDualizingHomEquiv f ωS hωS ωX ωY hX hY A N L g =
      (pushforwardCohomologyIn f.hom.left).map g ≫
        normalizedDualizingTrace f ωS hωS ωX ωY hX hY A N := by
  simp [normalizedDualizingHomEquiv, normalizedDualizingTrace,
    Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]

variable
  [derivedAdjunction : HasPair
    (RingedSpace.opensRingedSiteHom (toShHom (toLRSHom f.hom.left)))]
  [pullbackMonoidal : Functor.Monoidal
    (RingedSpace.modulePullbackDerived (toShHom (toLRSHom f.hom.left)))]

/-- The sheafy normalized dualizing trace comparison is obtained by transporting the source
internal Hom along the descended normalized comparison and applying the specified sheafy trace. -/
noncomputable def normalizedDualizingSheafyTraceMap
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj)
    (L : DerivedQCoh X.obj.left) :
    (RingedSpace.moduleDerivedPushforward (toShHom (toLRSHom f.hom.left))).obj
        ((ihom L.obj).obj ωX.obj) ⟶
      (ihom ((RingedSpace.moduleDerivedPushforward (toShHom (toLRSHom f.hom.left))).obj
        L.obj)).obj ωY.obj := by
  let e := normalizedDualizingRightAdjointIso f ωS hωS ωX ωY hX hY
    A N
  exact
    (RingedSpace.moduleDerivedPushforward (toShHom (toLRSHom f.hom.left))).map
        ((ihom L.obj).map ((inclusion X.obj.left).map e.inv)) ≫
      @uncoheratedSheafyTraceMap X.obj.left Y.obj.left f.hom.left
        inferInstance inferInstance inferInstance
        homotopyTensorX tensorX localizationX homotopyTensorY tensorY localizationY
        HX HY derivedAdjunction pullbackMonoidal A.right A.adjunction L ωY

/-- The sheafy normalized dualizing trace comparison is transport followed by the specified
uncoherated sheafy trace map. -/
theorem normalizedDualizingSheafyTraceMap_eq
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj)
    (L : DerivedQCoh X.obj.left) :
    normalizedDualizingSheafyTraceMap f ωS hωS ωX ωY hX hY A N L =
      (RingedSpace.moduleDerivedPushforward (toShHom (toLRSHom f.hom.left))).map
          ((ihom L.obj).map ((inclusion X.obj.left).map
            (normalizedDualizingRightAdjointIso f ωS hωS ωX ωY hX hY
              A N).inv)) ≫
        @uncoheratedSheafyTraceMap X.obj.left Y.obj.left f.hom.left
          inferInstance inferInstance inferInstance
          homotopyTensorX tensorX localizationX homotopyTensorY tensorY localizationY
          HX HY derivedAdjunction pullbackMonoidal
          A.right A.adjunction L ωY := rfl

/-- The normalized dualizing sheafy trace comparison is invertible. -/
theorem normalizedDualizingSheafyTraceMapIsIso
    (hX : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ X.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType X) _ HS _ HX ωS hωS ωX.obj)
    (hY : @Hom.NormalizedDualizingComplex.RelativeTo _ _ _ Y.obj.hom
      (Scheme.FiniteTypeOver.instFiniteType Y) _ HS _ HY ωS hωS ωY.obj)
    (A : PlusRightAdjoint f.hom.left)
    (N : Hom.NormalizedDualizingComplex.RelativeData f.hom.left HY HX ωY.obj
      (Hom.NormalizedDualizingComplex.RelativeTo.isDualizing hY) ωX.obj)
    (L : DerivedQCoh X.obj.left) :
    IsIso (normalizedDualizingSheafyTraceMap f ωS hωS ωX ωY hX hY
      A N L) := sorry

end AlgebraicGeometry.Scheme.DerivedQCoh
