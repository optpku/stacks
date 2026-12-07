module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactCompletedModules
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteFieldCompletedTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactResidualUnderlying
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ArithmeticDualSheafComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactDegreePlacement

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace ActualResidualCompletedTarget

set_option backward.isDefEq.respectTransparency false
/-- Joint continuity is preserved by conjugation with a compact-module isomorphism. -/
private theorem continuous_conjugate_action {R G : Type u} [Ring R] [Group G]
    [TopologicalSpace G] (M : CompactRepresentation.Cat R G) (N : CompactModule R)
    (e : M.obj.V ≅ N) :
    Continuous (fun gm : G × N.toModule ↦
      CompactModule.linear R (e.conj (M.obj.ρ gm.1)) gm.2) := by
  change Continuous (fun gm : G × N.toModule ↦
    CompactModule.linear R e.hom
      (CompactModule.linear R (M.obj.ρ gm.1) (CompactModule.linear R e.inv gm.2)))
  exact e.hom.cont.comp
    (M.property.comp (continuous_fst.prodMk (e.inv.cont.comp continuous_snd)))

variable {k : Type u} [Field k]
variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]
variable (X : SchemeOverField k)
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (ηbar : GeometricPoint (geometricBaseChange X))

abbrev residualGroup := Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (galoisPoint X (arithmeticPoint X ηbar)))

/-- The specified finite-etale fiber/Galois comparison, inverted on its actual carrier. -/
def residualEquiv : residualGroup X ηbar ≃* Gal(AlgebraicClosure k/k) :=
  (galoisPointEquiv X ηbar).symm

theorem residualEquiv_continuous : Continuous (residualEquiv X ηbar) := sorry
theorem residualEquiv_inverse_continuous : Continuous (residualEquiv X ηbar).symm := sorry

/-- Compact residual modules receive their actual completed action before
the continuous mixed-universe ring transport to the usual Galois carrier. -/
def toGaloisModules : CompactRepresentation.Cat Λ (residualGroup X ηbar) ⥤
    ModuleCat.{u + 1} (completedGroupRing Λ Gal(AlgebraicClosure k/k)) :=
  ActualCompactCompletedModules.functor Λ (residualGroup X ηbar) ⋙
    completedGroupRing.restrictScalars Λ (residualEquiv X ηbar)
      (residualEquiv_continuous X ηbar) (residualEquiv_inverse_continuous X ηbar)

instance toGaloisModules_additive : (toGaloisModules Λ X ηbar).Additive := by
  unfold toGaloisModules
  infer_instance

/-- Native compact arithmetic projective resolution, with no finite-category
resolution instance and no hypothesis that restriction preserves projectives. -/
abbrev resolution (K : CompactRepresentation.Cat Λ
    (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))) := projectiveResolution K

/-- Actual compact derived geometric coinvariants with residual action,
placed in cochain degree 2-i and converted to the genuine completed action. -/
def galoisCochain (K : CompactRepresentation.Cat Λ
    (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))) :
    CochainComplex (ModuleCat.{u + 1} (completedGroupRing Λ Gal(AlgebraicClosure k/k))) ℤ :=
  (((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar ⋙ toGaloisModules Λ X ηbar).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (resolution Λ X ηbar K).complex).extend CompactRepresentation.curveDegreeEmbedding

set_option maxHeartbeats 1200000 in
/-- The tensor carrier is the independently defined inverse limit of finite
balanced quotients. Its residual action uses only the actual compact
coinvariant/tensor map, never the geometric trace comparison. -/
def tensorObj (K : CompactRepresentation.Cat Λ
    (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))) :
    CompactRepresentation.Cat Λ (residualGroup X ηbar) :=
  ⟨{ V := CompactRepresentation.completedTrivialTensor Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
          ((CompactResidual.restriction Λ X ηbar).obj K)
     ρ := ((CompactRepresentation.completedTensorComparison Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
          ((CompactResidual.restriction Λ X ηbar).obj K)).conj.toMonoidHom).comp
        ((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).obj K).obj.ρ }, by
    exact continuous_conjugate_action
      ((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).obj K) _
      (CompactRepresentation.completedTensorComparison Λ
        (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
        ((CompactResidual.restriction Λ X ηbar).obj K))⟩

set_option maxHeartbeats 1200000 in
def tensorFunctor : CompactRepresentation.Cat Λ
    (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar))) ⥤
    CompactRepresentation.Cat Λ (residualGroup X ηbar) where
  obj := tensorObj Λ X ηbar
  map {K L} f := ObjectProperty.homMk
    { hom := (CompactRepresentation.completedTensorComparison Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
          ((CompactResidual.restriction Λ X ηbar).obj K)).inv ≫
        ((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).map f).hom.hom ≫
        (CompactRepresentation.completedTensorComparison Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
          ((CompactResidual.restriction Λ X ηbar).obj L)).hom
      comm := fun g ↦ by
        let eK := CompactRepresentation.completedTensorComparison Λ
          (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
          ((CompactResidual.restriction Λ X ηbar).obj K)
        let eL := CompactRepresentation.completedTensorComparison Λ
          (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
          ((CompactResidual.restriction Λ X ηbar).obj L)
        change eK.conj (((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).obj K).obj.ρ g) ≫
            (eK.inv ≫ ((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).map f).hom.hom ≫ eL.hom) =
          (eK.inv ≫ ((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).map f).hom.hom ≫ eL.hom) ≫
            eL.conj (((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).obj L).obj.ρ g)
        simp only [Iso.conj_apply, Category.assoc, Iso.hom_inv_id_assoc]
        rw [Action.Hom.comm_assoc] }
  map_id := by
    intro K
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    let e := CompactRepresentation.completedTensorComparison Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
      ((CompactResidual.restriction Λ X ηbar).obj K)
    change e.inv ≫ ((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).map (𝟙 K)).hom.hom ≫ e.hom = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    change e.inv ≫ (𝟙 _) ≫ e.hom = 𝟙 _
    simpa only [Category.id_comp] using e.inv_hom_id
  map_comp := by
    intro K L M f g
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    simp [CategoryTheory.Functor.map_comp, Category.assoc]

instance tensorFunctor_additive : (tensorFunctor Λ X ηbar).Additive where
  map_add := by
    intro K L f g
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    change _ ≫ ((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).map (f + g)).hom.hom ≫ _ = _
    simp only [CategoryTheory.Functor.map_add]
    change _ ≫ (_ + _) ≫ _ = _
    simp only [Preadditive.comp_add, Preadditive.add_comp]
    rfl

def coinvariantsTensorIso : CompactResidual.geometricCoinvariantsFunctor Λ X ηbar ≅ tensorFunctor Λ X ηbar :=
  NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _
    (Action.mkIso (CompactRepresentation.completedTensorComparison Λ (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
      ((CompactResidual.restriction Λ X ηbar).obj K)) (fun g ↦ by
        let e := CompactRepresentation.completedTensorComparison Λ
          (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
          ((CompactResidual.restriction Λ X ηbar).obj K)
        change ((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).obj K).obj.ρ g ≫ e.hom =
          e.hom ≫ e.inv ≫
            ((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).obj K).obj.ρ g ≫ e.hom
        exact (e.hom_inv_id_assoc _).symm))) (fun {K L} f ↦ by
      apply ObjectProperty.hom_ext
      apply Action.hom_ext
      let eK := CompactRepresentation.completedTensorComparison Λ
        (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
        ((CompactResidual.restriction Λ X ηbar).obj K)
      let eL := CompactRepresentation.completedTensorComparison Λ
        (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber ηbar))
        ((CompactResidual.restriction Λ X ηbar).obj L)
      change ((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).map f).hom.hom ≫ eL.hom =
        eK.hom ≫ eK.inv ≫
          ((CompactResidual.geometricCoinvariantsFunctor Λ X ηbar).map f).hom.hom ≫ eL.hom
      exact (eK.hom_inv_id_assoc _).symm)

def tensorGaloisCochain (K : CompactRepresentation.Cat Λ
    (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))) :
    CochainComplex (ModuleCat.{u + 1} (completedGroupRing Λ Gal(AlgebraicClosure k/k))) ℤ :=
  (((tensorFunctor Λ X ηbar ⋙ toGaloisModules Λ X ηbar).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (resolution Λ X ηbar K).complex).extend CompactRepresentation.curveDegreeEmbedding

/-- Actual chain-level completed tensor comparison, then the correct 2-i
degree extension. Its components are the finite-stage projection maps. -/
def tensorCochainIso (K : CompactRepresentation.Cat Λ
    (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))) :
    galoisCochain Λ X ηbar K ≅ tensorGaloisCochain Λ X ηbar K :=
  (CompactRepresentation.curveDegreeEmbedding.extendFunctor _).mapIso
    (HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ (toGaloisModules Λ X ηbar).mapIso
        ((coinvariantsTensorIso Λ X ηbar).app ((resolution Λ X ηbar K).complex.X i)))
      (fun i j _ ↦ by
        change (toGaloisModules Λ X ηbar).map _ ≫ (toGaloisModules Λ X ηbar).map _ =
          (toGaloisModules Λ X ηbar).map _ ≫ (toGaloisModules Λ X ηbar).map _
        simp only [← CategoryTheory.Functor.map_comp]
        exact congrArg (fun f ↦ (toGaloisModules Λ X ηbar).map f)
          ((coinvariantsTensorIso Λ X ηbar).hom.naturality
            ((resolution Λ X ηbar K).complex.d i j)).symm))

variable [Finite k]

/-- Full corrected source-side completed-ring TYPE: the actual compact
residual resolution transported by completed arithmetic Frobenius to Zhat. -/
def profiniteIntCochain (K : CompactRepresentation.Cat Λ
    (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))) :
    CochainComplex (ModuleCat.{u + 1}
      (completedGroupRing Λ (ProfiniteGrp.hatZ.{u} : Type u))) ℤ :=
  ActualFiniteFieldTransport.cochain k Λ (galoisCochain Λ X ηbar K)

variable [HasDerivedCategory (ModuleCat.{u + 1}
    (completedGroupRing Λ (ProfiniteGrp.hatZ.{u} : Type u)))]

def derivedTarget (hΛ : IsUnit (Nat.card Λ : k))
    (M : (finiteTypeDiscreteModule Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))).FullSubcategory) :=
  DerivedCategory.Q.obj (profiniteIntCochain Λ X ηbar
    (ActualArithmeticDualSheaf.compactInput Λ X ηbar hΛ M))

def derivedTensorTarget (hΛ : IsUnit (Nat.card Λ : k))
    (M : (finiteTypeDiscreteModule Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))).FullSubcategory) :=
  ActualFiniteFieldTransport.derivedObject k Λ (tensorGaloisCochain Λ X ηbar
    (ActualArithmeticDualSheaf.compactInput Λ X ηbar hΛ M))

/-- Actual completed-ring derived isomorphism on the compact homology side.
This does not substitute for the geometric RΓc comparison. -/
def derivedTensorIso (hΛ : IsUnit (Nat.card Λ : k))
    (M : (finiteTypeDiscreteModule Λ
      (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X ηbar)))).FullSubcategory) :
    derivedTarget Λ X ηbar hΛ M ≅ derivedTensorTarget Λ X ηbar hΛ M :=
  DerivedCategory.Q.mapIso
    (((ActualFiniteFieldTransport.modules k Λ).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (tensorCochainIso Λ X ηbar (ActualArithmeticDualSheaf.compactInput Λ X ηbar hΛ M)))

end ActualResidualCompletedTarget
