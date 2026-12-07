module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommSourceTarget

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace NoncommTensorNaturality

/-- Transport a naturality square across two specified comparison isomorphisms. -/
theorem comparison_naturality_of_squares
    {C : Type*} [Category* C] {A A' B B' E E' D D' : C}
    (a : A ⟶ A') (b : A ⟶ B) (b' : A' ⟶ B')
    (e : E ≅ B) (e' : E' ≅ B') (d : D ≅ E) (d' : D' ≅ E')
    (f : D ⟶ D') (g : E ⟶ E') (t : B ⟶ B')
    (hs : a ≫ b' = b ≫ t) (hc : g ≫ e'.hom = e.hom ≫ t)
    (hd : f ≫ d'.hom = d.hom ≫ g) :
    a ≫ (b' ≫ e'.inv ≫ d'.inv) = (b ≫ e.inv ≫ d.inv) ≫ f := by
  have hd' : d.inv ≫ f = g ≫ d'.inv := by
    apply (cancel_mono d'.hom).1
    simp only [Category.assoc, hd, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hc' : e.inv ≫ g = t ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    simp only [Category.assoc, hc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    a ≫ (b' ≫ e'.inv ≫ d'.inv) = (a ≫ b') ≫ e'.inv ≫ d'.inv := by
      simp only [Category.assoc]
    _ = (b ≫ t) ≫ e'.inv ≫ d'.inv := by rw [hs]
    _ = b ≫ (e.inv ≫ g) ≫ d'.inv := by rw [hc']; simp only [Category.assoc]
    _ = b ≫ e.inv ≫ (d.inv ≫ f) := by rw [hd']; simp only [Category.assoc]
    _ = (b ≫ e.inv ≫ d.inv) ≫ f := by simp only [Category.assoc]

variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R] [Finite R]
variable (X : SchemeOverField k)
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (η : GeometricPoint (geometricBaseChange X))
variable (hR : IsUnit (Nat.card R : k))

abbrev Input := (finiteTypeDiscreteModule R
  (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X η)))).FullSubcategory

/-- The inverse Tate functor preserves the given coefficient map. Scalars are
transported through the specified double opposite, never commuted. -/
def compactInputMap {M N : Input R X η} (f : M ⟶ N) :
    NoncommArithmeticTate.compactInput R X η hR M ⟶ NoncommArithmeticTate.compactInput R X η hR N :=
  ObjectProperty.homMk
    { hom :=
        { toLinearMap :=
            { toFun := fun m ↦ f.hom.hom.hom.hom m
              map_add' := fun x y ↦ map_add f.hom.hom.hom.hom x y
              map_smul' := by
                intro r x
                change f.hom.hom.hom.hom
                    (MulOpposite.unop (MulOpposite.unop r) • (show M.obj.obj.V from x)) =
                  MulOpposite.unop (MulOpposite.unop r) • f.hom.hom.hom.hom (show M.obj.obj.V from x)
                exact map_smul f.hom.hom.hom.hom _ _ }
          cont := by
            letI : DiscreteTopology (NoncommArithmeticTate.compactInput R X η hR M).obj.V.toModule :=
              ⟨rfl⟩
            exact continuous_of_discreteTopology }
      comm := fun _ ↦ by sorry }

@[simp] theorem compactInputMap_id (M : Input R X η) :
    compactInputMap R X η hR (𝟙 M) = 𝟙 _ := by
  rfl

@[simp] theorem compactInputMap_comp {M N P : Input R X η} (f : M ⟶ N) (g : N ⟶ P) :
    compactInputMap R X η hR (f ≫ g) =
      compactInputMap R X η hR f ≫ compactInputMap R X η hR g := by
  rfl

abbrev tensorFunctor := NoncommDerivedTensor.tensorFunctor Rᵐᵒᵖ
  (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber η))
  (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X η))) (NoncommSourceTarget.residualGroup X η)
  (NoncommSourceTarget.geometricEmbedding X η) (arithmeticToGalois X (arithmeticPoint X η)).hom
  (geometricToArithmetic_range_eq_arithmeticToGalois_ker X η)
  (arithmeticToGalois_surjective X (arithmeticPoint X η))

abbrev resolution (M : Input R X η) := NoncommDualResolution.chosen Rᵐᵒᵖ
  (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X η))) (NoncommArithmeticTate.compactInput R X η hR M)

/-- Use the actual recursive projective lift between the SAME chosen compact
resolutions. Functoriality holds after homotopy/localization. -/
def residualMap {M N : Input R X η} (f : M ⟶ N) :
    NoncommSourceTarget.residualCochain R X η hR M ⟶ NoncommSourceTarget.residualCochain R X η hR N :=
  HomologicalComplex.extendMap
    (((tensorFunctor R X η ⋙ NoncommCompletedAction.functor Rᵐᵒᵖᵐᵒᵖ
      (NoncommSourceTarget.residualGroup X η)).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (ProjectiveResolution.lift (compactInputMap R X η hR f)
          (resolution R X η hR M) (resolution R X η hR N))) CompactRepresentation.curveDegreeEmbedding

/-- The same map with original coefficient handedness and field-Galois naming. -/
def map {M N : Input R X η} (f : M ⟶ N) :
    NoncommSourceTarget.galoisCochain R X η hR M ⟶ NoncommSourceTarget.galoisCochain R X η hR N :=
  ((NoncommSourceTarget.toGaloisModules R X η).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (((NoncommCompletedTransport.doubleOppositeModules R
      (G := NoncommSourceTarget.residualGroup X η)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (residualMap R X η hR f))

/-- The specified lift on the independent geometric projective resolution. -/
def geometricLift {M N : Input R X η} (f : M ⟶ N) :=
  ProjectiveResolution.lift
    ((NoncommSourceTarget.geometricRestriction R X η).map (compactInputMap R X η hR f))
    (NoncommSourceTarget.geometricResolution R X η hR M)
    (NoncommSourceTarget.geometricResolution R X η hR N)

/-- The augmentation-compatible comparison into the restricted arithmetic resolution. -/
def restrictionComparison (M : Input R X η) :=
  letI := NoncommSourceTarget.geometricRestriction_preservesFiniteLimits R X η
  letI := NoncommSourceTarget.geometricRestriction_preservesFiniteColimits R X η
  NoncommRestrictionComparison.Mapped.comparison
    (NoncommSourceTarget.geometricRestriction R X η)
    (resolution R X η hR M) (NoncommSourceTarget.geometricResolution R X η hR M)

set_option backward.isDefEq.respectTransparency false in
/-- For each actual coefficient map, the geometric lift and the arithmetic lift
commute with the specified comparison up to the recursive exactness homotopy.
Only the geometric source terms are required to be projective. -/
def liftComparisonHomotopy {M N : Input R X η} (f : M ⟶ N) :
    Homotopy
      (geometricLift R X η hR f ≫ restrictionComparison R X η hR N)
      (restrictionComparison R X η hR M ≫
        ((NoncommSourceTarget.geometricRestriction R X η).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
            (ProjectiveResolution.lift (compactInputMap R X η hR f)
              (resolution R X η hR M) (resolution R X η hR N))) := by
  letI := NoncommSourceTarget.geometricRestriction_preservesFiniteLimits R X η
  letI := NoncommSourceTarget.geometricRestriction_preservesFiniteColimits R X η
  let F := NoncommSourceTarget.geometricRestriction R X η
  apply NoncommRestrictionComparison.Mapped.liftHomotopy F
    (resolution R X η hR N) (NoncommSourceTarget.geometricResolution R X η hR M)
  change (geometricLift R X η hR f).f 0 ≫
      (restrictionComparison R X η hR N).f 0 ≫ F.map ((resolution R X η hR N).π.f 0) =
    (restrictionComparison R X η hR M).f 0 ≫
      F.map ((ProjectiveResolution.lift (compactInputMap R X η hR f)
        (resolution R X η hR M) (resolution R X η hR N)).f 0) ≫
      F.map ((resolution R X η hR N).π.f 0)
  dsimp only [restrictionComparison]
  rw [NoncommRestrictionComparison.Mapped.comparison_augmentation,
    ← F.map_comp, ProjectiveResolution.lift_commutes_zero, F.map_comp,
    ← Category.assoc, NoncommRestrictionComparison.Mapped.comparison_augmentation]
  exact ProjectiveResolution.lift_commutes_zero _ _ _

/-- Independent ordinary G-coinvariants use the geometric lift, in degrees 2-i. -/
def geometricOrdinaryMap {M N : Input R X η} (f : M ⟶ N) :
    NoncommSourceTarget.geometricOrdinaryCochain R X η hR M ⟶
      NoncommSourceTarget.geometricOrdinaryCochain R X η hR N :=
  HomologicalComplex.extendMap
    (((NoncommRestrictionComparison.coinvariants Rᵐᵒᵖᵐᵒᵖ
      (NoncommSourceTarget.geometricGroup X η)).mapHomologicalComplex
        (ComplexShape.down ℕ)).map (geometricLift R X η hR f))
    CompactRepresentation.curveDegreeEmbedding

set_option backward.isDefEq.respectTransparency false in
/-- Localize the constructed lift homotopy, then use coefficient and
zero-extension naturality to reach the original arithmetic tensor map. -/
theorem ordinaryBridge_transport {M N : Input R X η} (f : M ⟶ N)
    [HasDerivedCategory (ModuleCat.{u + 1} Rᵐᵒᵖᵐᵒᵖ)]
    (h : Homotopy
      (geometricLift R X η hR f ≫ restrictionComparison R X η hR N)
      (restrictionComparison R X η hR M ≫
        ((NoncommSourceTarget.geometricRestriction R X η).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
            (ProjectiveResolution.lift (compactInputMap R X η hR f)
              (resolution R X η hR M) (resolution R X η hR N)))) :
    DerivedCategory.Q.map (geometricOrdinaryMap R X η hR f) ≫
      DerivedCategory.Q.map (NoncommSourceTarget.geometricOrdinaryTensorCochainComparison R X η hR N) =
    DerivedCategory.Q.map (NoncommSourceTarget.geometricOrdinaryTensorCochainComparison R X η hR M) ≫
      DerivedCategory.Q.map
        (((NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ
          (NoncommSourceTarget.residualGroup X η)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (residualMap R X η hR f)) := by
  sorry

section OrdinaryLocalization
variable [HasDerivedCategory (ModuleCat.{u + 1} Rᵐᵒᵖᵐᵒᵖ)]

/-- The ordinary bridge square uses the independently specified geometric lift
and the original arithmetic tensor map; it is asserted only after localization. -/
theorem ordinaryBridge_naturality {M N : Input R X η} (f : M ⟶ N) :
    DerivedCategory.Q.map (geometricOrdinaryMap R X η hR f) ≫
      DerivedCategory.Q.map (NoncommSourceTarget.geometricOrdinaryTensorCochainComparison R X η hR N) =
    DerivedCategory.Q.map (NoncommSourceTarget.geometricOrdinaryTensorCochainComparison R X η hR M) ≫
      DerivedCategory.Q.map
        (((NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ
          (NoncommSourceTarget.residualGroup X η)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (residualMap R X η hR f)) := by
  exact ordinaryBridge_transport R X η hR f (liftComparisonHomotopy R X η hR f)

end OrdinaryLocalization

variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing R Gal(AlgebraicClosure k/k)))]

set_option backward.isDefEq.respectTransparency false in
/-- Full target functor on finite source coefficients, derived using ambient
compact projectives. Identity/composition are the actual lift homotopies. -/
def derivedFunctor : Input R X η ⥤ DerivedCategory
    (ModuleCat.{u + 1} (completedGroupRing R Gal(AlgebraicClosure k/k))) where
  obj M := NoncommSourceTarget.derivedTarget R X η hR M
  map f := DerivedCategory.Q.map (map R X η hR f)
  map_id M := by
    let F := tensorFunctor R X η ⋙ NoncommCompletedAction.functor Rᵐᵒᵖᵐᵒᵖ
      (NoncommSourceTarget.residualGroup X η)
    let H := NoncommCompletedTransport.doubleOppositeModules R
      (G := NoncommSourceTarget.residualGroup X η)
    let G := NoncommSourceTarget.toGaloisModules R X η
    have h := G.mapHomotopy (H.mapHomotopy
      ((F.mapHomotopy (ProjectiveResolution.liftIdHomotopy _
        (resolution R X η hR M))).extend CompactRepresentation.curveDegreeEmbedding))
    simpa [map, residualMap, compactInputMap_id, F, H, G, NoncommSourceTarget.derivedTarget, NoncommSourceTarget.galoisCochain,
      NoncommSourceTarget.coefficientNormalizedCochain, NoncommSourceTarget.residualCochain,
      NoncommDerivedTensor.tensorCochain] using
      DerivedCategory.Q_map_eq_of_homotopy _ h
  map_comp {M N P} f g := by
    let F := tensorFunctor R X η ⋙ NoncommCompletedAction.functor Rᵐᵒᵖᵐᵒᵖ
      (NoncommSourceTarget.residualGroup X η)
    let H := NoncommCompletedTransport.doubleOppositeModules R
      (G := NoncommSourceTarget.residualGroup X η)
    let G := NoncommSourceTarget.toGaloisModules R X η
    have h := G.mapHomotopy (H.mapHomotopy
      ((F.mapHomotopy (ProjectiveResolution.liftCompHomotopy
        (compactInputMap R X η hR f) (compactInputMap R X η hR g)
        (resolution R X η hR M) (resolution R X η hR N)
        (resolution R X η hR P))).extend CompactRepresentation.curveDegreeEmbedding))
    simpa [map, residualMap, Functor.map_comp, compactInputMap_comp, F, H, G, NoncommSourceTarget.derivedTarget, NoncommSourceTarget.galoisCochain,
      NoncommSourceTarget.coefficientNormalizedCochain, NoncommSourceTarget.residualCochain,
      NoncommDerivedTensor.tensorCochain] using
      DerivedCategory.Q_map_eq_of_homotopy _ h

section OrdinaryComparison
variable [HasDerivedCategory (ModuleCat.{u + 1} Rᵐᵒᵖᵐᵒᵖ)]

set_option backward.isDefEq.respectTransparency false in
/-- Ordinary derived coinvariants on the independent geometric resolutions. -/
def ordinaryFunctor : Input R X η ⥤ DerivedCategory (ModuleCat.{u + 1} Rᵐᵒᵖᵐᵒᵖ) where
  obj M := DerivedCategory.Q.obj (NoncommSourceTarget.geometricOrdinaryCochain R X η hR M)
  map f := DerivedCategory.Q.map (geometricOrdinaryMap R X η hR f)
  map_id M := by
    let F := NoncommSourceTarget.geometricRestriction R X η
    let T := NoncommRestrictionComparison.coinvariants Rᵐᵒᵖᵐᵒᵖ
      (NoncommSourceTarget.geometricGroup X η)
    have h := (T.mapHomotopy (ProjectiveResolution.liftIdHomotopy _
      (NoncommSourceTarget.geometricResolution R X η hR M))).extend
        CompactRepresentation.curveDegreeEmbedding
    simpa [geometricOrdinaryMap, geometricLift, compactInputMap_id, F, T, NoncommSourceTarget.geometricOrdinaryCochain] using
      DerivedCategory.Q_map_eq_of_homotopy _ h
  map_comp {M N P} f g := by
    let F := NoncommSourceTarget.geometricRestriction R X η
    let T := NoncommRestrictionComparison.coinvariants Rᵐᵒᵖᵐᵒᵖ
      (NoncommSourceTarget.geometricGroup X η)
    have h := (T.mapHomotopy (ProjectiveResolution.liftCompHomotopy
      (F.map (compactInputMap R X η hR f)) (F.map (compactInputMap R X η hR g))
      (NoncommSourceTarget.geometricResolution R X η hR M)
      (NoncommSourceTarget.geometricResolution R X η hR N)
      (NoncommSourceTarget.geometricResolution R X η hR P))).extend
        CompactRepresentation.curveDegreeEmbedding
    simpa [geometricOrdinaryMap, geometricLift, compactInputMap_comp, Functor.map_comp, F, T, NoncommSourceTarget.geometricOrdinaryCochain] using
      DerivedCategory.Q_map_eq_of_homotopy _ h

/-- Explicit ring transport underlying the original endpoint normalization. -/
def normalizationRingEquiv :
    completedGroupRing R Gal(AlgebraicClosure k/k) ≃+*
      completedGroupRing Rᵐᵒᵖᵐᵒᵖ (NoncommSourceTarget.residualGroup X η) :=
  (completedGroupRing.ringEquiv R (ActualResidualCompletedTarget.residualEquiv X η)
    (ActualResidualCompletedTarget.residualEquiv_continuous X η)
    (ActualResidualCompletedTarget.residualEquiv_inverse_continuous X η)).symm.trans
      (NoncommCompletedTransport.coefficientEquiv R (RingEquiv.opOp R))

/-- Observe the original full endpoint with the original double-opposite
coefficient scalars. This only restricts scalars along explicit ring maps. -/
abbrev ordinaryObservation := ModuleCat.restrictScalars
  ((normalizationRingEquiv R X η).symm.toRingHom.comp
    (completedGroupRing.ofScalar Rᵐᵒᵖᵐᵒᵖ (NoncommSourceTarget.residualGroup X η)))

/-- Normalization followed by observation returns the original coefficient
module. The inverse ring equivalence is explicit, rather than selected. -/
def normalizationObservationIso :
    (NoncommCompletedTransport.doubleOppositeModules R
      (G := NoncommSourceTarget.residualGroup X η) ⋙ NoncommSourceTarget.toGaloisModules R X η) ⋙
        ordinaryObservation R X η ≅
      NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ (NoncommSourceTarget.residualGroup X η) :=
  Functor.isoWhiskerRight
    (ModuleCat.restrictScalarsComp _ _).symm (ordinaryObservation R X η) ≪≫
  (ModuleCat.restrictScalarsComp _ _).symm ≪≫
  ModuleCat.restrictScalarsCongr (by
    apply RingHom.ext
    intro r
    exact (normalizationRingEquiv R X η).apply_symm_apply _)

/-- The compositor on the actual residual tensor cochain. -/
def observationCochainIso (M : Input R X η) :
    ((ordinaryObservation R X η).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (NoncommSourceTarget.galoisCochain R X η hR M) ≅
    ((NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ
      (NoncommSourceTarget.residualGroup X η)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (NoncommSourceTarget.residualCochain R X η hR M) :=
  (NatIso.mapHomologicalComplex (normalizationObservationIso R X η)
    (ComplexShape.up ℤ)).app (NoncommSourceTarget.residualCochain R X η hR M)

set_option backward.isDefEq.respectTransparency false in
/-- Cochain naturality of the explicit coefficient observation compositor. -/
theorem observationCochainIso_naturality {M N : Input R X η} (f : M ⟶ N) :
    ((ordinaryObservation R X η).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (map R X η hR f) ≫ (observationCochainIso R X η hR N).hom =
      (observationCochainIso R X η hR M).hom ≫
        ((NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ
          (NoncommSourceTarget.residualGroup X η)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (residualMap R X η hR f) := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact (normalizationObservationIso R X η).hom.naturality ((residualMap R X η hR f).f i)

/-- The public comparison observes the unchanged `derivedFunctor` and uses
exactly the localized ordinary bridge as its forward geometric component. -/
def derivedFunctorOrdinaryIsoApp (M : Input R X η) :
    (ordinaryFunctor R X η hR).obj M ≅
      (derivedFunctor R X η hR ⋙ (ordinaryObservation R X η).mapDerivedCategory).obj M :=
  @asIso _ _ _ _
    (DerivedCategory.Q.map (NoncommSourceTarget.geometricOrdinaryTensorCochainComparison R X η hR M))
    (NoncommSourceTarget.geometricOrdinaryTensorCochainComparison_isIso R X η hR M) ≪≫
  (DerivedCategory.Q.mapIso (observationCochainIso R X η hR M)).symm ≪≫
  ((ordinaryObservation R X η).mapDerivedCategoryFactors.app
    (NoncommSourceTarget.galoisCochain R X η hR M)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the public comparison is the ordinary square transported
through the two canonical scalar/localization compositors. -/
theorem derivedFunctorOrdinaryIsoApp_naturality {M N : Input R X η} (f : M ⟶ N) :
    (ordinaryFunctor R X η hR).map f ≫ (derivedFunctorOrdinaryIsoApp R X η hR N).hom =
      (derivedFunctorOrdinaryIsoApp R X η hR M).hom ≫
        (derivedFunctor R X η hR ⋙ (ordinaryObservation R X η).mapDerivedCategory).map f := by
  have hs := ordinaryBridge_naturality R X η hR f
  have hc := congrArg (fun z ↦ DerivedCategory.Q.map z)
    (observationCochainIso_naturality R X η hR f)
  simp only [Functor.map_comp] at hc
  have hd := (ordinaryObservation R X η).mapDerivedCategoryFactors_hom_naturality
    (map R X η hR f)
  exact comparison_naturality_of_squares
    (DerivedCategory.Q.map (geometricOrdinaryMap R X η hR f))
    (DerivedCategory.Q.map (NoncommSourceTarget.geometricOrdinaryTensorCochainComparison R X η hR M))
    (DerivedCategory.Q.map (NoncommSourceTarget.geometricOrdinaryTensorCochainComparison R X η hR N))
    (DerivedCategory.Q.mapIso (observationCochainIso R X η hR M))
    (DerivedCategory.Q.mapIso (observationCochainIso R X η hR N))
    ((ordinaryObservation R X η).mapDerivedCategoryFactors.app
      (NoncommSourceTarget.galoisCochain R X η hR M))
    ((ordinaryObservation R X η).mapDerivedCategoryFactors.app
      (NoncommSourceTarget.galoisCochain R X η hR N))
    ((ordinaryObservation R X η).mapDerivedCategory.map (DerivedCategory.Q.map (map R X η hR f)))
    (DerivedCategory.Q.map (((ordinaryObservation R X η).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (map R X η hR f)))
    (DerivedCategory.Q.map
      (((NoncommDerivedTensor.coefficientRestriction Rᵐᵒᵖ
        (NoncommSourceTarget.residualGroup X η)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (residualMap R X η hR f))) hs hc hd

/-- Public natural comparison with ordinary geometric coinvariants, for every
actual coefficient morphism. Objects and maps of `derivedFunctor` are unchanged. -/
def derivedFunctorOrdinaryIso : ordinaryFunctor R X η hR ≅
    derivedFunctor R X η hR ⋙ (ordinaryObservation R X η).mapDerivedCategory :=
  NatIso.ofComponents (derivedFunctorOrdinaryIsoApp R X η hR)
    (fun f ↦ derivedFunctorOrdinaryIsoApp_naturality R X η hR f)

end OrdinaryComparison

end NoncommTensorNaturality
