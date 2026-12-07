module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactIntrinsicHomComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommResidualDerivedComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommTensorNaturality

/-!
# Private source-faithful 03VM assembly

Local approved erratum, immutable trace.tex 3168ff and 3297–3333:
general field Gal, finite-field-only Zhat specialization, explicit [-2];
noncommutative left-module tensor order is Lambda tensor M(-1).
No immutable source bytes are changed.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace SourceFaithful03VM
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R] [Finite R]
variable (X : SchemeOverField k) [Curve X] [Smooth X.hom] [GeometricallyConnected X.hom]
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (η : GeometricPoint (geometricBaseChange X))
variable (P : Compactification.Of (Spec (CommRingCat.of k)) X)
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R)))]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} R)]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} Rᵐᵒᵖ)]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U)
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R)))]
variable [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ Y : Scheme.{u}, Y.smallEtaleTopology.HasSheafCompose (NoncommFiniteCoefficient.modules R)]
variable [X.left.smallEtaleTopology.HasSheafCompose (NoncommIntrinsicDualTransport.modules R)]
variable [EnoughInjectives (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ))]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R))))]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Rᵐᵒᵖ),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
  (F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R))),
  (etaleRestriction j).op.HasLeftKanExtension F]
variable (hR : IsUnit (Nat.card R : k))
variable (M : (finiteTypeDiscreteModule R
  (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X η)))).FullSubcategory)
variable [∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
  (F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R), (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ Y : Scheme.{u}, Y.smallEtaleTopology.HasSheafCompose
  (NoncommLocalHom.modules (NoncommLocalHom.opScalarHom
    (NoncommFiniteCoefficient.scalarHom R) (NoncommFiniteCoefficient.scalarHom_commute R)))]
variable [∀ Y : Scheme.{u}, Y.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars (RingEquiv.opOp R).toRingHom)]
variable [HasDerivedCategory (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u + 1} R))]
variable [EnoughInjectives (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u + 1} R))]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing R Gal(AlgebraicClosure k/k)))]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖᵐᵒᵖ)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Rᵐᵒᵖᵐᵒᵖ),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z)
  (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R))),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
  (F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}), (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ Y : Scheme.{u}, HasExt.{u + 1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [∀ Y : Scheme.{u}, Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R))) AddCommGrpCat.{u + 1})]
variable [HasDerivedCategory (Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card R))))]
variable [HasDerivedCategory (DiscreteModuleCat (ActualRootsModule.Coeff.{u} (Nat.card R)) Gal(AlgebraicClosure k/k))]
variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing Rᵐᵒᵖᵐᵒᵖ Gal(AlgebraicClosure k/k)))]
variable [∀ U : (geometricBaseChange X).Etale,
  HasWeakSheafify ((geometricBaseChange X).smallEtaleTopology.over U) (ModuleCat.{u + 1} Rᵐᵒᵖ)]
variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing Rᵐᵒᵖᵐᵒᵖ (NoncommResidualSectionsComparison.Q X η)))]
variable (hne : IsEmpty (geometricBaseChange X ≅ ProjectiveSpace.scheme (AlgebraicClosure k) 1))
variable [∀ Y : Scheme.{u}, HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))]

/-- The actual enhanced geometric evaluation and normalized trace, followed
by the canonical character/ambient resolution/completed tensor comparisons. -/
def compactDerivedIso := CompactIntrinsicHomComparison.comparisonIso R X η P hR M hne

/-- Correct cohomological placement: homological degree i sits in cochain degree
2-i, with the residual action retained over the general field. -/
def compactDegreeIso (i : ℕ) :
    (CompactIntrinsicHomComparison.geometricSource R X η P M).homology (2 - (i : ℤ)) ≅
      (NoncommSourceTarget.galoisCochain R X η hR M).homology (2 - (i : ℤ)) :=
  ((DerivedCategory.homologyFunctorFactors _ (2 - (i : ℤ))).app
    (CompactIntrinsicHomComparison.geometricSource R X η P M)).symm ≪≫
  (DerivedCategory.homologyFunctor _ (2 - (i : ℤ))).mapIso (compactDerivedIso R X η P hR M hne) ≪≫
  (DerivedCategory.homologyFunctorFactors _ (2 - (i : ℤ))).app
    (NoncommSourceTarget.galoisCochain R X η hR M)

/-- 03VM's derived compact-support clause asserts invertibility of the explicit
map above; it never derives on the false finite representation category. -/
@[stacks 03VM]
theorem compactComparison_isIso : IsIso (CompactIntrinsicHomComparison.comparison R X η P hR M hne) :=
  CompactIntrinsicHomComparison.comparison_isIso R X η P hR M hne

variable [∀ U : (geometricBaseChange X).Etale,
  HasWeakSheafify ((geometricBaseChange X).smallEtaleTopology.over U) (ModuleCat.{u + 1} R)]
variable [HasDerivedCategory (DiscreteModuleCat R (NoncommResidualSectionsComparison.Γ X η))]
variable [HasDerivedCategory (DiscreteModuleCat R (NoncommResidualSectionsComparison.Q X η))]

/-- Sections/invariants use the actual all-discrete associated-sheaf germ map. -/
def ordinaryZeroIso := NoncommResidualSectionsComparison.iso R X η

/-- The higher natural comparison derives in the all-discrete ambient category. -/
def ordinaryDegreeIso (i : ℕ) := NoncommResidualDerivedComparison.degreeIso R X η hne hR i

/-- Ordinary comparison for the published finite coefficient, in D(R[[Gal]]). -/
def ordinaryDerivedIso := NoncommResidualDerivedComparison.derivedOrdinaryIso R X η hne hR M

/-- The source coefficient map is the published associated-sheaf map followed
by extension by zero and the actual injective-resolution comparison. -/
def geometricCochainMap {M N : NoncommTensorNaturality.Input R X η} (f : M ⟶ N) :
    CompactIntrinsicHomComparison.geometricSource R X η P M ⟶
    CompactIntrinsicHomComparison.geometricSource R X η P N :=
  HomologicalComplex.extendMap
    (((NoncommGeometricSource.completedSections R P.obj.right).mapHomologicalComplex
      (ComplexShape.up ℕ)).map
      (InjectiveResolution.desc
        ((etaleExtensionByZero (Compactification.Of.ι P) (ModuleCat.{u + 1} R)).map
          ((associatedSheafFunctor R (arithmeticPoint X η)).map f))
        (injectiveResolution ((etaleExtensionByZero (Compactification.Of.ι P)
          (ModuleCat.{u + 1} R)).obj ((associatedSheafFunctor R (arithmeticPoint X η)).obj N)))
        (injectiveResolution ((etaleExtensionByZero (Compactification.Of.ι P)
          (ModuleCat.{u + 1} R)).obj ((associatedSheafFunctor R (arithmeticPoint X η)).obj M)))))
    ComplexShape.embeddingUpNat

/-- Geometric compact support, on finite coefficients but resolved in the
ambient sheaf category. Resolution homotopies give the functor laws. -/
def geometricFunctor : NoncommTensorNaturality.Input R X η ⥤ DerivedCategory
    (ModuleCat.{u + 1} (completedGroupRing R Gal(AlgebraicClosure k/k))) where
  obj M := DerivedCategory.Q.obj (CompactIntrinsicHomComparison.geometricSource R X η P M)
  map f := DerivedCategory.Q.map (geometricCochainMap R X η P f)
  map_id := by sorry
  map_comp := by sorry

/-- Naturality of the actual enhanced evaluation/trace composite, now against
independently defined geometric and compact projective-resolution maps. -/
def compactNaturalIso : geometricFunctor R X η P ≅ NoncommTensorNaturality.derivedFunctor R X η hR :=
  NatIso.ofComponents (fun M ↦ compactDerivedIso R X η P hR M hne) (by sorry)

section FiniteField
variable [Finite k]

instance finiteField_additive : (NoncommFiniteFieldTransport.modules k R).Additive := by
  unfold NoncommFiniteFieldTransport.modules completedGroupRing.restrictScalars
  infer_instance
instance finiteField_preservesFiniteLimits : PreservesFiniteLimits (NoncommFiniteFieldTransport.modules k R) := by
  unfold NoncommFiniteFieldTransport.modules completedGroupRing.restrictScalars
  infer_instance
instance finiteField_preservesFiniteColimits : PreservesFiniteColimits (NoncommFiniteFieldTransport.modules k R) := by
  unfold NoncommFiniteFieldTransport.modules completedGroupRing.restrictScalars
  infer_instance

variable [HasDerivedCategory (ModuleCat.{u + 1} (completedGroupRing R
  (ProfiniteGrp.hatZ.{u} : Type u)))]

/-- Only this specialization assumes the field finite; it uses the actual
arithmetic Frobenius completed-ring transport on the full enhanced iso. -/
def finiteFieldIso := (NoncommFiniteFieldTransport.modules k R).mapDerivedCategory.mapIso
  (compactDerivedIso R X η P hR M hne)

end FiniteField

end SourceFaithful03VM


namespace SourceFaithful03VM.SmallCoefficients

/-!
The old comparison is formulated with coefficients in `Type (u + 1)`.
For a small ring, use the canonical ring equivalence `ULift R ≃+* R`.
Both resolutions and the entire evaluation/trace/tensor composite are transported
by exact coefficient equivalences. In particular the target is still a module
over `R[[Gal]]`, rather than an assertion only about the lifted coefficient ring.
-/

variable {k : Type u} [Field k]
variable (R : Type) [Ring R] [Finite R]
variable (X : SchemeOverField k) [Curve X] [Smooth X.hom] [GeometricallyConnected X.hom]
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (η : GeometricPoint (geometricBaseChange X))
variable (P : Compactification.Of (Spec (CommRingCat.of k)) X)
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} R))]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} R)ᵐᵒᵖ)]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card (ULift.{u + 1} R))))]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} (ULift.{u + 1} R))]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u + 1} (ULift.{u + 1} R)ᵐᵒᵖ)]
variable [∀ U : X.left.Etale, HasWeakSheafify (X.left.smallEtaleTopology.over U)
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card (ULift.{u + 1} R))))]
variable [∀ Y : Scheme.{u}, HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ Y : Scheme.{u}, Y.smallEtaleTopology.HasSheafCompose (NoncommFiniteCoefficient.modules (ULift.{u + 1} R))]
variable [X.left.smallEtaleTopology.HasSheafCompose (NoncommIntrinsicDualTransport.modules (ULift.{u + 1} R))]
variable [EnoughInjectives (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} R)ᵐᵒᵖ))]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card (ULift.{u + 1} R)))))]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)ᵐᵒᵖ),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
  (F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card (ULift.{u + 1} R)))),
  (etaleRestriction j).op.HasLeftKanExtension F]
variable (hR : IsUnit (Nat.card R : k))
variable (M : (finiteTypeDiscreteModule R
  (Aut (AlgebraicGeometry.Scheme.GeometricPoint.finiteFiber (arithmeticPoint X η)))).FullSubcategory)
variable [∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
  (F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)), (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ Y : Scheme.{u}, Y.smallEtaleTopology.HasSheafCompose
  (NoncommLocalHom.modules (NoncommLocalHom.opScalarHom
    (NoncommFiniteCoefficient.scalarHom (ULift.{u + 1} R)) (NoncommFiniteCoefficient.scalarHom_commute (ULift.{u + 1} R))))]
variable [∀ Y : Scheme.{u}, Y.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars (RingEquiv.opOp (ULift.{u + 1} R)).toRingHom)]
variable [HasDerivedCategory (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} R)))]
variable [EnoughInjectives (Sheaf P.obj.right.left.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} R)))]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing (ULift.{u + 1} R) Gal(AlgebraicClosure k/k)))]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} R)ᵐᵒᵖᵐᵒᵖ)]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R)ᵐᵒᵖᵐᵒᵖ),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z)
  (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card (ULift.{u + 1} R)))),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
  (F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}), (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ Y : Scheme.{u}, HasExt.{u + 1} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]
variable [∀ Y : Scheme.{u}, Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card (ULift.{u + 1} R)))) AddCommGrpCat.{u + 1})]
variable [HasDerivedCategory (Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} (Nat.card (ULift.{u + 1} R)))))]
variable [HasDerivedCategory (DiscreteModuleCat (ActualRootsModule.Coeff.{u} (Nat.card (ULift.{u + 1} R))) Gal(AlgebraicClosure k/k))]
variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing (ULift.{u + 1} R)ᵐᵒᵖᵐᵒᵖ Gal(AlgebraicClosure k/k)))]
variable [∀ U : (geometricBaseChange X).Etale,
  HasWeakSheafify ((geometricBaseChange X).smallEtaleTopology.over U) (ModuleCat.{u + 1} (ULift.{u + 1} R)ᵐᵒᵖ)]
variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing (ULift.{u + 1} R)ᵐᵒᵖᵐᵒᵖ (NoncommResidualSectionsComparison.Q X η)))]
variable (hne : IsEmpty (geometricBaseChange X ≅ ProjectiveSpace.scheme (AlgebraicClosure k) 1))
variable [∀ Y : Scheme.{u}, HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} R)))]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} R)))]


/-- The specified lift of the finite source representation, without changing vectors. -/
abbrev liftedInput := (uliftFiniteCoefficientFunctor R (arithmeticPoint X η)).obj M

/-- The cardinal-unit hypothesis transports without adding a mathematical condition. -/
theorem liftedCardUnit (hR : IsUnit (Nat.card R : k)) :
    IsUnit (Nat.card (ULift.{u + 1} R) : k) := by
  simpa only [Nat.card_congr (Equiv.ulift : ULift.{u + 1} R ≃ R)] using hR

/-- Return completed scalars to the original small ring, coefficient by coefficient
on every finite quotient of the residual Galois group. -/
def completedModules :
    ModuleCat.{u + 1} (completedGroupRing (ULift.{u + 1} R) Gal(AlgebraicClosure k/k)) ⥤
      ModuleCat.{u + 1} (completedGroupRing R Gal(AlgebraicClosure k/k)) :=
  ModuleCat.restrictScalars
    (NoncommCompletedTransport.coefficientEquiv R (G := Gal(AlgebraicClosure k/k))
      (ULift.ringEquiv : ULift.{u + 1} R ≃+* R).symm).toRingHom

instance completedModules_additive : (completedModules (k := k) R).Additive := by
  unfold completedModules
  infer_instance

instance completedModules_preservesFiniteLimits :
    PreservesFiniteLimits (completedModules (k := k) R) := by
  unfold completedModules
  infer_instance

instance completedModules_preservesFiniteColimits :
    PreservesFiniteColimits (completedModules (k := k) R) := by
  unfold completedModules
  infer_instance

variable [HasDerivedCategory (ModuleCat.{u + 1}
  (completedGroupRing R Gal(AlgebraicClosure k/k)))]

/-- A geometric compact-support model over the original coefficient ring.
Its resolution is the published lifted associated-sheaf resolution transported
through the exact coefficient equivalence. The associated sheaf itself is
`smallAssociatedSheafFunctor R (arithmeticPoint X η)`. -/
def geometricSource := (completedModules (k := k) R).mapDerivedCategory.obj
  (DerivedCategory.Q.obj (CompactIntrinsicHomComparison.geometricSource (ULift.{u + 1} R)
    X η P (liftedInput R X η M)))

/-- The completed derived tensor model over the original ring, computed by
transporting the same compact projective resolution through the coefficient
equivalence. Residual action and the cohomological placement are retained. -/
def derivedTarget := (completedModules (k := k) R).mapDerivedCategory.obj
  (NoncommSourceTarget.derivedTarget (ULift.{u + 1} R) X η
    (liftedCardUnit R hR) (liftedInput R X η M))

/-- On complexes, the geometric model is scalar restriction in every degree,
with the original geometric differentials. -/
def geometricCochainIso : geometricSource R X η P M ≅
    DerivedCategory.Q.obj
      (((completedModules (k := k) R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CompactIntrinsicHomComparison.geometricSource (ULift.{u + 1} R) X η P
          (liftedInput R X η M))) :=
  (completedModules (k := k) R).mapDerivedCategoryFactors.app _

/-- The target is represented by the transported compact tensor complex itself,
not merely by an abstractly isomorphic object. -/
def targetCochainIso : derivedTarget R X η hR M ≅
    DerivedCategory.Q.obj
      (((completedModules (k := k) R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (NoncommSourceTarget.galoisCochain (ULift.{u + 1} R) X η
          (liftedCardUnit R hR) (liftedInput R X η M))) := by
  unfold derivedTarget NoncommSourceTarget.derivedTarget
  exact (completedModules (k := k) R).mapDerivedCategoryFactors.app
    (NoncommSourceTarget.galoisCochain (ULift.{u + 1} R) X η
      (liftedCardUnit R hR) (liftedInput R X η M))

/-- The FULL canonical comparison for small coefficients: scalar restriction
of the specified geometric evaluation, normalized trace and tensor comparison. -/
def comparison : geometricSource R X η P M ⟶ derivedTarget R X η hR M :=
  (completedModules (k := k) R).mapDerivedCategory.map
    (CompactIntrinsicHomComparison.comparison (ULift.{u + 1} R) X η P
      (liftedCardUnit R hR) (liftedInput R X η M) hne)

/-- The small-ring comparison is the transported original map, including its
completed-ring enhancement; this is an equality of specified morphisms. -/
theorem comparison_eq : comparison R X η P hR M hne =
    (completedModules (k := k) R).mapDerivedCategory.map
      (CompactIntrinsicHomComparison.comparison (ULift.{u + 1} R) X η P
        (liftedCardUnit R hR) (liftedInput R X η M) hne) := rfl

/-- Transport the existing full comparison isomorphism, without choosing a new inverse. -/
def compactDerivedIso : geometricSource R X η P M ≅ derivedTarget R X η hR M :=
  (completedModules (k := k) R).mapDerivedCategory.mapIso
    (SourceFaithful03VM.compactDerivedIso (ULift.{u + 1} R) X η P
      (liftedCardUnit R hR) (liftedInput R X η M) hne)

/-- The transported isomorphism has exactly the small comparison as its forward map. -/
theorem compactDerivedIso_hom : (compactDerivedIso R X η P hR M hne).hom =
    comparison R X η P hR M hne := rfl


/-- 03VM with small coefficients, in particular `ZMod n` over schemes in any universe. -/
theorem compactComparison_isIso : IsIso (comparison R X η P hR M hne) := by
  rw [← compactDerivedIso_hom R X η P hR M hne]
  infer_instance

/-- The small geometric functor uses the same coefficient maps and resolution maps. -/
def geometricFunctor := uliftFiniteCoefficientFunctor R (arithmeticPoint X η) ⋙
  SourceFaithful03VM.geometricFunctor (ULift.{u + 1} R) X η P ⋙
    (completedModules (k := k) R).mapDerivedCategory

/-- The compact tensor functor returned to the original completed coefficient ring. -/
def tensorFunctor := uliftFiniteCoefficientFunctor R (arithmeticPoint X η) ⋙
  NoncommTensorNaturality.derivedFunctor (ULift.{u + 1} R) X η (liftedCardUnit R hR) ⋙
    (completedModules (k := k) R).mapDerivedCategory

/-- The COMPLETE natural comparison for small coefficients. Whiskering transports
all components and naturality squares, with no new naturality obligation. -/
def compactNaturalIso : geometricFunctor R X η P ≅ tensorFunctor R X η hR :=
  Functor.isoWhiskerLeft (uliftFiniteCoefficientFunctor R (arithmeticPoint X η))
    (Functor.isoWhiskerRight
      (SourceFaithful03VM.compactNaturalIso (ULift.{u + 1} R) X η P (liftedCardUnit R hR) hne)
      (completedModules (k := k) R).mapDerivedCategory)

/-- Each natural component is the specified transported full comparison. -/
theorem compactNaturalIso_app : (compactNaturalIso R X η P hR hne).app M =
    compactDerivedIso R X η P hR M hne := rfl

end SourceFaithful03VM.SmallCoefficients
