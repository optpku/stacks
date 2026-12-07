module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricCochainPullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompletedCochainTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactificationChange

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace NoncommCompactificationTransport
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R]
variable (X : SchemeOverField k)
variable (P Q : Compactification.Of (Spec (CommRingCat.of k)) X)
variable (f : Q.obj.right ⟶ P.obj.right)
variable (hcart : IsPullback (𝟙 X.left) (Compactification.Of.ι Q) (Compactification.Of.ι P) f.left)

/-- Restrict the same module sections along the actual fixed-interior site isomorphism. -/
def restrictionIso :
    (smallEtalePullback f.left).sheafPushforwardContinuous (ModuleCat.{u + 1} R)
      P.obj.right.left.smallEtaleTopology Q.obj.right.left.smallEtaleTopology ⋙
      etaleRestrictionSheaf (Compactification.Of.ι P) (ModuleCat.{u + 1} R) ≅
    etaleRestrictionSheaf (Compactification.Of.ι Q) (ModuleCat.{u + 1} R) :=
  Functor.sheafPushforwardContinuousComp'
    (ActualCompactificationChange.siteIso
      (Compactification.Of.ι P) (Compactification.Of.ι Q) f.left hcart).symm
    (ModuleCat.{u + 1} R) X.left.smallEtaleTopology
    P.obj.right.left.smallEtaleTopology Q.obj.right.left.smallEtaleTopology

variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ {Y Z : Scheme.{u}} (g : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
  (smallEtalePullback g).op.HasLeftKanExtension F]
variable [hEtaleKan : ∀ {Y Z : Scheme.{u}} (j : Y ⟶ Z) [IsOpenImmersion j]
  (F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
  (etaleRestriction j).op.HasLeftKanExtension F]

/-- Actual inverse-image/extension-by-zero mate over an arbitrary coefficient ring. -/
def extensionIso :
    (@etaleExtensionByZero _ _ (Compactification.Of.ι P) _ (ModuleCat.{u + 1} R) _
      (fun F => hEtaleKan (Compactification.Of.ι P) F) _) ⋙
      NoncommGeometricSource.modulePullback R f.left ≅
    @etaleExtensionByZero _ _ (Compactification.Of.ι Q) _ (ModuleCat.{u + 1} R) _
      (fun F => hEtaleKan (Compactification.Of.ι Q) F) _ :=
  letI : ∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R,
      (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F :=
    fun F => hEtaleKan (Compactification.Of.ι P) F
  letI : ∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R,
      (etaleRestriction (Compactification.Of.ι Q)).op.HasLeftKanExtension F :=
    fun F => hEtaleKan (Compactification.Of.ι Q) F
  (((etaleExtensionByZero_adjunction (Compactification.Of.ι P) (ModuleCat.{u + 1} R)).comp
    (smallEtalePullback_sheafAdjunction f.left (ModuleCat.{u + 1} R))).ofNatIsoRight
      (restrictionIso R X P Q f hcart)).leftAdjointUniq
    (etaleExtensionByZero_adjunction (Compactification.Of.ι Q) (ModuleCat.{u + 1} R))

variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))]
variable (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R))

abbrev coefficient (P : Compactification.Of (Spec (CommRingCat.of k)) X) :=
  (@etaleExtensionByZero _ _ (Compactification.Of.ι P) _ (ModuleCat.{u + 1} R) _
    (fun F => hEtaleKan (Compactification.Of.ι P) F) _).obj F

/-- Actual residual-equivariant cochain refinement: geometric pullback,
injective-resolution comparison, and precisely the displayed extension mate. -/
def discreteMap :
    NoncommGeometricSource.arithmeticDiscreteCochain R P.obj.right (coefficient (hEtaleKan := hEtaleKan) R X F P) ⟶
    NoncommGeometricSource.arithmeticDiscreteCochain R Q.obj.right (coefficient (hEtaleKan := hEtaleKan) R X F Q) :=
  NoncommGeometricCochainPullback.map R f
    ((extensionIso (hEtaleKan := hEtaleKan) R X P Q f hcart).hom.app F)

/-- Relate completion after geometric sections to the original completed source. -/
def completedSourceIso (P : Compactification.Of (Spec (CommRingCat.of k)) X)
    (F : Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} R)) :
    NoncommCompletedCochainTransport.cochain R Gal(AlgebraicClosure k/k)
      (NoncommGeometricSource.arithmeticDiscreteCochain R P.obj.right (coefficient (hEtaleKan := hEtaleKan) R X F P)) ≅
    NoncommGeometricSource.arithmeticCochain R P.obj.right (coefficient (hEtaleKan := hEtaleKan) R X F P) :=
  ComplexShape.embeddingUpNat.mapAppIso (NoncommPointwiseCompletedAction.functor R Gal(AlgebraicClosure k/k))
    (((NoncommGeometricSource.discreteSections R P.obj.right).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (injectiveResolution (coefficient (hEtaleKan := hEtaleKan) R X F P)).cocomplex)

/-- The completed-ring map is the specified discrete refinement transported
through the canonical source identifications. -/
def completedMap :
    NoncommGeometricSource.arithmeticCochain R P.obj.right (coefficient (hEtaleKan := hEtaleKan) R X F P) ⟶
    NoncommGeometricSource.arithmeticCochain R Q.obj.right (coefficient (hEtaleKan := hEtaleKan) R X F Q) :=
  (completedSourceIso (hEtaleKan := hEtaleKan) R X P F).inv ≫
  ((NoncommPointwiseCompletedAction.functor R Gal(AlgebraicClosure k/k)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map
      (discreteMap (hEtaleKan := hEtaleKan) R X P Q f hcart F) ≫
  (completedSourceIso (hEtaleKan := hEtaleKan) R X Q F).hom

variable [hfinite : Finite R] [hproper : IsProper f.left]

include hfinite hproper in
/-- Proper base change for torsion module sheaves applies to this specific
refinement map, which is an isomorphism over the fixed open interior. -/
theorem discreteMap_quasiIso : QuasiIso
    (discreteMap (hEtaleKan := hEtaleKan) R X P Q f hcart F) := by sorry

include hfinite hproper in
theorem completedMap_quasiIso : QuasiIso
    (completedMap (hEtaleKan := hEtaleKan) R X P Q f hcart F) := by sorry

variable [HasDerivedCategory (ModuleCat.{u + 1} (completedGroupRing R Gal(AlgebraicClosure k/k)))]

/-- Invert only the actual proper-refinement map after its quasi-isomorphism theorem. -/
def derivedIso :
    DerivedCategory.Q.obj (NoncommGeometricSource.arithmeticCochain R P.obj.right (coefficient (hEtaleKan := hEtaleKan) R X F P)) ≅
    DerivedCategory.Q.obj (NoncommGeometricSource.arithmeticCochain R Q.obj.right (coefficient (hEtaleKan := hEtaleKan) R X F Q)) :=
  -- Local instance justification (proof-local temporary data): proper base change for this explicit map.
  letI := completedMap_quasiIso (hEtaleKan := hEtaleKan) R X P Q f hcart F
  asIso (DerivedCategory.Q.map
    (completedMap (hEtaleKan := hEtaleKan) R X P Q f hcart F))

end NoncommCompactificationTransport
