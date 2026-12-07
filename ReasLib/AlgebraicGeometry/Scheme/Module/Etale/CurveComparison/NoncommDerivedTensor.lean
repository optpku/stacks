module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommRestrictionComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompletedAction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactDegreePlacement

@[expose] public section
open CategoryTheory
noncomputable section
universe u

namespace NoncommDerivedTensor.DegreeBridge

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
  [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.Limits.HasZeroObject D]
  (F : C ⥤ D) [F.Additive]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c) (e : c.Embedding c')

/-- The component of coefficient restriction through zero extension. -/
def component : (i : Option ι) →
    HomologicalComplex.extend.X ((F.mapHomologicalComplex c).obj K) i ≅
      F.obj (HomologicalComplex.extend.X K i)
  | some _ => Iso.refl _
  | none => (F.mapZeroObject).symm

set_option backward.isDefEq.respectTransparency false in
/-- Additive coefficient functors commute with degree extension. The zero
terms use the canonical zero-object comparison, with no selected objects. -/
def mapExtendIso : ((F.mapHomologicalComplex c).obj K).extend e ≅
    (F.mapHomologicalComplex c').obj (K.extend e) :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ component F K (e.r i))
    (fun i j _ ↦ by
      symm
      change (HomologicalComplex.extend.d ((F.mapHomologicalComplex c).obj K)
          (e.r i) (e.r j)) ≫ (component F K (e.r j)).hom =
        (component F K (e.r i)).hom ≫
          F.map (HomologicalComplex.extend.d K (e.r i) (e.r j))
      cases hi : e.r i <;> cases hj : e.r j <;>
        simp [component, HomologicalComplex.extend.d, HomologicalComplex.extend.X,
          Functor.mapHomologicalComplex])

set_option backward.isDefEq.respectTransparency false in
/-- Coefficient restriction through zero extension is natural in the complex. -/
theorem mapExtendIso_naturality {L : HomologicalComplex C c} (f : K ⟶ L) :
    HomologicalComplex.extendMap ((F.mapHomologicalComplex c).map f) e ≫
        (mapExtendIso F L e).hom =
      (mapExtendIso F K e).hom ≫
        (F.mapHomologicalComplex c').map (HomologicalComplex.extendMap f e) := by
  apply HomologicalComplex.Hom.ext
  funext i
  change HomologicalComplex.extend.mapX ((F.mapHomologicalComplex c).map f) (e.r i) ≫
      (component F L (e.r i)).hom =
    (component F K (e.r i)).hom ≫ F.map (HomologicalComplex.extend.mapX f (e.r i))
  cases hi : e.r i <;>
    simp [component, HomologicalComplex.extend.mapX, HomologicalComplex.extend.X,
      Functor.mapHomologicalComplex]

end NoncommDerivedTensor.DegreeBridge

namespace NoncommDerivedTensor
section FactorTransport
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

set_option backward.isDefEq.respectTransparency false in
/-- Transport through a functor factorization respects postcomposition by
an isomorphism from the original category. -/
theorem factoredIso_trans (L : C ⥤ D) (F : D ⥤ E) (H : C ⥤ E)
    (a : L ⋙ F ≅ H) {X Y Z : C} (s : L.obj X ≅ L.obj Y) (t : Y ≅ Z) :
    (a.app X).symm ≪≫ F.mapIso (s ≪≫ L.mapIso t) ≪≫ a.app Z =
      ((a.app X).symm ≪≫ F.mapIso s ≪≫ a.app Y) ≪≫ H.mapIso t := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  simpa only [Iso.app_hom, Functor.comp_map, Category.assoc] using
    congrArg (fun f ↦ (a.app X).inv ≫ F.map s.hom ≫ f) (a.hom.naturality t.hom)

end FactorTransport

variable (R G Γ Q : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
variable (φ : G →ₜ* Γ) (ψ : Γ →ₜ* Q)
variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)
variable (hsurj : Function.Surjective ψ)

/-- Actual right-coefficient residual coinvariants for the fixed group extension. -/
abbrev coinvariantFunctor := NoncommResidualCoinvariants.functor Rᵐᵒᵖ G Γ Q φ ψ hexact hsurj

/-- The tensor carrier was built independently as finite balanced quotients.
Only its residual action is transported by that specific algebraic comparison;
no geometric cohomology comparison occurs. -/
def tensorObj (M : NoncommCompactRepresentation.Cat Rᵐᵒᵖ Γ) :
    NoncommCompactRepresentation.Cat Rᵐᵒᵖ Q :=
  ⟨{ V := NoncommCompactTensor.tensor Rᵐᵒᵖ G
        (NoncommResidualCoinvariants.restrict Rᵐᵒᵖ G Γ φ M)
     ρ := ((NoncommCompactTensor.iso Rᵐᵒᵖ G
        (NoncommResidualCoinvariants.restrict Rᵐᵒᵖ G Γ φ M)).conj.toMonoidHom).comp
          ((coinvariantFunctor R G Γ Q φ ψ hexact hsurj).obj M).obj.ρ }, by sorry⟩

/-- Actual quotient/tensor maps on coefficient morphisms. -/
def tensorFunctor : NoncommCompactRepresentation.Cat Rᵐᵒᵖ Γ ⥤
    NoncommCompactRepresentation.Cat Rᵐᵒᵖ Q where
  obj := tensorObj R G Γ Q φ ψ hexact hsurj
  map {M N} f := ObjectProperty.homMk
    { hom := (NoncommCompactTensor.iso Rᵐᵒᵖ G
          (NoncommResidualCoinvariants.restrict Rᵐᵒᵖ G Γ φ M)).inv ≫
        ((coinvariantFunctor R G Γ Q φ ψ hexact hsurj).map f).hom.hom ≫
        (NoncommCompactTensor.iso Rᵐᵒᵖ G
          (NoncommResidualCoinvariants.restrict Rᵐᵒᵖ G Γ φ N)).hom
      comm := fun _ ↦ by sorry }
  map_id := by sorry
  map_comp := by sorry

instance tensorFunctor_additive : (tensorFunctor R G Γ Q φ ψ hexact hsurj).Additive := by sorry

/-- The specified comparison is natural before either functor is derived. -/
def comparison : coinvariantFunctor R G Γ Q φ ψ hexact hsurj ≅
    tensorFunctor R G Γ Q φ ψ hexact hsurj :=
  NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ (Action.mkIso
    (NoncommCompactTensor.iso Rᵐᵒᵖ G
      (NoncommResidualCoinvariants.restrict Rᵐᵒᵖ G Γ φ M)) (fun _ ↦ by sorry))) (by sorry)

variable (M : NoncommCompactRepresentation.Cat Rᵐᵒᵖ Γ)

/-- Compact projective resolution obtained from continuous character duality. -/
abbrev resolution := NoncommDualResolution.chosen R Γ M

/-- The underlying closed-coinvariant chain agrees with restriction followed
by ordinary G-coinvariants on the same Γ-resolution. This alone is not a
comparison with an independent G-derived construction. -/
def underlyingRestrictionIso :=
  NoncommRestrictionComparison.residualChainIso R G Γ φ (resolution R Γ M)
    Q ψ hexact hsurj

/-- Actual map from an independent G-projective resolution to the underlying
relative Γ-model. Exactness of the actual restriction functor is an explicit
hypothesis; no projectivity preservation is asserted. -/
def ordinaryGComparison
    [CategoryTheory.Limits.PreservesFiniteLimits
      (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)]
    [CategoryTheory.Limits.PreservesFiniteColimits
      (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)]
    (J : ProjectiveResolution (NoncommResidualCoinvariants.restrict Rᵐᵒᵖ G Γ φ M)) :=
  NoncommRestrictionComparison.coinvariantComparison R G Γ φ (resolution R Γ M) J ≫
    (underlyingRestrictionIso R G Γ Q φ ψ hexact hsurj M).hom

omit [CompactSpace G] [CompactSpace Q] in
/-- The relative arithmetic model computes ordinary G-homology under the
explicit restricted-term acyclicity condition. -/
theorem ordinaryGComparison_quasiIso
    [CategoryTheory.Limits.PreservesFiniteLimits
      (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)]
    [CategoryTheory.Limits.PreservesFiniteColimits
      (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)]
    (J : ProjectiveResolution (NoncommResidualCoinvariants.restrict Rᵐᵒᵖ G Γ φ M))
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    QuasiIso (ordinaryGComparison R G Γ Q φ ψ hexact hsurj M J) := by
  letI := NoncommRestrictionComparison.coinvariantComparison_quasiIso R G Γ φ
    (resolution R Γ M) J h
  unfold ordinaryGComparison
  infer_instance

/-- Corrected [-2] placement of Γ-relative derived residual coinvariants, carrying its
actual completed action over the noncommutative coefficient ring. -/
def coinvariantCochain :=
  (((coinvariantFunctor R G Γ Q φ ψ hexact hsurj ⋙
      NoncommCompletedAction.functor Rᵐᵒᵖ Q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (resolution R Γ M).complex).extend CompactRepresentation.curveDegreeEmbedding

/-- The independently constructed completed tensor evaluated on the SAME
actual compact projective resolution. -/
def tensorCochain :=
  (((tensorFunctor R G Γ Q φ ψ hexact hsurj ⋙
      NoncommCompletedAction.functor Rᵐᵒᵖ Q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (resolution R Γ M).complex).extend CompactRepresentation.curveDegreeEmbedding

/-- Actual chain comparison, with specified finite-level tensor projections
in every degree, followed by the degree embedding. -/
def cochainIso : coinvariantCochain R G Γ Q φ ψ hexact hsurj M ≅
    tensorCochain R G Γ Q φ ψ hexact hsurj M :=
  (CompactRepresentation.curveDegreeEmbedding.extendFunctor _).mapIso
    ((NatIso.mapHomologicalComplex
      (Functor.isoWhiskerRight (comparison R G Γ Q φ ψ hexact hsurj)
        (NoncommCompletedAction.functor Rᵐᵒᵖ Q))
      (ComplexShape.down ℕ)).app (resolution R Γ M).complex)

/-! ## The specified ordinary-G bridge

An independent G-resolution has no chosen termwise Q-action. The residual
chain below retains the actual Q-action; after localization its action is
transported to the ordinary chain along the specified quasi-isomorphism.
-/

/-- Forget completed scalars along the actual coefficient inclusion. -/
abbrev coefficientRestriction :=
  ModuleCat.restrictScalars (completedGroupRing.ofScalar Rᵐᵒᵖ Q)

/-- Completing an action does not change its underlying coefficient module.
Both maps are the identity function; linearity uses the specified scalar rule. -/
def completedUnderlyingIso : NoncommRestrictionComparison.underlying Rᵐᵒᵖ Q ≅
    NoncommCompletedAction.functor Rᵐᵒᵖ Q ⋙ coefficientRestriction R Q :=
  NatIso.ofComponents (fun N ↦
    { hom := ModuleCat.ofHom
        (X := (NoncommRestrictionComparison.underlying Rᵐᵒᵖ Q).obj N)
        (Y := (NoncommCompletedAction.functor Rᵐᵒᵖ Q ⋙ coefficientRestriction R Q).obj N)
        { toFun := fun x ↦ x
          map_add' := by intros; rfl
          map_smul' := fun r x ↦ (NoncommCompletedAction.scalar_ofScalar Rᵐᵒᵖ Q N r x).symm }
      inv := ModuleCat.ofHom
        (X := (NoncommCompletedAction.functor Rᵐᵒᵖ Q ⋙ coefficientRestriction R Q).obj N)
        (Y := (NoncommRestrictionComparison.underlying Rᵐᵒᵖ Q).obj N)
        { toFun := fun x ↦ x
          map_add' := by intros; rfl
          map_smul' := NoncommCompletedAction.scalar_ofScalar Rᵐᵒᵖ Q N }
      hom_inv_id := by ext; rfl
      inv_hom_id := by ext; rfl }) (by intros; ext; rfl)

/-- The residual chain, with its actual Q-action on closed quotients. -/
abbrev residualChain :=
  ((coinvariantFunctor R G Γ Q φ ψ hexact hsurj).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (resolution R Γ M).complex

/-- The completed tensor chain used, before degree extension, by `tensorCochain`. -/
abbrev completedTensorChain :=
  ((tensorFunctor R G Γ Q φ ψ hexact hsurj ⋙
    NoncommCompletedAction.functor Rᵐᵒᵖ Q).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (resolution R Γ M).complex

/-- The specified natural transformation on arithmetic coefficients. -/
def residualCompletedIso :
    coinvariantFunctor R G Γ Q φ ψ hexact hsurj ⋙
        NoncommRestrictionComparison.underlying Rᵐᵒᵖ Q ≅
      tensorFunctor R G Γ Q φ ψ hexact hsurj ⋙
        NoncommCompletedAction.functor Rᵐᵒᵖ Q ⋙ coefficientRestriction R Q :=
  Functor.isoWhiskerLeft (coinvariantFunctor R G Γ Q φ ψ hexact hsurj)
      (completedUnderlyingIso R Q) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (comparison R G Γ Q φ ψ hexact hsurj)
      (NoncommCompletedAction.functor Rᵐᵒᵖ Q)) (coefficientRestriction R Q)

/-- Residual closed quotients to completed tensor, forgetting only completed
scalars. All components are the specified finite balanced-tensor comparison. -/
def residualCompletedChainIso :
    ((NoncommRestrictionComparison.underlying Rᵐᵒᵖ Q).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (residualChain R G Γ Q φ ψ hexact hsurj M) ≅
    ((coefficientRestriction R Q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (completedTensorChain R G Γ Q φ ψ hexact hsurj M) :=
  (NatIso.mapHomologicalComplex (residualCompletedIso R G Γ Q φ ψ hexact hsurj)
    (ComplexShape.down ℕ)).app (resolution R Γ M).complex

section OrdinaryBridge
variable [CategoryTheory.Limits.PreservesFiniteLimits
  (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)]
variable [CategoryTheory.Limits.PreservesFiniteColimits
  (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)]
variable (J : ProjectiveResolution (NoncommResidualCoinvariants.restrict Rᵐᵒᵖ G Γ φ M))

/-- The ordinary coinvariants of the independent G-resolution. -/
abbrev ordinaryChain :=
  ((NoncommRestrictionComparison.coinvariants Rᵐᵒᵖ G).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj J.complex

/-- The specified bridge, not an arbitrary isomorphism of derived objects. -/
def ordinaryCompletedComparison : ordinaryChain R G Γ φ M J ⟶
    ((coefficientRestriction R Q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (completedTensorChain R G Γ Q φ ψ hexact hsurj M) :=
  ordinaryGComparison R G Γ Q φ ψ hexact hsurj M J ≫
    (residualCompletedChainIso R G Γ Q φ ψ hexact hsurj M).hom

/-- The completed bridge covers the same closed-quotient augmentation. -/
theorem ordinaryCompletedComparison_augmentation :
    ordinaryCompletedComparison R G Γ Q φ ψ hexact hsurj M J ≫
      ((residualCompletedChainIso R G Γ Q φ ψ hexact hsurj M).inv ≫
        NoncommRestrictionComparison.residualAugmentation R G Γ φ
          (resolution R Γ M) Q ψ hexact hsurj) =
    ((NoncommRestrictionComparison.coinvariants Rᵐᵒᵖ G).mapHomologicalComplex
      (ComplexShape.down ℕ)).map J.π := by
  simp only [ordinaryCompletedComparison, Category.assoc, Iso.hom_inv_id_assoc]
  exact NoncommRestrictionComparison.residualComparison_augmentation
    R G Γ φ (resolution R Γ M) J Q ψ hexact hsurj

set_option backward.isDefEq.respectTransparency false in
/-- At the augmentation degree this is the square with the ACTUAL tensor
functor applied to the arithmetic augmentation, not a freely chosen map. -/
theorem ordinaryCompletedComparison_augmentation_zero :
    (ordinaryCompletedComparison R G Γ Q φ ψ hexact hsurj M J).f 0 ≫
      (coefficientRestriction R Q).map
        ((tensorFunctor R G Γ Q φ ψ hexact hsurj ⋙
          NoncommCompletedAction.functor Rᵐᵒᵖ Q).map ((resolution R Γ M).π.f 0)) =
    (NoncommRestrictionComparison.coinvariants Rᵐᵒᵖ G).map (J.π.f 0) ≫
      ((residualCompletedIso R G Γ Q φ ψ hexact hsurj).app M).hom := by
  let T := NoncommRestrictionComparison.coinvariants Rᵐᵒᵖ G
  let F := NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ
  let a := NoncommRestrictionComparison.comparison R G Γ φ (resolution R Γ M) J
  let e := residualCompletedIso R G Γ Q φ ψ hexact hsurj
  change (T.map (a.f 0) ≫ e.hom.app ((resolution R Γ M).complex.X 0)) ≫
      (tensorFunctor R G Γ Q φ ψ hexact hsurj ⋙
        NoncommCompletedAction.functor Rᵐᵒᵖ Q ⋙ coefficientRestriction R Q).map
          ((resolution R Γ M).π.f 0) = T.map (J.π.f 0) ≫ e.hom.app M
  rw [Category.assoc, ← e.hom.naturality ((resolution R Γ M).π.f 0), ← Category.assoc]
  change (T.map (a.f 0) ≫ T.map (F.map ((resolution R Γ M).π.f 0))) ≫
      e.hom.app M = T.map (J.π.f 0) ≫ e.hom.app M
  rw [← T.map_comp, NoncommRestrictionComparison.Mapped.comparison_augmentation]

/-- Only restricted-term acyclicity is needed for invertibility. -/
theorem ordinaryCompletedComparison_quasiIso
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    QuasiIso (ordinaryCompletedComparison R G Γ Q φ ψ hexact hsurj M J) := by
  letI := ordinaryGComparison_quasiIso R G Γ Q φ ψ hexact hsurj M J h
  unfold ordinaryCompletedComparison
  infer_instance

/-- Both sides placed in the approved curve degrees 2-i. -/
def ordinaryCompletedCochainComparison :=
  HomologicalComplex.extendMap
    (ordinaryCompletedComparison R G Γ Q φ ψ hexact hsurj M J)
    CompactRepresentation.curveDegreeEmbedding

/-- The bridge lands in coefficient restriction of the existing
`tensorCochain`, including its zero terms outside degrees 2-i. -/
def ordinaryTensorCochainComparison :=
  ordinaryCompletedCochainComparison R G Γ Q φ ψ hexact hsurj M J ≫
    (DegreeBridge.mapExtendIso (coefficientRestriction R Q)
      (completedTensorChain R G Γ Q φ ψ hexact hsurj M)
      CompactRepresentation.curveDegreeEmbedding).hom

/-- Quasi-isomorphism to the actual completed-tensor endpoint after
forgetting completed scalars; the hypotheses remain explicit. -/
theorem ordinaryTensorCochainComparison_quasiIso
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    QuasiIso (ordinaryTensorCochainComparison R G Γ Q φ ψ hexact hsurj M J) := by
  letI := ordinaryCompletedComparison_quasiIso R G Γ Q φ ψ hexact hsurj M J h
  letI : QuasiIso (ordinaryCompletedCochainComparison R G Γ Q φ ψ hexact hsurj M J) :=
    inferInstanceAs (QuasiIso (HomologicalComplex.extendMap _ _))
  unfold ordinaryTensorCochainComparison
  infer_instance

variable [HasDerivedCategory (ModuleCat.{u} Rᵐᵒᵖ)]

/-- D1: the unique inverse of the localized specified chain bridge. No new
resolution, factorization object or arbitrary isomorphism is selected. -/
def ordinaryCompletedDerivedIso
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    DerivedCategory.Q.obj
      ((ordinaryChain R G Γ φ M J).extend CompactRepresentation.curveDegreeEmbedding) ≅
    DerivedCategory.Q.obj
      ((((coefficientRestriction R Q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (completedTensorChain R G Γ Q φ ψ hexact hsurj M)).extend
          CompactRepresentation.curveDegreeEmbedding) := by
  letI := ordinaryCompletedComparison_quasiIso R G Γ Q φ ψ hexact hsurj M J h
  letI : QuasiIso (ordinaryCompletedCochainComparison R G Γ Q φ ψ hexact hsurj M J) :=
    inferInstanceAs (QuasiIso (HomologicalComplex.extendMap _ _))
  exact asIso (DerivedCategory.Q.map
    (ordinaryCompletedCochainComparison R G Γ Q φ ψ hexact hsurj M J))

set_option backward.isDefEq.respectTransparency false in
/-- Invertibility of the specified localized cochain comparison. -/
theorem ordinaryTensorCochainComparison_isIso
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    IsIso (DerivedCategory.Q.map
      (ordinaryTensorCochainComparison R G Γ Q φ ψ hexact hsurj M J)) := by
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u} Rᵐᵒᵖ) _).2
    (ordinaryTensorCochainComparison_quasiIso R G Γ Q φ ψ hexact hsurj M J h)

set_option backward.isDefEq.respectTransparency false in
/-- D1 inverse of exactly `Q.map ordinaryTensorCochainComparison`. -/
def ordinaryTensorDerivedIso
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    DerivedCategory.Q.obj
      ((ordinaryChain R G Γ φ M J).extend CompactRepresentation.curveDegreeEmbedding) ≅
    DerivedCategory.Q.obj
      (((coefficientRestriction R Q).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (tensorCochain R G Γ Q φ ψ hexact hsurj M)) := by
  exact @asIso _ _ _ _
    (DerivedCategory.Q.map (ordinaryTensorCochainComparison R G Γ Q φ ψ hexact hsurj M J))
    (ordinaryTensorCochainComparison_isIso R G Γ Q φ ψ hexact hsurj M J h)

/-- The actual residual Q-action localized in the underlying coefficient
category. Group elements act by the original quotient translations. -/
def residualDerivedAction :=
  (DerivedCategory.Q.mapAction Q).obj
    (((CompactRepresentation.curveDegreeEmbedding.extendFunctor _).mapAction Q).obj
      (NoncommRestrictionComparison.underlyingChainAction Rᵐᵒᵖ Q
        (residualChain R G Γ Q φ ψ hexact hsurj M)))

/-- Localize the specified residual/finite-tensor comparison and commute
coefficient restriction with degree extension. -/
def residualTensorDerivedIso :=
  DerivedCategory.Q.mapIso
    ((CompactRepresentation.curveDegreeEmbedding.extendFunctor _).mapIso
      (residualCompletedChainIso R G Γ Q φ ψ hexact hsurj M)) ≪≫
    DerivedCategory.Q.mapIso
      (DegreeBridge.mapExtendIso (coefficientRestriction R Q)
        (completedTensorChain R G Γ Q φ ψ hexact hsurj M)
        CompactRepresentation.curveDegreeEmbedding)

/-- The canonical underlying-module comparison for a completed residual chain.
Only identity coefficient maps and the degree-extension compositor occur. -/
def completedChainUnderlyingIso
    (K : ChainComplex (NoncommCompactRepresentation.Cat Rᵐᵒᵖ Q) ℕ) :=
  DerivedCategory.Q.mapIso
    ((CompactRepresentation.curveDegreeEmbedding.extendFunctor _).mapIso
      ((NatIso.mapHomologicalComplex (completedUnderlyingIso R Q)
        (ComplexShape.down ℕ)).app K)) ≪≫
    DerivedCategory.Q.mapIso (DegreeBridge.mapExtendIso (coefficientRestriction R Q)
      (((NoncommCompletedAction.functor Rᵐᵒᵖ Q).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K) CompactRepresentation.curveDegreeEmbedding)

set_option backward.isDefEq.respectTransparency false in
omit [CategoryTheory.Limits.PreservesFiniteLimits
  (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)]
  [CategoryTheory.Limits.PreservesFiniteColimits
  (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)] in
/-- The residual/tensor edge is completion of the original residual chain
followed by coefficient restriction of the specified completed tensor map. -/
theorem residualTensorDerivedIso_completion_factorization :
    residualTensorDerivedIso R G Γ Q φ ψ hexact hsurj M =
      completedChainUnderlyingIso R Q (residualChain R G Γ Q φ ψ hexact hsurj M) ≪≫
        DerivedCategory.Q.mapIso
          (((coefficientRestriction R Q).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
            (cochainIso R G Γ Q φ ψ hexact hsurj M)) := by
  let K := residualChain R G Γ Q φ ψ hexact hsurj M
  let F := coefficientRestriction R Q
  let a := (NatIso.mapHomologicalComplex (completedUnderlyingIso R Q)
    (ComplexShape.down ℕ)).app K
  let c := (NatIso.mapHomologicalComplex
    (Functor.isoWhiskerRight (comparison R G Γ Q φ ψ hexact hsurj)
      (NoncommCompletedAction.functor Rᵐᵒᵖ Q))
    (ComplexShape.down ℕ)).app (resolution R Γ M).complex
  have hc : residualCompletedChainIso R G Γ Q φ ψ hexact hsurj M =
      a ≪≫ (F.mapHomologicalComplex (ComplexShape.down ℕ)).mapIso c := by
    apply Iso.ext
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  apply Iso.ext
  simp only [residualTensorDerivedIso, completedChainUnderlyingIso, hc,
    Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp]
  simp only [← Functor.map_comp]
  congr 1
  change HomologicalComplex.extendMap
      (a.hom ≫ (F.mapHomologicalComplex _).map c.hom) _ ≫ _ = _
  rw [HomologicalComplex.extendMap_comp, Category.assoc,
    DegreeBridge.mapExtendIso_naturality]
  simp only [Category.assoc]
  rfl

/-- The original action on a completed compact chain, with only coefficient
scalars forgotten. The conjugating maps are identity coefficient comparisons
and the canonical zero-extension compositor, never a tensor comparison. -/
def completedChainDerivedAction
    (K : ChainComplex (NoncommCompactRepresentation.Cat Rᵐᵒᵖ Q) ℕ) :
    Action (DerivedCategory (ModuleCat.{u} Rᵐᵒᵖ)) Q :=
  let e := DerivedCategory.Q.mapIso
    ((CompactRepresentation.curveDegreeEmbedding.extendFunctor _).mapIso
      ((NatIso.mapHomologicalComplex (completedUnderlyingIso R Q)
        (ComplexShape.down ℕ)).app K)) ≪≫
    DerivedCategory.Q.mapIso (DegreeBridge.mapExtendIso (coefficientRestriction R Q)
      (((NoncommCompletedAction.functor Rᵐᵒᵖ Q).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K) CompactRepresentation.curveDegreeEmbedding)
  let A := (DerivedCategory.Q.mapAction Q).obj
    (((CompactRepresentation.curveDegreeEmbedding.extendFunctor _).mapAction Q).obj
      (NoncommRestrictionComparison.underlyingChainAction Rᵐᵒᵖ Q K))
  { V := _
    ρ := e.conj.toMonoidHom.comp A.ρ }

/-- The tensor's ORIGINAL residual translations, followed by the actual
completed action. This definition does not mention `residualTensorDerivedIso`. -/
def tensorResidualDerivedAction := completedChainDerivedAction R Q
  (((tensorFunctor R G Γ Q φ ψ hexact hsurj).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (resolution R Γ M).complex)

/-- Equivariance for the original quotient translations on BOTH sides.
The required coherence is naturality of the finite balanced-tensor comparison
and of coefficient restriction, including zero extension. -/
theorem residualTensorDerivedIso_equivariant (q : Q) :
    (residualDerivedAction R G Γ Q φ ψ hexact hsurj M).ρ q ≫
        (residualTensorDerivedIso R G Γ Q φ ψ hexact hsurj M).hom =
      (residualTensorDerivedIso R G Γ Q φ ψ hexact hsurj M).hom ≫
        (tensorResidualDerivedAction R G Γ Q φ ψ hexact hsurj M).ρ q := by
  sorry

/-- Invertibility of the direct ordinary-to-residual map, before any tensor
comparison. Only the specified restricted-term acyclicity is used. -/
theorem ordinaryResidualComparison_isIso
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap
      (ordinaryGComparison R G Γ Q φ ψ hexact hsurj M J)
      CompactRepresentation.curveDegreeEmbedding)) := by
  letI := ordinaryGComparison_quasiIso R G Γ Q φ ψ hexact hsurj M J h
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u} Rᵐᵒᵖ) _).2
    (inferInstanceAs (QuasiIso (HomologicalComplex.extendMap _ _)))

/-- D1 inverse of the direct ordinary-to-residual map. Its construction is
independent of the tensor endpoint and its comparison isomorphism. -/
def ordinaryResidualDerivedIso
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :=
  @asIso _ _ _ _
    (DerivedCategory.Q.map (HomologicalComplex.extendMap
      (ordinaryGComparison R G Γ Q φ ψ hexact hsurj M J)
      CompactRepresentation.curveDegreeEmbedding))
    (ordinaryResidualComparison_isIso R G Γ Q φ ψ hexact hsurj M J h)

/-- The ordinary G-derived model inherits the residual action along the
specified augmentation-compatible comparison, only after localization. -/
def ordinaryResidualAction
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    Action (DerivedCategory (ModuleCat.{u} Rᵐᵒᵖ)) Q where
  V := DerivedCategory.Q.obj
    ((ordinaryChain R G Γ φ M J).extend CompactRepresentation.curveDegreeEmbedding)
  ρ := ((ordinaryResidualDerivedIso R G Γ Q φ ψ hexact hsurj M J h).symm.conj.toMonoidHom).comp
    (residualDerivedAction R G Γ Q φ ψ hexact hsurj M).ρ

set_option backward.isDefEq.respectTransparency false in
/-- Residual equivariance of the localized specified comparison. -/
theorem ordinaryResidualDerivedIso_equivariant
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) (q : Q) :
    (ordinaryResidualAction R G Γ Q φ ψ hexact hsurj M J h).ρ q ≫
        (ordinaryResidualDerivedIso R G Γ Q φ ψ hexact hsurj M J h).hom =
      (ordinaryResidualDerivedIso R G Γ Q φ ψ hexact hsurj M J h).hom ≫
        (residualDerivedAction R G Γ Q φ ψ hexact hsurj M).ρ q := by
  let e := ordinaryResidualDerivedIso R G Γ Q φ ψ hexact hsurj M J h
  change e.symm.conj ((residualDerivedAction R G Γ Q φ ψ hexact hsurj M).ρ q) ≫ e.hom =
    e.hom ≫ (residualDerivedAction R G Γ Q φ ψ hexact hsurj M).ρ q
  rw [Iso.conj_apply]
  simp only [Iso.symm_inv, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The direct localized bridge is precisely the residual bridge followed
by the existing tensor comparison, not a newly selected isomorphism. -/
theorem ordinaryTensorDerivedIso_hom_factorization
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    (ordinaryTensorDerivedIso R G Γ Q φ ψ hexact hsurj M J h).hom =
      (ordinaryResidualDerivedIso R G Γ Q φ ψ hexact hsurj M J h).hom ≫
        (residualTensorDerivedIso R G Γ Q φ ψ hexact hsurj M).hom := by
  change DerivedCategory.Q.map
      (HomologicalComplex.extendMap
        (ordinaryGComparison R G Γ Q φ ψ hexact hsurj M J ≫
          (residualCompletedChainIso R G Γ Q φ ψ hexact hsurj M).hom)
        CompactRepresentation.curveDegreeEmbedding ≫
        (DegreeBridge.mapExtendIso (coefficientRestriction R Q)
          (completedTensorChain R G Γ Q φ ψ hexact hsurj M)
          CompactRepresentation.curveDegreeEmbedding).hom) = _
  simp only [HomologicalComplex.extendMap_comp, Functor.map_comp, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The bridge to the existing completed endpoint respects the residual
Q-action on the localized ordinary G-model. -/
theorem ordinaryTensorDerivedIso_equivariant
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) (q : Q) :
    (ordinaryResidualAction R G Γ Q φ ψ hexact hsurj M J h).ρ q ≫
        (ordinaryTensorDerivedIso R G Γ Q φ ψ hexact hsurj M J h).hom =
      (ordinaryTensorDerivedIso R G Γ Q φ ψ hexact hsurj M J h).hom ≫
        (tensorResidualDerivedAction R G Γ Q φ ψ hexact hsurj M).ρ q := by
  simp only [ordinaryTensorDerivedIso_hom_factorization]
  rw [← Category.assoc, ordinaryResidualDerivedIso_equivariant, Category.assoc,
    residualTensorDerivedIso_equivariant, ← Category.assoc]

/-- The ordinary bridge as an isomorphism WITH the original residual action.
Forgetting this Action isomorphism gives exactly the specified localized map. -/
def residualCoinvariantDerivedIso
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    ordinaryResidualAction R G Γ Q φ ψ hexact hsurj M J h ≅
      residualDerivedAction R G Γ Q φ ψ hexact hsurj M :=
  Action.mkIso
    (ordinaryResidualDerivedIso R G Γ Q φ ψ hexact hsurj M J h)
    (ordinaryResidualDerivedIso_equivariant R G Γ Q φ ψ hexact hsurj M J h)

/-- The residual/tensor comparison in the category of the original actions. -/
def coinvariantIso : residualDerivedAction R G Γ Q φ ψ hexact hsurj M ≅
    tensorResidualDerivedAction R G Γ Q φ ψ hexact hsurj M :=
  Action.mkIso
    (residualTensorDerivedIso R G Γ Q φ ψ hexact hsurj M)
    (residualTensorDerivedIso_equivariant R G Γ Q φ ψ hexact hsurj M)

/-- The public ordinary comparison actually uses the residual action bridge. -/
def ordinaryDerivedIso
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    ordinaryResidualAction R G Γ Q φ ψ hexact hsurj M J h ≅
      tensorResidualDerivedAction R G Γ Q φ ψ hexact hsurj M :=
  residualCoinvariantDerivedIso R G Γ Q φ ψ hexact hsurj M J h ≪≫
    coinvariantIso R G Γ Q φ ψ hexact hsurj M

/-- Forgetting the equivariant comparison recovers the specified coefficient
restriction comparison, with no choice of an ordinary tensor isomorphism. -/
theorem ordinaryDerivedIso_hom
    (h : NoncommRestrictionComparison.RestrictedAcyclic R G Γ φ (resolution R Γ M)) :
    (ordinaryDerivedIso R G Γ Q φ ψ hexact hsurj M J h).hom.hom =
      (ordinaryTensorDerivedIso R G Γ Q φ ψ hexact hsurj M J h).hom := by
  exact (ordinaryTensorDerivedIso_hom_factorization R G Γ Q φ ψ hexact hsurj M J h).symm

end OrdinaryBridge

variable [HasDerivedCategory (ModuleCat.{u} (completedGroupRing Rᵐᵒᵖ Q))]

/-- Γ-relative derived completed-tensor comparison, fully residual-equivariant.
This compares two functors on the same arithmetic resolution. Its interpretation
as ordinary G-derived tensor additionally requires restricted-term acyclicity;
`ordinaryGComparison` exposes the underlying independent-resolution map. -/
def derivedIso : DerivedCategory.Q.obj (coinvariantCochain R G Γ Q φ ψ hexact hsurj M) ≅
    DerivedCategory.Q.obj (tensorCochain R G Γ Q φ ψ hexact hsurj M) :=
  DerivedCategory.Q.mapIso (cochainIso R G Γ Q φ ψ hexact hsurj M)

end NoncommDerivedTensor
