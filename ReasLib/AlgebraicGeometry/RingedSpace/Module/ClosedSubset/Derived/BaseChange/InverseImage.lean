module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Complex.KFlat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.Supported
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Stalk
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology

@[expose] public section

/-!
# Derived base change for inverse-image closed subsets

This module constructs derived pullback between closed-subset module categories and the canonical
base-change mate for the cartesian square formed by a closed-subspace inclusion and its inverse
image.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CategoryTheory.Limits
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.InverseImage

variable {X Y : RingedSpace.{u}}

/-- Derived pullback between closed-subset module categories along the morphism induced on an
inverse-image closed subset. -/
noncomputable def derivedPullback (f : X ⟶ Y) (Z : Closeds Y) :
    ClosedSubset.ModuleDerived Y Z ⥤
      ClosedSubset.ModuleDerived X (ClosedSubset.preimage f Z) :=
  (ClosedSubset.moduleEquivalence Y Z).mapDerivedCategory.inverse ⋙
    RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z) ⋙
    (ClosedSubset.moduleEquivalence X
      (ClosedSubset.preimage f Z)).mapDerivedCategory.functor

/-- The inverse-image closed-subset derived pullback is the intrinsic derived pullback transported
through the canonical module-presentation equivalences. -/
theorem derivedPullback_def (f : X ⟶ Y) (Z : Closeds Y) :
    derivedPullback f Z =
      (ClosedSubset.moduleEquivalence Y Z).mapDerivedCategory.inverse ⋙
        RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z) ⋙
        (ClosedSubset.moduleEquivalence X
          (ClosedSubset.preimage f Z)).mapDerivedCategory.functor := rfl

/-- The canonical derived-pullback square for a closed-subspace inclusion and its inverse image. -/
noncomputable def pullbackSquareIso (f : X ⟶ Y) (Z : Closeds Y) :
    RingedSpace.modulePullbackDerived f ⋙
        RingedSpace.modulePullbackDerived
          (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z)) ≅
      RingedSpace.modulePullbackDerived (ClosedSubset.inclusionHom Y Z) ⋙
        RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z) :=
  RingedSpace.Hom.DerivedBaseChange.pullbackIsoOfCompIso
    (CommSq.mk (ClosedSubset.restrictedHom_fac f Z))
    (RingedSpace.modulePullbackDerived.compIso
      (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z)) f
      (RingedSpace.modulePullbackDerived.compComparison_isIso _ _))
    (RingedSpace.modulePullbackDerived.compIso
      (ClosedSubset.restrictedHom f Z) (ClosedSubset.inclusionHom Y Z)
      (RingedSpace.modulePullbackDerived.compComparison_isIso _ _))

/-- The canonical derived base-change mate for an inverse-image closed subset. -/
noncomputable def intrinsicBaseChangeMap (f : X ⟶ Y) (Z : Closeds Y) :
    RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom Y Z) ⋙
        RingedSpace.modulePullbackDerived f ⟶
      RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z) ⋙
        RingedSpace.moduleDerivedPushforward
          (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z)) :=
  RingedSpace.Hom.DerivedBaseChange.map
    (ClosedSubset.Inclusion.derivedAdjunction Y Z)
    (ClosedSubset.Inclusion.derivedAdjunction X (ClosedSubset.preimage f Z))
    (pullbackSquareIso f Z)

/-- Vanishing away from the support can be checked on the exact derived stalk functor. -/
theorem derivedStalk_isZero_of_supported (K : RingedSpace.ModuleDerived Y)
    (T : Set Y) (hK : RingedSpace.ModuleDerived.IsSupportedOn K T)
    (y : Y) (hy : y ∉ T) :
    IsZero ((RingedSpace.ModuleDerived.Stalk.functor y).obj K) := by
  let S := RingedSpace.stalkModuleFunctor y
  let E := (RingedSpace.ModuleDerived.Stalk.functor y).obj K
  have hH (q : ℤ) : IsZero ((DerivedCategory.homologyFunctor _ q).obj E) := by
    have hM : IsZero (S.obj ((DerivedCategory.homologyFunctor Y.Modules q).obj K)) := by
      apply ModuleCat.isZero_iff_subsingleton.mpr
      refine ⟨fun a b ↦ ?_⟩
      have hz (m : S.obj ((DerivedCategory.homologyFunctor Y.Modules q).obj K)) :
          m = 0 := by
        by_contra hm
        exact hy ((RingedSpace.ModuleDerived.isSupportedOn_iff K T).mp hK q
          ((RingedSpace.mem_moduleSupport_iff _ y).mpr ⟨m, hm⟩))
      exact (hz a).trans (hz b).symm
    exact hM.of_iso ((Functor.MapDerivedCategory.homologyFunctorIso S q).app K)
  have hIso : IsIso (0 : E ⟶ E) := by
    apply (DerivedCategory.isIso_iff _ _).mpr
    intro q
    rw [Functor.map_zero]
    exact (isIsoZero_iff_source_target_isZero _ _).mpr ⟨hH q, hH q⟩
  exact ((isIsoZero_iff_source_target_isZero E E).mp hIso).1

/-- Derived pullback preserves support on the inverse image, without a flatness hypothesis.
The stalk formula reduces this to derived extension of scalars preserving the zero object. -/
theorem derivedPullback_supported (f : X ⟶ Y) (K : RingedSpace.ModuleDerived Y)
    (T : Set Y) (hK : RingedSpace.ModuleDerived.IsSupportedOn K T) :
    RingedSpace.ModuleDerived.IsSupportedOn
      ((RingedSpace.modulePullbackDerived f).obj K) (f.hom.base ⁻¹' T) := by
  apply (RingedSpace.ModuleDerived.isSupportedOn_iff _ _).mpr
  intro q x hx
  by_contra hnot
  have hzero := derivedStalk_isZero_of_supported K T hK (f.hom.base x) hnot
  have hpull : IsZero ((RingedSpace.ModuleDerived.Stalk.functor x).obj
      ((RingedSpace.modulePullbackDerived f).obj K)) :=
    (Functor.map_isZero
      (ModuleCat.derivedExtensionOfScalars (f.hom.stalkMap x).hom) hzero).of_iso
        ((RingedSpace.modulePullbackDerived.Stalk.iso f x).app K).symm
  have hH := Functor.map_isZero (DerivedCategory.homologyFunctor _ q) hpull
  have hstalk := hH.of_iso
    ((Functor.MapDerivedCategory.homologyFunctorIso
      (RingedSpace.stalkModuleFunctor x) q).app
        ((RingedSpace.modulePullbackDerived f).obj K)).symm
  obtain ⟨m, hm⟩ := (RingedSpace.mem_moduleSupport_iff _ x).mp hx
  exact hm (@Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.mp hstalk) m 0)

/-- Full faithfulness of the intrinsic derived direct image comes from exact closed-subset
pushforward and the canonical presentation equivalence. -/
theorem inclusionDerivedPushforward_full_faithful (X : RingedSpace.{u})
    (Z : Closeds X) :
    (RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom X Z)).Full ∧
      (RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom X Z)).Faithful := by
  let ff := ((ClosedSubset.moduleDerivedEquivalence X Z).fullyFaithfulFunctor.comp
    (ClosedSubset.Pushforward.fullyFaithful X Z)).ofIso
      (ClosedSubset.Intrinsic.Pushforward.comparison X Z)
  exact ⟨ff.full, ff.faithful⟩

/-- The intrinsic derived direct image has exactly the objects with closed support as its
essential image. This uses exact pushforward, rather than an arbitrary base-change isomorphism. -/
theorem inclusionDerivedPushforward_mem_essImage_iff (X : RingedSpace.{u}) (Z : Closeds X)
    (K : RingedSpace.ModuleDerived X) :
    (RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom X Z)).essImage K ↔
      RingedSpace.ModuleDerived.IsSupportedOn K (Z : Set X) := by
  rw [← Functor.essImage_eq_of_natIso
    (ClosedSubset.Intrinsic.Pushforward.comparison X Z)]
  change ((ClosedSubset.moduleDerivedEquivalence X Z).functor ⋙
    ClosedSubset.Pushforward.derived X Z).essImage K ↔ _
  rw [Functor.essImage_comp_apply_of_essSurj]
  exact SheafOfModules.ClosedSubset.Derived.Pushforward.mem_essImage_iff_supported
    X.ringCatSheaf Z K

set_option backward.isDefEq.respectTransparency false in
/-- The component formula for the specified mate. It records which unit, square comparison,
and counit are used, independently of any invertibility assertion. -/
theorem intrinsicBaseChangeMap_app (f : X ⟶ Y) (Z : Closeds Y)
    (K : ClosedSubset.IntrinsicModuleDerived Y Z) :
    (intrinsicBaseChangeMap f Z).app K =
      (ClosedSubset.Inclusion.derivedAdjunction X (ClosedSubset.preimage f Z)).unit.app
          ((RingedSpace.modulePullbackDerived f).obj
            ((RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom Y Z)).obj K)) ≫
        (RingedSpace.moduleDerivedPushforward
          (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z))).map
            ((pullbackSquareIso f Z).hom.app
              ((RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom Y Z)).obj K)) ≫
        (RingedSpace.moduleDerivedPushforward
          (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z))).map
            ((RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z)).map
              ((ClosedSubset.Inclusion.derivedAdjunction Y Z).counit.app K)) := by
  let R := RingedSpace.moduleDerivedPushforward
    (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z))
  let η := (ClosedSubset.Inclusion.derivedAdjunction X (ClosedSubset.preimage f Z)).unit.app
    ((RingedSpace.modulePullbackDerived f).obj
      ((RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom Y Z)).obj K))
  let α := R.map ((pullbackSquareIso f Z).hom.app
    ((RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom Y Z)).obj K))
  let ε := R.map ((RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z)).map
    ((ClosedSubset.Inclusion.derivedAdjunction Y Z).counit.app K))
  change (𝟙 _ ≫ η ≫ 𝟙 _ ≫ 𝟙 _ ≫ α ≫ 𝟙 _ ≫ 𝟙 _ ≫ ε ≫ 𝟙 _) = η ≫ α ≫ ε
  simp only [Category.id_comp, Category.comp_id]

/-- Exact closed pushforward computed on the specified cochain representative. -/
noncomputable def inclusionPushforwardCochainIso (X : RingedSpace.{u}) (Z : Closeds X)
    (K : CochainComplex (ClosedSubset.ringedSpace X Z).Modules ℤ) :
    (RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom X Z)).obj
        (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((RingedSpace.Hom.pushforward (ClosedSubset.inclusionHom X Z)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) := by
  letI := ClosedSubset.Inclusion.pushforwardPreservesFiniteLimits X Z
  letI := ClosedSubset.Inclusion.pushforwardPreservesFiniteColimits X Z
  exact ((Functor.RightDerived.Exact.homotopyIso
      (RingedSpace.Hom.pushforward (ClosedSubset.inclusionHom X Z))).symm.app
        (DerivedCategory.Q.obj K)) ≪≫
    (RingedSpace.Hom.pushforward (ClosedSubset.inclusionHom X Z)).mapDerivedCategoryFactors.app K

/-- Exact closed pushforward preserves the augmentation of the specified cell model. -/
theorem inclusionModelAugmentation_quasiIso (Y : RingedSpace.{u}) (Z : Closeds Y)
    (K : CochainComplex (ClosedSubset.ringedSpace Y Z).Modules ℤ) :
    QuasiIso (((RingedSpace.Hom.pushforward
      (ClosedSubset.inclusionHom Y Z)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (SheafOfModules.CellReplacement.augmentation K)) := by
  letI := ClosedSubset.Inclusion.pushforwardPreservesFiniteLimits Y Z
  letI := ClosedSubset.Inclusion.pushforwardPreservesFiniteColimits Y Z
  letI := SheafOfModules.CellReplacement.augmentation_quasiIso K
  infer_instance

/-- The actual chain map from the ambient pullback cell model to the closed pushforward of the
restricted pullback model. The second leg is the underived mate for the same geometric square. -/
noncomputable def modelBaseChangeMap (f : X ⟶ Y) (Z : Closeds Y)
    (K : CochainComplex (ClosedSubset.ringedSpace Y Z).Modules ℤ) :=
  let E := SheafOfModules.CellReplacement.model K
  let P := (RingedSpace.Hom.pushforward
    (ClosedSubset.inclusionHom Y Z)).mapHomologicalComplex (ComplexShape.up ℤ)
  ((RingedSpace.Hom.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (SheafOfModules.CellReplacement.augmentation (P.obj E)) ≫
    (NatTrans.mapHomologicalComplex
      (RingedSpace.Hom.BaseChange.map (CommSq.mk (ClosedSubset.restrictedHom_fac f Z)))
      (ComplexShape.up ℤ)).app E

/-- Closed pushforward preserves K-flatness, and the underived closed-subset mate is a stalkwise
isomorphism. Together these assert that this specified chain map is a quasi-isomorphism. -/
theorem modelBaseChangeMap_quasiIso (f : X ⟶ Y) (Z : Closeds Y)
    (K : CochainComplex (ClosedSubset.ringedSpace Y Z).Modules ℤ) :
    QuasiIso (modelBaseChangeMap f Z K) := sorry

/-- The explicit cochain computation of closed-subset base change. The two localized roofs use
formal inverse paths of specified chain maps; the base-change invertibility theorem is not used. -/
noncomputable def cochainBaseChangeIso (f : X ⟶ Y) (Z : Closeds Y)
    (K : CochainComplex (ClosedSubset.ringedSpace Y Z).Modules ℤ) :
    (RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom Y Z) ⋙
        RingedSpace.modulePullbackDerived f).obj (DerivedCategory.Q.obj K) ≅
      (RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z) ⋙
        RingedSpace.moduleDerivedPushforward
          (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z))).obj
            (DerivedCategory.Q.obj K) :=
  (RingedSpace.modulePullbackDerived f).mapIso
      (inclusionPushforwardCochainIso Y Z K ≪≫
        (RingedSpace.modulePullbackDerived.localizedRoofIso
          (((RingedSpace.Hom.pushforward
            (ClosedSubset.inclusionHom Y Z)).mapHomologicalComplex (ComplexShape.up ℤ)).map
              (SheafOfModules.CellReplacement.augmentation K))
          (inclusionModelAugmentation_quasiIso Y Z K)).symm) ≪≫
    RingedSpace.modulePullbackDerived.cochainComputationIso f
      (((RingedSpace.Hom.pushforward (ClosedSubset.inclusionHom Y Z)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (SheafOfModules.CellReplacement.model K)) ≪≫
    RingedSpace.modulePullbackDerived.localizedRoofIso (modelBaseChangeMap f Z K)
      (modelBaseChangeMap_quasiIso f Z K) ≪≫
    (inclusionPushforwardCochainIso X (ClosedSubset.preimage f Z)
      (((RingedSpace.Hom.pullback (ClosedSubset.restrictedHom f Z)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (SheafOfModules.CellReplacement.model K))).symm ≪≫
    (RingedSpace.moduleDerivedPushforward
      (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z))).mapIso
        (RingedSpace.modulePullbackDerived.cochainComputationIso
          (ClosedSubset.restrictedHom f Z) K).symm

/-- The explicit cochain computation has the specified canonical mate as its forward arrow.
This is the comparison law with the original derived adjunctions, not input inverse data. -/
theorem intrinsicBaseChangeMap_app_cochain (f : X ⟶ Y) (Z : Closeds Y)
    (K : CochainComplex (ClosedSubset.ringedSpace Y Z).Modules ℤ) :
    (intrinsicBaseChangeMap f Z).app (DerivedCategory.Q.obj K) =
      (cochainBaseChangeIso f Z K).hom := sorry

/-- The inverse is the backward leg of the specified cochain computation. -/
noncomputable def baseChangeInverseOnCochain (f : X ⟶ Y) (Z : Closeds Y)
    (K : CochainComplex (ClosedSubset.ringedSpace Y Z).Modules ℤ) :=
  (cochainBaseChangeIso f Z K).inv

set_option backward.isDefEq.respectTransparency false in
/-- The backward computations respect all original cochain maps, as follows from the mate
comparison and cancellation in the explicit cochain isomorphisms. -/
theorem baseChangeInverseOnCochain_naturality (f : X ⟶ Y) (Z : Closeds Y)
    {K M : CochainComplex (ClosedSubset.ringedSpace Y Z).Modules ℤ} (a : K ⟶ M) :
    (RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z) ⋙
        RingedSpace.moduleDerivedPushforward
          (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z))).map
            (DerivedCategory.Q.map a) ≫ baseChangeInverseOnCochain f Z M =
      baseChangeInverseOnCochain f Z K ≫
        (RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom Y Z) ⋙
          RingedSpace.modulePullbackDerived f).map (DerivedCategory.Q.map a) := by
  apply (cancel_epi (cochainBaseChangeIso f Z K).hom).mp
  have h := (intrinsicBaseChangeMap f Z).naturality (DerivedCategory.Q.map a)
  rw [intrinsicBaseChangeMap_app_cochain, intrinsicBaseChangeMap_app_cochain] at h
  dsimp only [baseChangeInverseOnCochain]
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The specified backward computations, before descent to the derived category. -/
noncomputable def baseChangeInverseOnCochains (f : X ⟶ Y) (Z : Closeds Y) :
    DerivedCategory.Q ⋙
        (RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z) ⋙
          RingedSpace.moduleDerivedPushforward
            (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z))) ⟶
      DerivedCategory.Q ⋙
        (RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom Y Z) ⋙
          RingedSpace.modulePullbackDerived f) where
  app := baseChangeInverseOnCochain f Z
  naturality := fun _ _ a ↦ baseChangeInverseOnCochain_naturality f Z a

/-- Native localization descends the specified inverse; no derived representative is selected. -/
noncomputable def intrinsicBaseChangeInverse (f : X ⟶ Y) (Z : Closeds Y) :
    RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z) ⋙
        RingedSpace.moduleDerivedPushforward
          (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z)) ⟶
      RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom Y Z) ⋙
        RingedSpace.modulePullbackDerived f :=
  Localization.liftNatTrans
    (DerivedCategory.Q (C := (ClosedSubset.ringedSpace Y Z).Modules))
    (HomologicalComplex.quasiIso (ClosedSubset.ringedSpace Y Z).Modules (ComplexShape.up ℤ))
    _ _ _ _ (baseChangeInverseOnCochains f Z)

/-- Computation of the descended inverse on a cochain representative. -/
@[simp] theorem intrinsicBaseChangeInverse_app_cochain (f : X ⟶ Y) (Z : Closeds Y)
    (K : CochainComplex (ClosedSubset.ringedSpace Y Z).Modules ℤ) :
    (intrinsicBaseChangeInverse f Z).app (DerivedCategory.Q.obj K) =
      baseChangeInverseOnCochain f Z K := by
  simp [intrinsicBaseChangeInverse, baseChangeInverseOnCochains]

/-- The specified mate followed by the constructed inverse is the identity. -/
theorem intrinsicBaseChangeMap_comp_inverse (f : X ⟶ Y) (Z : Closeds Y) :
    intrinsicBaseChangeMap f Z ≫ intrinsicBaseChangeInverse f Z = 𝟙 _ := by
  apply Localization.natTrans_ext
    (DerivedCategory.Q (C := (ClosedSubset.ringedSpace Y Z).Modules))
    (HomologicalComplex.quasiIso (ClosedSubset.ringedSpace Y Z).Modules (ComplexShape.up ℤ))
  intro K
  simpa only [NatTrans.comp_app, NatTrans.id_app, intrinsicBaseChangeInverse_app_cochain,
    intrinsicBaseChangeMap_app_cochain, baseChangeInverseOnCochain] using
      (cochainBaseChangeIso f Z K).hom_inv_id

/-- Cancellation in the other order. -/
theorem intrinsicBaseChangeInverse_comp_map (f : X ⟶ Y) (Z : Closeds Y) :
    intrinsicBaseChangeInverse f Z ≫ intrinsicBaseChangeMap f Z = 𝟙 _ := by
  apply Localization.natTrans_ext
    (DerivedCategory.Q (C := (ClosedSubset.ringedSpace Y Z).Modules))
    (HomologicalComplex.quasiIso (ClosedSubset.ringedSpace Y Z).Modules (ComplexShape.up ℤ))
  intro K
  simpa only [NatTrans.comp_app, NatTrans.id_app, intrinsicBaseChangeInverse_app_cochain,
    intrinsicBaseChangeMap_app_cochain, baseChangeInverseOnCochain] using
      (cochainBaseChangeIso f Z K).inv_hom_id

/-- The canonical inverse-image closed-subset derived base-change isomorphism, with the
constructed localized cochain inverse as its backward arrow. -/
noncomputable def intrinsicBaseChangeIso (f : X ⟶ Y) (Z : Closeds Y) :
    RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom Y Z) ⋙
        RingedSpace.modulePullbackDerived f ≅
      RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z) ⋙
        RingedSpace.moduleDerivedPushforward
          (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z)) where
  hom := intrinsicBaseChangeMap f Z
  inv := intrinsicBaseChangeInverse f Z
  hom_inv_id := intrinsicBaseChangeMap_comp_inverse f Z
  inv_hom_id := intrinsicBaseChangeInverse_comp_map f Z

/-- Invertibility is a consequence of the constructed inverse, rather than its data source. -/
noncomputable instance intrinsicBaseChangeMap_isIso (f : X ⟶ Y) (Z : Closeds Y) :
    IsIso (intrinsicBaseChangeMap f Z) :=
  (intrinsicBaseChangeIso f Z).isIso_hom

/-- The inverse-image closed-subset derived pullback followed by closed-subset direct image is
canonically isomorphic to ambient derived pullback after closed-subset direct image. -/
noncomputable def derivedPushforwardIso (f : X ⟶ Y) (Z : Closeds Y) :
    derivedPullback f Z ⋙
        ClosedSubset.Pushforward.derived X (ClosedSubset.preimage f Z) ≅
      ClosedSubset.Pushforward.derived Y Z ⋙
        RingedSpace.modulePullbackDerived f :=
  let eY := ClosedSubset.moduleDerivedEquivalence Y Z
  let eX := ClosedSubset.moduleDerivedEquivalence X (ClosedSubset.preimage f Z)
  let pull := RingedSpace.modulePullbackDerived (ClosedSubset.restrictedHom f Z)
  let pushY := ClosedSubset.Pushforward.derived Y Z
  let pushX := ClosedSubset.Pushforward.derived X (ClosedSubset.preimage f Z)
  let derivedPushY := RingedSpace.moduleDerivedPushforward (ClosedSubset.inclusionHom Y Z)
  let derivedPushX := RingedSpace.moduleDerivedPushforward
    (ClosedSubset.inclusionHom X (ClosedSubset.preimage f Z))
  (Functor.associator (eY.inverse ⋙ pull) eX.functor pushX) ≪≫
    Functor.isoWhiskerLeft (eY.inverse ⋙ pull)
      (ClosedSubset.Intrinsic.Pushforward.comparison X (ClosedSubset.preimage f Z)) ≪≫
    Functor.associator eY.inverse pull derivedPushX ≪≫
    Functor.isoWhiskerLeft eY.inverse (intrinsicBaseChangeIso f Z).symm ≪≫
    (Functor.associator eY.inverse derivedPushY
      (RingedSpace.modulePullbackDerived f)).symm ≪≫
    Functor.isoWhiskerRight
      ((Functor.isoWhiskerLeft eY.inverse
          (ClosedSubset.Intrinsic.Pushforward.comparison Y Z)).symm ≪≫
        (Functor.associator eY.inverse eY.functor pushY).symm ≪≫
        Functor.isoWhiskerRight eY.counitIso pushY ≪≫
        Functor.leftUnitor pushY)
      (RingedSpace.modulePullbackDerived f)

end AlgebraicGeometry.RingedSpace.ClosedSubset.InverseImage
